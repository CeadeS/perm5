//! H3 wall-clock benchmark: SIGCOMM'24 Irregular Rateless IBLT vs. coupled irregular RIBLT.
//!
//! Port of notes/nacht-2026-12-20/h3b/sc_nb.py (index distributions), turned into a real
//! sketch: cells hold (keysum u64 XOR, hashsum u64 XOR, count i32) = 20 bytes, identical for all
//! codes; the indices of a key are derived deterministically from SplitMix64(key), so encoder
//! and decoder agree, and the indices below m do not depend on m (rateless prefix property,
//! asserted at run time).
//!
//! codes (see README.md):
//!   base       : Irregular RIBLT, classes IRR x1.0, cell 0 + exact thinning p_c = 1/(1+beta c)
//!                (== sc_nb.py --uncoupled --scale 1.0)
//!   basepow    : same profile, SIGCOMM-style closed-form (continuous) inverse sampler
//!   coupledseg : literal port of sc_nb.py defaults ("base_open"): IRR x0.9, dyadic epochs from
//!                c0=32, w=3, A=1.5, alpha=1/3, golden-ratio segments, exact thinning per segment
//!   coupled    : same distribution as coupledseg; the w=3 segments of a window are merged into
//!                one ascending list (independent Bernoulli per cell => identical law), one
//!                thinning stream per (key, epoch)
//!   coupledpow : merged windows + closed-form sampler along the list (analogue of basepow)
//! For the coupled codes L_e, S_e, scale=L_e/w are precomputed once per dyadic epoch (a table of
//! <= 24 entries for d <= 10.24M); the hot loop never computes L_e.
//!
//! Usage: h3bench <code> <d> <runs> [seed0] [reps]
use std::time::Instant;

const PHI: f64 = 0.6180339887498949;
const IRR: [(f64, f64); 3] = [(0.18, 0.11), (0.56, 0.68), (0.26, 0.82)];
const CHK_SALT: u64 = 0x5851_f42d_4c95_7f2d;
const IDX_SALT: u64 = 0x2545_f491_4f6c_dd1d;
const W: usize = 3;

#[inline(always)]
fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
#[inline(always)]
fn chk(key: u64) -> u64 {
    mix64(key ^ CHK_SALT)
}

/// SplitMix64 generator
struct Rng(u64);
impl Rng {
    #[inline(always)]
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        mix64(self.0)
    }
    #[inline(always)]
    fn f64(&mut self) -> f64 {
        (self.next() >> 11) as f64 * (1.0 / 9007199254740992.0)
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[repr(C, packed(4))]
struct Cell {
    k: u64,
    h: u64,
    n: i32,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Code {
    Base,
    BasePow,
    CoupledSeg,
    Coupled,
    CoupledPow,
}

/// per-epoch LUT entry
struct Epoch {
    start: u64,
    coupled: bool,
    l: usize,
    scale: f64,
    lbase: usize, // first list index (segments for coupledseg, windows otherwise)
}

/// one ascending cell list (a segment, or a merged window) + per-class sampling constants
#[derive(Default, Clone)]
struct List {
    off: u32,
    len: u32,
    first: u32,
    gap: f64,
    p0: [f64; 3],   // scale/(1+beta*first)
    lnq0: [f64; 3], // ln(1-p0)
    thr: [f64; 3],  // exact: P(first geometric skip >= len) = (1-p0)^len
    pthr: [f64; 3], // pow: P(no hit) under the continuous approximation
}

struct Gen {
    code: Code,
    cum: [f64; 3],
    beta: [f64; 3],
    epochs: Vec<Epoch>,
    lists: Vec<List>,
    cells: Vec<u32>,
    salts: Vec<u64>,
}

impl Gen {
    fn new(code: Code, m_cap: u64) -> Gen {
        let coupled = matches!(code, Code::Coupled | Code::CoupledPow | Code::CoupledSeg);
        let scale = if coupled { 0.9 } else { 1.0 };
        let mut cum = [0.0; 3];
        let mut beta = [0.0; 3];
        let mut acc = 0.0;
        for (i, &(p, b)) in IRR.iter().enumerate() {
            acc += p;
            cum[i] = acc;
            beta[i] = b * scale;
        }
        cum[2] = 1.0;
        let mut g = Gen { code, cum, beta, epochs: vec![], lists: vec![], cells: vec![], salts: vec![] };
        if !coupled {
            return g;
        }
        let merged = code != Code::CoupledSeg;
        let (a_win, alpha, c0) = (1.5f64, 1.0f64 / 3.0, 32u64);
        let mut start = 0u64;
        let mut step = c0;
        while start < m_cap {
            // untruncated epoch end; sc_nb.py truncates the last epoch at M_max=2d+50, which never
            // contains M* for the d used here (see README)
            let end = start + step;
            let mut l = 1usize;
            if start > 0 {
                let c_mid = 0.5 * (start as f64 + end as f64);
                let wv = (a_win * (c_mid + c0 as f64).powf(-alpha)).min(1.0);
                l = ((W as f64 / wv).round_ties_even() as i64).max(1) as usize;
            }
            if start == 0 || l <= W {
                assert!(start == 0, "uncoupled epoch e>0 not expected for these parameters");
                g.epochs.push(Epoch { start, coupled: false, l: 1, scale: 1.0, lbase: 0 });
            } else {
                let s_e = l + W - 1; // open mode
                let hi = end.min(m_cap);
                let segof: Vec<u32> = (start..hi).map(|c| (((c as f64 * PHI) % 1.0) * s_e as f64) as u32).collect();
                let nl = if merged { l } else { s_e };
                let lbase = g.lists.len();
                let mut counts = vec![0u32; nl];
                // list membership: segment s -> windows sx in [s-W+1, s] ∩ [0, l-1]
                let members = |s: usize| -> (usize, usize) {
                    if merged {
                        (s.saturating_sub(W - 1), s.min(l - 1))
                    } else {
                        (s, s)
                    }
                };
                for &s in &segof {
                    let (lo, hi2) = members(s as usize);
                    for q in lo..=hi2 {
                        counts[q] += 1;
                    }
                }
                let mut pos = vec![0usize; nl];
                let mut run = g.cells.len();
                for q in 0..nl {
                    pos[q] = run;
                    g.lists.push(List { off: run as u32, len: counts[q], ..Default::default() });
                    run += counts[q] as usize;
                }
                g.cells.resize(run, 0);
                for (i, &s) in segof.iter().enumerate() {
                    let (lo, hi2) = members(s as usize);
                    for q in lo..=hi2 {
                        g.cells[pos[q]] = (start + i as u64) as u32;
                        pos[q] += 1;
                    }
                }
                let sc = l as f64 / W as f64;
                for q in lbase..lbase + nl {
                    let li = &mut g.lists[q];
                    if li.len == 0 {
                        li.first = u32::MAX;
                        continue;
                    }
                    let a = li.off as usize;
                    let n = li.len as usize;
                    li.first = g.cells[a];
                    li.gap = if n > 1 { (g.cells[a + n - 1] - g.cells[a]) as f64 / (n - 1) as f64 } else { (s_e / if merged { W } else { 1 }) as f64 };
                    for k in 0..3 {
                        let be = beta[k];
                        let p = sc / (1.0 + be * li.first as f64);
                        li.p0[k] = p;
                        li.thr[k] = -1.0;
                        if p < 0.999999 {
                            let lq = (-p).ln_1p();
                            li.lnq0[k] = lq;
                            li.thr[k] = (n as f64 * lq).exp();
                        }
                        let num = 1.0 + be * (li.first as f64 - li.gap);
                        let den = 1.0 + be * (li.first as f64 + li.gap * (n - 1) as f64);
                        li.pthr[k] = if num > 0.0 { (num / den).powf(sc / (be * li.gap)) } else { 0.0 };
                    }
                }
                g.epochs.push(Epoch { start, coupled: true, l, scale: sc, lbase });
            }
            start = end;
            step = if start >= c0 { step * 2 } else { c0 };
        }
        let ne = g.epochs.len();
        g.salts = (0..ne * 8).map(|i| mix64(0xD1B5_4A32_D192_ED03u64.wrapping_mul(i as u64 + 1))).collect();
        g
    }

    /// Call f(c) for every index c < m of `key`. Indices < m do not depend on m.
    #[inline(always)]
    fn for_each<F: FnMut(usize)>(&self, key: u64, m: u64, mut f: F) {
        let seed = mix64(key ^ IDX_SALT);
        let mut kr = Rng(seed);
        let r = kr.f64();
        let mut cls = 2usize;
        for k in 0..3 {
            if r <= self.cum[k] {
                cls = k;
                break;
            }
        }
        let beta = self.beta[cls];
        f(0);
        match self.code {
            Code::Base => thin_range(1, m, beta, &mut kr, &mut f),
            Code::BasePow => pow_range_from(0, m, beta, &mut kr, &mut f),
            Code::CoupledSeg | Code::Coupled | Code::CoupledPow => {
                let ux = kr.f64();
                for (e, ep) in self.epochs.iter().enumerate() {
                    if ep.start >= m {
                        break;
                    }
                    if !ep.coupled {
                        // epoch 0 = cells [0,32): uncoupled, uses the key stream last
                        if self.code == Code::CoupledPow {
                            pow_range_from(0, 32u64.min(m), beta, &mut kr, &mut f);
                        } else {
                            thin_range(1, 32u64.min(m), beta, &mut kr, &mut f);
                        }
                        continue;
                    }
                    let sx = (ux * ep.l as f64) as usize;
                    match self.code {
                        Code::CoupledSeg => {
                            for j in 0..W {
                                let li = unsafe { self.lists.get_unchecked(ep.lbase + sx + j) };
                                let mut rr = Rng(seed ^ self.salts[e * 8 + j + 1]);
                                self.thin_list_exact(li, cls, beta, ep.scale, m, &mut rr, &mut f);
                            }
                        }
                        Code::Coupled => {
                            let li = unsafe { self.lists.get_unchecked(ep.lbase + sx) };
                            let mut rr = Rng(seed ^ self.salts[e * 8 + 1]);
                            self.thin_list_exact(li, cls, beta, ep.scale, m, &mut rr, &mut f);
                        }
                        _ => {
                            let li = unsafe { self.lists.get_unchecked(ep.lbase + sx) };
                            let mut rr = Rng(seed ^ self.salts[e * 8 + 1]);
                            self.list_pow(li, cls, beta, ep.scale, m, &mut rr, &mut f);
                        }
                    }
                }
            }
        }
    }

    /// sc_nb._thin_list on one ascending list, with an exact shortcut for the first candidate
    /// (same draw order; u <= (1-p0)^len  <=>  first skip >= len).
    #[inline(always)]
    fn thin_list_exact<F: FnMut(usize)>(&self, li: &List, cls: usize, beta: f64, scale: f64, m: u64, rr: &mut Rng, f: &mut F) {
        if li.len == 0 || li.first as u64 >= m {
            return;
        }
        let list = unsafe { self.cells.get_unchecked(li.off as usize..(li.off + li.len) as usize) };
        let p0 = li.p0[cls];
        if p0 >= 0.999999 {
            thin_list(list, 0, beta, scale, m, rr, f);
            return;
        }
        let u = rr.f64().max(1e-15);
        if u <= li.thr[cls] {
            return;
        }
        let idx = (u.ln() / li.lnq0[cls]) as usize;
        if idx >= list.len() {
            return;
        }
        let c2 = unsafe { *list.get_unchecked(idx) } as u64;
        if c2 >= m {
            return;
        }
        if rr.f64() * p0 * (1.0 + beta * c2 as f64) < scale {
            f(c2 as usize);
        }
        thin_list(list, idx + 1, beta, scale, m, rr, f);
    }

    /// closed-form sampler along a list, modelling c(x) = first + gap*x (cf. basepow)
    #[inline(always)]
    fn list_pow<F: FnMut(usize)>(&self, li: &List, cls: usize, beta: f64, scale: f64, m: u64, rr: &mut Rng, f: &mut F) {
        if li.len == 0 || li.first as u64 >= m {
            return;
        }
        let mut u = 1.0 - rr.f64();
        if u < li.pthr[cls] {
            return;
        }
        let list = unsafe { self.cells.get_unchecked(li.off as usize..(li.off + li.len) as usize) };
        let bg = beta * li.gap;
        let ex = -bg / scale;
        let ba = 1.0 + beta * li.first as f64;
        let n = list.len() as f64;
        let mut x = -1.0f64;
        loop {
            let t = ((ba + bg * x) * u.powf(ex) - ba) / bg;
            let mut jx = t.ceil();
            if jx < x + 1.0 {
                jx = x + 1.0;
            }
            if !(jx < n) {
                break;
            }
            let c = unsafe { *list.get_unchecked(jx as usize) } as u64;
            if c >= m {
                break;
            }
            f(c as usize);
            x = jx;
            u = 1.0 - rr.f64();
        }
    }
}

/// exact port of sc_nb._thin_range (acceptance test rewritten without the division)
#[inline(always)]
fn thin_range<F: FnMut(usize)>(lo: u64, hi: u64, beta: f64, rng: &mut Rng, f: &mut F) {
    let mut c = lo;
    while c < hi {
        let p = 1.0 / (1.0 + beta * c as f64);
        if p >= 0.999999 {
            f(c as usize);
            c += 1;
            continue;
        }
        let u = rng.f64().max(1e-15);
        c += (u.ln() / (-p).ln_1p()) as u64;
        if c >= hi {
            break;
        }
        if rng.f64() * p * (1.0 + beta * c as f64) < 1.0 {
            f(c as usize);
        }
        c += 1;
    }
}

/// exact port of sc_nb._thin_list (list ascending; stops at first cell >= m)
#[inline(always)]
fn thin_list<F: FnMut(usize)>(cells: &[u32], idx0: usize, beta: f64, scale: f64, m: u64, rng: &mut Rng, f: &mut F) {
    let b = cells.len();
    let mut idx = idx0;
    while idx < b {
        let c = unsafe { *cells.get_unchecked(idx) } as u64;
        if c >= m {
            break;
        }
        let p = scale / (1.0 + beta * c as f64);
        if p >= 0.999999 {
            f(c as usize);
            idx += 1;
            continue;
        }
        let u = rng.f64().max(1e-15);
        idx += (u.ln() / (-p).ln_1p()) as usize;
        if idx >= b {
            break;
        }
        let c2 = unsafe { *cells.get_unchecked(idx) } as u64;
        if c2 >= m {
            break;
        }
        if rng.f64() * p * (1.0 + beta * c2 as f64) < scale {
            f(c2 as usize);
        }
        idx += 1;
    }
}

/// SIGCOMM'24-style closed-form next index: survival ((1+b i)/(1+b j))^(1/b), j = ceil(inverse).
/// emits indices in (i0, m); i0 is treated as the last emitted index
#[inline(always)]
fn pow_range_from<F: FnMut(usize)>(i0: u64, m: u64, beta: f64, rng: &mut Rng, f: &mut F) {
    let mut i = i0;
    loop {
        let u = 1.0 - rng.f64(); // (0,1]
        let t = ((1.0 + beta * i as f64) * u.powf(-beta) - 1.0) / beta;
        let mut j = t.ceil();
        if !(j < 1e18) {
            break;
        }
        if j < (i + 1) as f64 {
            j = (i + 1) as f64;
        }
        i = j as u64;
        if i >= m {
            break;
        }
        f(i as usize);
    }
}

#[inline(never)]
fn encode(g: &Gen, keys: &[u64], npos: usize, cells: &mut [Cell]) {
    let m = cells.len() as u64;
    let ptr = cells.as_mut_ptr();
    for (i, &key) in keys.iter().enumerate() {
        let h = chk(key);
        let s: i32 = if i < npos { 1 } else { -1 };
        g.for_each(key, m, |c| unsafe {
            let cell = ptr.add(c);
            (*cell).k ^= key;
            (*cell).h ^= h;
            (*cell).n += s;
        });
    }
}

#[inline(never)]
fn count_edges(g: &Gen, keys: &[u64], m: u64) -> u64 {
    let mut e = 0u64;
    for &k in keys {
        g.for_each(k, m, |_| e += 1);
    }
    e
}

#[inline(always)]
fn pure(c: Cell) -> bool {
    let n = c.n;
    (n == 1 || n == -1) && chk(c.k) == c.h
}

/// Peel cells in place (stack peeling as sc_nb.peel_ok). Returns number of recovered keys.
#[inline(never)]
fn peel(g: &Gen, cells: &mut [Cell], stack: &mut Vec<u32>, pos: &mut Vec<u64>, neg: &mut Vec<u64>) -> usize {
    let m = cells.len() as u64;
    stack.clear();
    pos.clear();
    neg.clear();
    for (c, cell) in cells.iter().enumerate() {
        let n = cell.n;
        if n == 1 || n == -1 {
            stack.push(c as u32);
        }
    }
    let ptr = cells.as_mut_ptr();
    while let Some(c) = stack.pop() {
        let cell = unsafe { *ptr.add(c as usize) };
        if !pure(cell) {
            continue;
        }
        let key = cell.k;
        let h = cell.h;
        let s = cell.n;
        if s == 1 {
            pos.push(key)
        } else {
            neg.push(key)
        }
        g.for_each(key, m, |u| unsafe {
            let x = ptr.add(u);
            (*x).k ^= key;
            (*x).h ^= h;
            let n = (*x).n - s;
            (*x).n = n;
            if n == 1 || n == -1 {
                stack.push(u as u32);
            }
        });
    }
    pos.len() + neg.len()
}

/// Streaming (cell-by-cell) peeling over a long sketch: returns the smallest prefix length M
/// whose peeling recovers all d keys. A recovered key is removed from the whole buffer at once
/// (equivalent to removing it from later cells on arrival); purity is only tested on cells
/// already received. State after receiving t cells == full peel of the t-prefix, hence the
/// result equals sc_nb.min_prefix (binary search), in one pass.
#[inline(never)]
fn stream_min_prefix(g: &Gen, cells: &mut [Cell], d: usize, stack: &mut Vec<u32>) -> Option<usize> {
    let mcap = cells.len() as u64;
    let ptr = cells.as_mut_ptr();
    let mut rec = 0usize;
    stack.clear();
    for t in 0..cells.len() {
        let n = unsafe { (*ptr.add(t)).n };
        if n == 1 || n == -1 {
            stack.push(t as u32);
        }
        while let Some(c) = stack.pop() {
            let cell = unsafe { *ptr.add(c as usize) };
            if !pure(cell) {
                continue;
            }
            rec += 1;
            let (key, h, s) = (cell.k, cell.h, cell.n);
            g.for_each(key, mcap, |u| unsafe {
                let x = ptr.add(u);
                (*x).k ^= key;
                (*x).h ^= h;
                let n = (*x).n - s;
                (*x).n = n;
                if u <= t && (n == 1 || n == -1) {
                    stack.push(u as u32);
                }
            });
        }
        if rec == d {
            return Some(t + 1);
        }
    }
    None
}

fn median(v: &mut Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = v.len();
    if n % 2 == 1 { v[n / 2] } else { 0.5 * (v[n / 2 - 1] + v[n / 2]) }
}
fn p95(v: &mut Vec<f64>) -> f64 {
    // nearest-rank p95
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = v.len();
    let r = ((0.95 * n as f64).ceil() as usize).max(1);
    v[r - 1]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 4 {
        eprintln!("usage: h3bench <base|basepow|coupledseg|coupled|coupledpow> <d> <runs> [seed0] [reps]");
        std::process::exit(2);
    }
    let code = match args[1].as_str() {
        "base" => Code::Base,
        "basepow" => Code::BasePow,
        "coupledseg" => Code::CoupledSeg,
        "coupled" => Code::Coupled,
        "coupledpow" => Code::CoupledPow,
        _ => panic!("unknown code"),
    };
    let d: usize = args[2].parse().unwrap();
    let runs: usize = args[3].parse().unwrap();
    let seed0: u64 = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(1);
    let reps_arg: usize = args.get(5).map(|s| s.parse().unwrap()).unwrap_or(0);
    let reps = if reps_arg > 0 { reps_arg } else { (2_000_000 / d).clamp(2, 9) };
    let m_cap = (2 * d + 50) as u64;
    let t0 = Instant::now();
    let g = Gen::new(code, m_cap);
    let tbuild = t0.elapsed().as_secs_f64();
    println!(
        "# code={} d={} runs={} reps={} m_cap={} cell_bytes={} epochs={} lists={} list_cells={} tables_MB={:.1} build={:.2}s",
        args[1],
        d,
        runs,
        reps,
        m_cap,
        std::mem::size_of::<Cell>(),
        g.epochs.len(),
        g.lists.len(),
        g.cells.len(),
        (g.cells.len() * 4 + g.lists.len() * std::mem::size_of::<List>()) as f64 / 1e6,
        tbuild
    );
    if std::env::var("H3_EPOCHS").is_ok() {
        for (e, ep) in g.epochs.iter().enumerate() {
            println!("EPOCH {} start={} L={} S={} scale={:.4}", e, ep.start, ep.l, ep.l + W - 1, ep.scale);
        }
    }
    let npos = d / 2; // half of the difference on each side: A\B gets +1, B\A gets -1
    // all buffers allocated once, outside timed regions
    let mut keys = vec![0u64; d];
    let mut big = vec![Cell::default(); m_cap as usize];
    let mut work = vec![Cell::default(); m_cap as usize];
    let mut enc = vec![Cell::default(); m_cap as usize];
    let mut stack: Vec<u32> = Vec::with_capacity(2 * m_cap as usize + 1024);
    let stack_cap0 = stack.capacity();
    let mut pos: Vec<u64> = Vec::with_capacity(d);
    let mut neg: Vec<u64> = Vec::with_capacity(d);
    let mut sorted_a = vec![0u64; npos];
    let mut sorted_b = vec![0u64; d - npos];
    let mut tmp = vec![0u64; d];
    println!("RUN code d seed M ovh deg gen_ns_key enc_ns_key enc_ns_cell enc_ns_edge dec_ns_key dec_ns_cell dec_ns_edge encdec_ns_key search_s");
    const NM: usize = 12;
    let mut v: Vec<Vec<f64>> = vec![vec![]; NM];
    let names = [
        "ovh", "deg", "gen_ns_key", "enc_ns_key", "enc_ns_cell", "enc_ns_edge", "dec_ns_key", "dec_ns_cell", "dec_ns_edge", "encdec_ns_key",
        "enc_mem_ns_key", "dec_mem_ns_key",
    ];
    for run in 0..runs {
        let seed = seed0 + run as u64;
        // d distinct nonzero random u64 keys; depends only on (d, seed): same keys for all codes
        let mut kr = Rng(mix64(0xABCD_0000_0000 ^ (d as u64).wrapping_mul(1_000_003) ^ seed.wrapping_mul(7919)));
        loop {
            for k in keys.iter_mut() {
                let mut x = kr.next();
                while x == 0 {
                    x = kr.next();
                }
                *k = x;
            }
            tmp.copy_from_slice(&keys);
            tmp.sort_unstable();
            if tmp.windows(2).all(|w| w[0] != w[1]) {
                break;
            }
        }
        sorted_a.copy_from_slice(&keys[..npos]);
        sorted_a.sort_unstable();
        sorted_b.copy_from_slice(&keys[npos..]);
        sorted_b.sort_unstable();
        // ---- minimal decodable prefix M* (untimed) ----
        let ts = Instant::now();
        for c in big.iter_mut() {
            *c = Cell::default();
        }
        encode(&g, &keys, npos, &mut big);
        work.copy_from_slice(&big);
        let mstar = stream_min_prefix(&g, &mut work, d, &mut stack);
        let search_s = ts.elapsed().as_secs_f64();
        let m = match mstar {
            Some(m) => m,
            None => {
                println!("FAIL code={} d={} seed={} (no decode within 2d+50)", args[1], d, seed);
                continue;
            }
        };
        // ---- timed encode into exactly M* cells ----
        let mut te = vec![];
        for _ in 0..reps {
            for c in enc[..m].iter_mut() {
                *c = Cell::default();
            }
            let t = Instant::now();
            encode(&g, &keys, npos, &mut enc[..m]);
            te.push(t.elapsed().as_secs_f64());
            std::hint::black_box(&enc);
        }
        assert!(enc[..m] == big[..m], "prefix property violated");
        // ---- timed decode (peel) of the M*-cell sketch ----
        let mut td = vec![];
        for rep in 0..reps {
            work[..m].copy_from_slice(&enc[..m]);
            let t = Instant::now();
            let got = peel(&g, &mut work[..m], &mut stack, &mut pos, &mut neg);
            td.push(t.elapsed().as_secs_f64());
            assert_eq!(got, d, "peel at M* failed");
            if rep == 0 {
                pos.sort_unstable();
                neg.sort_unstable();
                assert!(pos == sorted_a, "recovered A\\B != truth");
                assert!(neg == sorted_b, "recovered B\\A != truth");
                assert!(work[..m].iter().all(|c| *c == Cell::default()), "residual not empty");
            }
        }
        // minimality: M*-1 must fail
        work[..m - 1].copy_from_slice(&enc[..m - 1]);
        assert!(peel(&g, &mut work[..m - 1], &mut stack, &mut pos, &mut neg) < d, "M*-1 decodes");
        // index generation alone (no memory traffic) -> compute vs memory split
        let mut tg = vec![];
        let mut edges = 0;
        for _ in 0..reps {
            let t = Instant::now();
            edges = std::hint::black_box(count_edges(&g, &keys, m as u64));
            tg.push(t.elapsed().as_secs_f64());
        }
        // per run: minimum over repetitions (robust against interference from other load)
        let mn = |v: &Vec<f64>| v.iter().cloned().fold(f64::INFINITY, f64::min);
        let (tenc, tdec, tgen) = (mn(&te), mn(&td), mn(&tg));
        let df = d as f64;
        let ef = edges as f64;
        let mf = m as f64;
        let row = [
            mf / df,
            ef / df,
            tgen * 1e9 / df,
            tenc * 1e9 / df,
            tenc * 1e9 / mf,
            tenc * 1e9 / ef,
            tdec * 1e9 / df,
            tdec * 1e9 / mf,
            tdec * 1e9 / ef,
            (tenc + tdec) * 1e9 / df,
            (tenc - tgen) * 1e9 / df,
            (tdec - tgen) * 1e9 / df,
        ];
        println!(
            "RUN {} {} {} {} {:.5} {:.3} {:.1} {:.1} {:.1} {:.2} {:.1} {:.1} {:.2} {:.1} {:.1}",
            args[1], d, seed, m, row[0], row[1], row[2], row[3], row[4], row[5], row[6], row[7], row[8], row[9], search_s
        );
        for i in 0..NM {
            v[i].push(row[i]);
        }
    }
    if stack.capacity() != stack_cap0 {
        println!("NOTE stack grew beyond preallocation");
    }
    let n = v[0].len();
    if n > 0 {
        for i in 0..NM {
            let x = &mut v[i];
            let md = median(x);
            let p = p95(x);
            let mean = x.iter().sum::<f64>() / n as f64;
            println!(
                "SUM {} d={} n={}/{} {} median={:.5} p95={:.5} mean={:.5} min={:.5} max={:.5}",
                args[1], d, n, runs, names[i], md, p, mean, x[0], x[n - 1]
            );
        }
    }
    println!("# total {:.1}s", t0.elapsed().as_secs_f64());
}
