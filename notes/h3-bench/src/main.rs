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
    BasePaper,
    Contig,
    ContigThin,
}

/// coupled_contig epoch LUT entry (<= 24 entries): wire cells [start, end), end-start = q*S
#[derive(Clone, Copy, Default)]
struct CEpoch {
    start: u64,
    end: u64,
    l: u64,
    s: u64,
    q: u64,
    thr: u64, // L/S * 2^64 (thinning acceptance)
    inv_s: u64, // ceil(2^64 / S): x / S == (x * inv_s) >> 64 for x < 2^40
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
    cep: Vec<CEpoch>,
    cep_by_bits: [u8; 260], // (bit length, next 2 bits) of c -> first epoch whose end > bucket start
}

impl Gen {
    fn is_contig(&self) -> bool {
        matches!(self.code, Code::Contig | Code::ContigThin)
    }
    /// index of the contig epoch containing wire cell c (c >= 32)
    #[inline(always)]
    fn cep_of(&self, c: u64) -> usize {
        let mut e = 0;
        while self.cep[e].end <= c {
            e += 1;
        }
        e
    }
    /// number of memory cells needed to hold the first m wire cells
    fn mem_len(&self, m: u64) -> usize {
        if !self.is_contig() || m <= 32 {
            return m as usize;
        }
        self.cep[self.cep_of(m - 1)].end as usize
    }
    /// memory position of wire cell c (segment-contiguous layout inside each epoch)
    #[inline(always)]
    fn mem_of(&self, c: u64) -> usize {
        if !self.is_contig() || c < 32 {
            return c as usize;
        }
        let ep = &self.cep[self.cep_of(c)];
        let off = c - ep.start;
        let (k, s) = (off / ep.s, off % ep.s);
        (ep.start + s * ep.q + k) as usize
    }
    fn new(code: Code, m_cap: u64) -> Gen {
        let coupled = matches!(code, Code::Coupled | Code::CoupledPow | Code::CoupledSeg | Code::Contig | Code::ContigThin);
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
        let mut g = Gen { code, cum, beta, epochs: vec![], lists: vec![], cells: vec![], salts: vec![], cep: vec![], cep_by_bits: [0; 260] };
        if !coupled {
            return g;
        }
        if matches!(code, Code::Contig | Code::ContigThin) {
            // epochs from c=32, nominal dyadic step 64,128,...; length q*S (multiple of S=L+w-1)
            let (a_win, alpha, c0) = (1.5f64, 1.0f64 / 3.0, 32f64);
            let mut start = 32u64;
            let mut step = 64u64;
            while start < m_cap {
                let c_mid = start as f64 + 0.5 * step as f64;
                let wv = (a_win * (c_mid + c0).powf(-alpha)).min(1.0);
                let l = ((W as f64 / wv).round_ties_even() as u64).max(1);
                let sg = l + W as u64 - 1;
                let q = ((step as f64 / sg as f64).round() as u64).max(1);
                let thr = ((l as f64 / sg as f64) * 18446744073709551616.0) as u64;
                let inv_s = ((1u128 << 64) / sg as u128 + 1) as u64;
                g.cep.push(CEpoch { start, end: start + q * sg, l, s: sg, q, thr, inv_s });
                start += q * sg;
                step *= 2;
            }
            for b in 6..64usize {
                for t in 0..4u64 {
                    let lo = (4 + t) << (b - 3); // smallest c with bit length b and next bits t
                    let hi = lo + (1u64 << (b - 3)) - 1;
                    let e = g.cep.iter().position(|ep| ep.end > lo).unwrap_or(g.cep.len() - 1);
                    g.cep_by_bits[b * 4 + t as usize] = e as u8;
                    let e2 = g.cep.iter().position(|ep| ep.end > hi).unwrap_or(g.cep.len());
                    assert!(e2 <= e + 1 || lo > m_cap, "epoch LUT needs more than one compare");
                }
            }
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
    fn for_each<G: FnMut(usize, usize)>(&self, key: u64, m: u64, mut fw: G) {
        if self.is_contig() {
            return self.contig(key, m, fw);
        }
        let mut f = |c: usize| fw(c, c);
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
            Code::BasePaper => paper_range(m, beta, &mut kr, &mut f),
            Code::Contig | Code::ContigThin => unreachable!(),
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
                        Code::CoupledPow => {
                            let li = unsafe { self.lists.get_unchecked(ep.lbase + sx) };
                            let mut rr = Rng(seed ^ self.salts[e * 8 + 1]);
                            self.list_pow(li, cls, beta, ep.scale, m, &mut rr, &mut f);
                        }
                        _ => unreachable!(),
                    }
                }
            }
        }
    }

    /// coupled_contig: ONE basepow jump stream per key over wire positions; a position i >= 32 in
    /// epoch e is folded onto the key's window: j = off*w/S (dup j skipped), k = j/w,
    /// s = ((ux*L)>>32) + j%w, wire = start + k*S + s, mem = start + s*q + k.
    #[inline(always)]
    fn contig<G: FnMut(usize, usize)>(&self, key: u64, m: u64, mut f: G) {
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
        let ux = kr.next() >> 32;
        let thin = self.code == Code::ContigThin;
        f(0, 0);
        let w = W as u64;
        let mut prev = u64::MAX; // (epoch << 40) | j of the last folded position
        let mut i = 0u64;
        loop {
            let u = 1.0 - kr.f64();
            let t = ((1.0 + beta * i as f64) * u.powf(-beta) - 1.0) / beta;
            let mut jf = t.ceil();
            if !(jf < 1e18) {
                return;
            }
            if jf < (i + 1) as f64 {
                jf = (i + 1) as f64;
            }
            i = jf as u64;
            if i < 32 {
                if i >= m {
                    return;
                }
                f(i as usize, i as usize);
                continue;
            }
            // epoch via L1 LUT: first candidate by bit length, then one compare
            let bl = 64 - i.leading_zeros() as usize;
            let mut e = unsafe { *self.cep_by_bits.get_unchecked(bl * 4 + ((i >> (bl - 3)) & 3) as usize) } as usize;
            if i >= unsafe { self.cep.get_unchecked(e).end } {
                e += 1;
            }
            if e >= self.cep.len() {
                return;
            }
            let ep = unsafe { self.cep.get_unchecked(e) };
            if ep.start >= m {
                return;
            }
            if thin && kr.next() >= ep.thr {
                continue;
            }
            let jj = (((i - ep.start) * w) as u128 * ep.inv_s as u128 >> 64) as u64;
            let tag = ((e as u64) << 40) | jj;
            if tag == prev {
                continue;
            }
            prev = tag;
            let k = jj / w;
            let s = ((ux * ep.l) >> 32) + jj % w;
            let wire = ep.start + k * ep.s + s;
            if wire < m {
                f(wire as usize, (ep.start + s * ep.q + k) as usize);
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

/// SIGCOMM'24 paper Sec. 4.2 generic-alpha formula: g = ceil((i+1)((1-r)^-alpha - 1)), j = i+g
/// (the Go reference github.com/yangl1996/riblt uses alpha=0.5 and offset i+1.5 instead of i+1)
#[inline(always)]
fn paper_range<F: FnMut(usize)>(m: u64, beta: f64, rng: &mut Rng, f: &mut F) {
    let mut i = 0u64;
    loop {
        let u = 1.0 - rng.f64();
        let g = ((i as f64 + 1.0) * (u.powf(-beta) - 1.0)).ceil();
        if !(g < 1e18) {
            break;
        }
        i += (g as u64).max(1);
        if i >= m {
            break;
        }
        f(i as usize);
    }
}

/// encode keys[..] with sign +1 for i < npos and -1 otherwise, first m wire cells, into `cells`
/// (memory layout of the code; len = g.mem_len(m))
#[inline(never)]
fn encode(g: &Gen, keys: &[u64], npos: usize, m: u64, cells: &mut [Cell]) {
    let ptr = cells.as_mut_ptr();
    for (i, &key) in keys.iter().enumerate() {
        let h = chk(key);
        let s: i32 = if i < npos { 1 } else { -1 };
        g.for_each(key, m, |_, c| unsafe {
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
        g.for_each(k, m, |_, _| e += 1);
    }
    e
}

#[inline(always)]
fn pure(c: Cell) -> bool {
    let n = c.n;
    (n == 1 || n == -1) && chk(c.k) == c.h
}

/// Peel the sketch of the first m wire cells in place (stack peeling as sc_nb.peel_ok).
#[inline(never)]
fn peel(g: &Gen, m: u64, cells: &mut [Cell], stack: &mut Vec<u32>, pos: &mut Vec<u64>, neg: &mut Vec<u64>) -> usize {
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
        g.for_each(key, m, |_, u| unsafe {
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

/// Streaming (cell-by-cell, in wire order) peeling over a long sketch: smallest prefix length M
/// whose peeling recovers all d keys (== sc_nb.min_prefix, in one pass; minimality asserted).
#[inline(never)]
fn stream_min_prefix(g: &Gen, mcap: u64, cells: &mut [Cell], d: usize, stack: &mut Vec<u32>) -> Option<usize> {
    let ptr = cells.as_mut_ptr();
    let mut rec = 0usize;
    stack.clear();
    for t in 0..mcap as usize {
        let mt = g.mem_of(t as u64);
        let n = unsafe { (*ptr.add(mt)).n };
        if n == 1 || n == -1 {
            stack.push(mt as u32);
        }
        while let Some(c) = stack.pop() {
            let cell = unsafe { *ptr.add(c as usize) };
            if !pure(cell) {
                continue;
            }
            rec += 1;
            let (key, h, s) = (cell.k, cell.h, cell.n);
            g.for_each(key, mcap, |wire, u| unsafe {
                let x = ptr.add(u);
                (*x).k ^= key;
                (*x).h ^= h;
                let n = (*x).n - s;
                (*x).n = n;
                if wire <= t && (n == 1 || n == -1) {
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

fn gen_keys(keys: &mut [u64], tmp: &mut Vec<u64>, d: usize, seed: u64, salt: u64) {
    let mut kr = Rng(mix64(0xABCD_0000_0000 ^ salt ^ (d as u64).wrapping_mul(1_000_003) ^ seed.wrapping_mul(7919)));
    loop {
        for k in keys.iter_mut() {
            let mut x = kr.next();
            while x == 0 {
                x = kr.next();
            }
            *k = x;
        }
        tmp.clear();
        tmp.extend_from_slice(keys);
        tmp.sort_unstable();
        if tmp.windows(2).all(|w| w[0] != w[1]) {
            break;
        }
    }
}

fn zero(c: &mut [Cell]) {
    for x in c.iter_mut() {
        *x = Cell::default();
    }
}

fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    let mut twoparty: usize = 0; // |A∩B| = twoparty * d
    if args.len() > 1 && args[1] == "twoparty" {
        twoparty = 10;
        args.remove(1);
    }
    if args.len() < 4 {
        eprintln!("usage: h3bench [twoparty] <base|basepow|basepaper|coupledseg|coupled|coupledpow|coupled_contig|coupled_contig_thin> <d> <runs> [seed0] [reps]");
        std::process::exit(2);
    }
    let code = match args[1].as_str() {
        "base" => Code::Base,
        "basepow" => Code::BasePow,
        "basepaper" => Code::BasePaper,
        "coupledseg" => Code::CoupledSeg,
        "coupled" => Code::Coupled,
        "coupledpow" => Code::CoupledPow,
        "coupled_contig" => Code::Contig,
        "coupled_contig_thin" => Code::ContigThin,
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
    let mem_cap = g.mem_len(m_cap);
    println!(
        "# code={} d={} runs={} reps={} m_cap={} mem_cap={} cell_bytes={} epochs={} contig_epochs={} lists={} list_cells={} tables_MB={:.1} build={:.2}s twoparty={}",
        args[1],
        d,
        runs,
        reps,
        m_cap,
        mem_cap,
        std::mem::size_of::<Cell>(),
        g.epochs.len(),
        g.cep.len(),
        g.lists.len(),
        g.cells.len(),
        (g.cells.len() * 4 + g.lists.len() * std::mem::size_of::<List>() + g.cep.len() * std::mem::size_of::<CEpoch>()) as f64 / 1e6,
        tbuild,
        twoparty
    );
    if std::env::var("H3_EPOCHS").is_ok() {
        for (e, ep) in g.cep.iter().enumerate() {
            println!("CEPOCH {} start={} end={} L={} S={} q={}", e, ep.start, ep.end, ep.l, ep.s, ep.q);
        }
    }
    let npos = d / 2; // half of the difference on each side: A\B gets +1, B\A gets -1
    // all buffers allocated once, outside timed regions
    let mut keys = vec![0u64; d];
    let mut big = vec![Cell::default(); mem_cap];
    let mut work = vec![Cell::default(); mem_cap];
    let mut enc = vec![Cell::default(); mem_cap];
    let mut stack: Vec<u32> = Vec::with_capacity(2 * mem_cap + 1024);
    let stack_cap0 = stack.capacity();
    let mut pos: Vec<u64> = Vec::with_capacity(d);
    let mut neg: Vec<u64> = Vec::with_capacity(d);
    let mut sorted_a = vec![0u64; npos];
    let mut sorted_b = vec![0u64; d - npos];
    let mut tmp = Vec::with_capacity(d * (1 + twoparty));
    // two-party buffers
    let ns = twoparty * d;
    let mut shared = vec![0u64; ns];
    let mut set_a: Vec<u64> = Vec::with_capacity(ns + npos);
    let mut set_b: Vec<u64> = Vec::with_capacity(ns + d - npos);
    let mut enc_b = if twoparty > 0 { vec![Cell::default(); mem_cap] } else { vec![] };
    println!("RUN code d seed M ovh deg gen_ns_key enc_ns_key enc_ns_cell enc_ns_edge dec_ns_key dec_ns_cell dec_ns_edge encdec_ns_key search_s");
    const NM: usize = 14;
    let mut v: Vec<Vec<f64>> = vec![vec![]; NM];
    let names = [
        "ovh", "deg", "gen_ns_key", "enc_ns_key", "enc_ns_cell", "enc_ns_edge", "dec_ns_key", "dec_ns_cell", "dec_ns_edge", "encdec_ns_key",
        "enc_mem_ns_key", "dec_mem_ns_key", "tp_enc_ns_setkey", "tp_dec_ns_key",
    ];
    for run in 0..runs {
        let seed = seed0 + run as u64;
        // d distinct nonzero random u64 keys; depends only on (d, seed): same keys for all codes
        gen_keys(&mut keys, &mut tmp, d, seed, 0);
        sorted_a.copy_from_slice(&keys[..npos]);
        sorted_a.sort_unstable();
        sorted_b.copy_from_slice(&keys[npos..]);
        sorted_b.sort_unstable();
        // ---- minimal decodable prefix M* (untimed) ----
        let ts = Instant::now();
        zero(&mut big);
        encode(&g, &keys, npos, m_cap, &mut big);
        work.copy_from_slice(&big);
        let mstar = stream_min_prefix(&g, m_cap, &mut work, d, &mut stack);
        let search_s = ts.elapsed().as_secs_f64();
        let m = match mstar {
            Some(m) => m,
            None => {
                println!("FAIL code={} d={} seed={} (no decode within 2d+50)", args[1], d, seed);
                continue;
            }
        };
        let mm = m as u64;
        let ml = g.mem_len(mm);
        // ---- timed encode into exactly M* wire cells ----
        let mut te = vec![];
        for _ in 0..reps {
            zero(&mut enc[..ml]);
            let t = Instant::now();
            encode(&g, &keys, npos, mm, &mut enc[..ml]);
            te.push(t.elapsed().as_secs_f64());
            std::hint::black_box(&enc);
        }
        // rateless prefix property: wire cells < M* identical to the long encoding; nothing else written
        let mut nz = 0usize;
        for c in 0..m {
            let mc = g.mem_of(c as u64);
            assert!(enc[mc] == big[mc], "prefix property violated");
        }
        for c in enc[..ml].iter() {
            if *c != Cell::default() {
                nz += 1;
            }
        }
        assert!(nz <= m, "cells outside the M* prefix written");
        // ---- timed decode (peel) of the M*-cell sketch ----
        let mut td = vec![];
        for rep in 0..reps {
            work[..ml].copy_from_slice(&enc[..ml]);
            let t = Instant::now();
            let got = peel(&g, mm, &mut work[..ml], &mut stack, &mut pos, &mut neg);
            td.push(t.elapsed().as_secs_f64());
            assert_eq!(got, d, "peel at M* failed");
            if rep == 0 {
                pos.sort_unstable();
                neg.sort_unstable();
                assert!(pos == sorted_a, "recovered A\\B != truth");
                assert!(neg == sorted_b, "recovered B\\A != truth");
                assert!(work[..ml].iter().all(|c| *c == Cell::default()), "residual not empty");
            }
        }
        // minimality: M*-1 must fail (fresh encoding of M*-1 cells)
        let ml1 = g.mem_len(mm - 1);
        zero(&mut work[..ml1]);
        encode(&g, &keys, npos, mm - 1, &mut work[..ml1]);
        assert!(peel(&g, mm - 1, &mut work[..ml1], &mut stack, &mut pos, &mut neg) < d, "M*-1 decodes");
        // ---- optional full two-party run: |A∩B| = twoparty*d ----
        let (mut tp_enc, mut tp_dec) = (f64::NAN, f64::NAN);
        if twoparty > 0 {
            loop {
                gen_keys(&mut shared, &mut tmp, ns, seed, 0x5EED);
                tmp.clear();
                tmp.extend_from_slice(&shared);
                tmp.extend_from_slice(&keys);
                tmp.sort_unstable();
                if tmp.windows(2).all(|w| w[0] != w[1]) {
                    break;
                }
            }
            set_a.clear();
            set_a.extend_from_slice(&shared);
            set_a.extend_from_slice(&keys[..npos]);
            set_b.clear();
            set_b.extend_from_slice(&shared);
            set_b.extend_from_slice(&keys[npos..]);
            zero(&mut work[..ml]);
            zero(&mut enc_b[..ml]);
            let t = Instant::now();
            encode(&g, &set_a, set_a.len(), mm, &mut work[..ml]);
            encode(&g, &set_b, set_b.len(), mm, &mut enc_b[..ml]);
            for (x, y) in work[..ml].iter_mut().zip(enc_b[..ml].iter()) {
                x.k ^= y.k;
                x.h ^= y.h;
                x.n -= y.n;
            }
            tp_enc = t.elapsed().as_secs_f64();
            assert!(work[..ml] == enc[..ml], "two-party difference sketch != difference encoding");
            let t = Instant::now();
            let got = peel(&g, mm, &mut work[..ml], &mut stack, &mut pos, &mut neg);
            tp_dec = t.elapsed().as_secs_f64();
            assert_eq!(got, d);
            pos.sort_unstable();
            neg.sort_unstable();
            assert!(pos == sorted_a && neg == sorted_b, "two-party recovery != truth");
        }
        // index generation alone (no cell memory traffic) -> compute vs memory split
        let mut tg = vec![];
        let mut edges = 0;
        for _ in 0..reps {
            let t = Instant::now();
            edges = std::hint::black_box(count_edges(&g, &keys, mm));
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
            tp_enc * 1e9 / ((set_a.len() + set_b.len()).max(1)) as f64,
            tp_dec * 1e9 / df,
        ];
        println!(
            "RUN {} {} {} {} {:.5} {:.3} {:.1} {:.1} {:.1} {:.2} {:.1} {:.1} {:.2} {:.1} {:.1}{}",
            args[1],
            d,
            seed,
            m,
            row[0],
            row[1],
            row[2],
            row[3],
            row[4],
            row[5],
            row[6],
            row[7],
            row[8],
            row[9],
            search_s,
            if twoparty > 0 { format!(" twoparty_enc_ns_per_setkey={:.1} twoparty_dec_ns_key={:.1}", row[12], row[13]) } else { String::new() }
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
            if i >= 12 && twoparty == 0 {
                continue;
            }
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
