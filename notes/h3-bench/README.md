# H3 — Wall-clock benchmark: Irregular RIBLT (SIGCOMM'24) vs. coupled irregular RIBLT

Not committed (as instructed). Build output goes to `target.nosync/` (iCloud-safe).

## Files
- `src/main.rs` — the whole benchmark (Rust, no crates). `cargo build --release` with
  `-C target-cpu=native`, `opt-level=3`, fat LTO, `codegen-units=1` (`.cargo/config.toml`, `Cargo.toml`).
- `run_all.sh` — full run, sequential, single-threaded, seeds 1..10 for every code and every d.
- `summarize.py` — reads `logs/` and writes `RESULTS.md` (tables, ratios, gate).
- `bethe.py` — closed-form multi-class Bethe/potential threshold (mpmath, 40 digits); output `logs_bethe.txt`.
- `logs/<code>_<d>.log|.time|.load` — raw per-run lines (`RUN ...`), summaries (`SUM ...`), `/usr/bin/time -l`, load average.

Usage: `target.nosync/release/h3bench <code> <d> <runs> [seed0] [reps]`.

## Codes (all share cell struct, hash, PRNG, harness, encoder and peeler)
Cell = `{keysum: u64 (XOR), hashsum: u64 (XOR of SplitMix64(key^salt)), count: i32}`, `repr(C, packed(4))` = 20 bytes.
Index generation per key: PRNG = SplitMix64 seeded with SplitMix64(key ^ salt); class drawn first.

| code | what | relation to `h3b/sc_nb.py` |
|---|---|---|
| `base` | Irregular RIBLT, classes IRR ×1.0, cell 0 + exact thinning with p_c = 1/(1+βc) | `--uncoupled --scale 1.0` (`_thin_range`), exact port |
| `basepow` | same profile, closed-form "next index" j = ⌈((1+βi)u^{-β}−1)/β⌉ (continuous inverse of the survival ((1+βi)/(1+βj))^{1/β}, SIGCOMM-style); one powf per index | approximate sampler, informational "optimized baseline" |
| `coupledseg` | IRR ×0.9; dyadic epochs [0,32), [32,96), [96,224), …; L_e = round(w / min(1, 1.5 (c_mid+32)^{-1/3})), S_e = L_e+w−1 (open), cell→segment ⌊frac(cφ)·S_e⌋, item window position u shared by all epochs, sx=⌊u L_e⌋, per segment exact thinning with p = (L_e/w)/(1+βc) | literal port of the default run (`base_open`) |
| `coupled` | same law as `coupledseg`; the w=3 segment lists of each window are merged into one ascending list, one thinning stream per (key, epoch) | identical distribution (per-cell independent Bernoulli with the same p), fewer list visits |
| `coupledpow` | merged windows + closed-form sampler along the list (cells modelled as first+gap·x) | approximate sampler, analogue of `basepow` |

L_e, S_e, L_e/w are computed once per epoch at start-up (a LUT with ≤ 24 entries for d ≤ 10.24M); the hot loop
never evaluates pow() for L_e. The exact samplers (`base`, `coupledseg`, `coupled`) use ln/ln1p per candidate as in
the Python; the `*pow` samplers use one powf per emitted index.

Implementation optimisations that do **not** change the distribution (applied to every code where applicable):
acceptance test `r·p·(1+βc) < scale` instead of a division; exact first-candidate shortcut in a list
(`u ≤ (1−p0)^len` ⇔ first geometric skip ≥ len; same random draw); per-list constants precomputed.

## Readings of the Python code / ambiguities
1. **Baseline** = `sc_nb.py --uncoupled --scale 1.0` (`uncoupled_irr_x1.0` in `ALL_SUMMARY.log`, 1.10).
   Whether that profile is literally the SIGCOMM'24 Sec. 8 one was not re-checked against the paper; I used `IRR` as in the code.
2. **Coupled** = `sc_nb.py` defaults: `--scale 0.9 --A 1.5 --alpha 1/3 --w 3 --c0 32 --mode open --taper 0` (`base_open`).
3. **Last-epoch truncation:** `sc_nb.py` truncates the last epoch at M_max = 2d+50 (this changes L_e/S_e of that epoch
   and makes the code d-dependent). I use untruncated (truly rateless) epochs. For all d here M* lies strictly inside an
   earlier, untruncated epoch (e.g. d=10.24M: M*≈10.6M ∈ [8,388,576; 16,777,184), M_max=20.48M), so M* is unaffected.
4. **Python `round`** is banker's rounding → `round_ties_even`.
5. **Randomness:** Python draws all randomness from one `np.random` stream per item. A real sketch needs the indices of a
   key to be a deterministic function of the key, and the indices below m must not depend on m (rateless prefix).
   I therefore use independent SplitMix64 streams per (key), per (key, epoch[, segment]); distribution unchanged.
6. **Peel:** Python checks `cnt==1` with item ids; here a cell is pure iff count = ±1 and hashsum = H(keysum).
7. **Set difference:** d keys, random distinct non-zero u64; first d/2 get +1 (A\B), the rest −1 (B\A). Only the
   difference sketch is encoded and peeled (as in the Python). The full two-party variant with |A∩B|=0 would be the same
   encode work plus one subtraction pass and was not run.

## Measurement protocol (per code, d, seed)
1. M* (untimed): encode into 2d+50 cells, then a single streaming peel (cells arrive in order; a recovered key is removed
   from the whole buffer; purity only tested on received cells). State after t cells = full peel of the t-prefix, so the
   first t with all d keys recovered equals `sc_nb.min_prefix` (binary search) — checked by asserts below.
2. Timed encode into exactly M* fresh (pre-zeroed, pre-faulted) cells; `reps` repetitions, per-run value = minimum.
3. Prefix property assert: encode(M*) == first M* cells of encode(2d+50).
4. Timed decode = stack peel of the M*-cell sketch (copy made outside the timer); minimum over `reps`.
5. Correctness asserts on every run: recovered A\B and B\A equal the truth (sorted compare), residual sketch all-zero,
   and peeling M*−1 cells fails (minimality).
6. `gen` = index generation alone (same loops, no cell memory traffic) → `enc−gen`, `dec−gen` = memory part (cache proxy).
- reps = clamp(2·10⁶/d, 2, 9). All buffers allocated before timing; stack preallocated (2·M_cap; a `NOTE` would be printed if it grew).
- Peak RSS: `/usr/bin/time -l` of the whole process (3 harness buffers of 2d+50 cells + coupled list tables); the sketch
  itself is M*·20 B.

## Cache misses
No `perf` on macOS. `xctrace record --template 'CPU Counters'` runs without root, but from the CLI only in the guided
"CPU Bottlenecks" mode; configuring L2/DRAM-miss events needs a custom template made in the Instruments GUI — not done.
No sudo used. Proxy: `gen` vs. full encode/decode time as d grows past L2 (16 MB P-cluster L2 on the M4;
sketch = 1.1 MB at d=50k … 213 MB at d=10.24M).

## Theory (`bethe.py`)
Continuum limit t=c/d, K = Σ π_r/β_r, w_r = (π_r/β_r)/K. With g(x) = −E1(Kx/γ) and f(v) = Σ_r w_r e^{v/β_r}, DE is
x ← f(g(x)); the classes enter only through the scalar v, so the multi-class system is exactly a scalar admissible
system. The coupled-chain (Yedla–Jian–Nguyen–Pfister) potential U(x) = x g(x) − G(x) − F(g(x)) has the closed form

  U(x; γ) = (γ/K)(1 − e^{−Kx/γ}) − Σ_r w_r β_r exp(−E1(Kx/γ)/β_r),   U'(x) = (x − f(g(x))) e^{−Kx/γ}/x.

γ_BP: tangency x = h(x), h'(x) = 1; γ_pot: x = h(x), U(x) = 0; both solved by Newton at 40 digits and verified on a
grid at γ ± 1e−9. See `logs_bethe.txt`.
