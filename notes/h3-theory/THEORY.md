# H3 theory check: potential function and threshold saturation (2026-12-22)

Files: `check_potential.py` (independent check of the closed form), `coupled_de.py` (deterministic coupled DE of
the real epoch structure), `run_series.sh`, `series_*.log`.

## 1. Uncoupled density evolution (continuum limit)
Classes r with mass π_r and β_r = 0.9·α_r (α = 0.11, 0.68, 0.82; π = 0.18, 0.56, 0.26). A class-r key hits cell c
with probability 1/(1+β_r c) ≈ 1/(β_r d t), t = c/d ∈ (0, γ]. Then a cell at t has Poisson(K/t) neighbours,
K = Σ π_r/β_r, and a neighbour edge is of class r with weight w_r = (π_r/β_r)/K.

- x = probability that a key-to-cell edge carries an unresolved key (edge-weighted over classes).
- A cell at t resolves a given edge iff all other neighbours are resolved: probability e^{-K x/t}.
- A class-r key has edge density dt/(β_r t); it stays unresolved with probability
  exp(-(1/β_r) ∫_0^γ e^{-Kx/t} dt/t) = exp(-E1(Kx/γ)/β_r)   (substitute s = Kx/t).
- Hence x ← h(x) = f(g(x)),  g(x) = −E1(Kx/γ),  f(v) = Σ_r w_r e^{v/β_r}.

The classes enter only through the scalar v, so the multi-class system is a scalar recursion.

## 2. Potential (Yedla–Jian–Nguyen–Pfister form)
U(x) = x g(x) − G(x) − F(g(x)), G(x) = ∫_0^x g, F(v) = ∫_{−∞}^v f = Σ_r w_r β_r e^{v/β_r}.
Because x g(x) − G(x) = ∫_0^x z g'(z) dz and g'(z) = e^{−Kz/γ}/z:

  U(x; γ) = (γ/K)(1 − e^{−Kx/γ}) − Σ_r w_r β_r exp(−E1(Kx/γ)/β_r),   U(0) = 0,
  U'(x) = (x − h(x)) e^{−Kx/γ}/x.

Checked in `check_potential.py` (30 digits): closed form = numerical integral of (z−h)g' at x = 0.01, 0.3, 0.88, 1;
U' formula = numerical derivative; γ_pot = 1.01238226337732 with x* = 0.8828413761, U(x*) = 0 and x* = h(x*)
(Maxwell point). Same values as `notes/h3-bench/bethe.py`.

## 3. Does threshold saturation apply to the actual construction?
Write the coupled DE with key-side states x_r(u) (u = shared window position) and, per epoch e, cell-side
averages z_e = A_e x (A_e: average over the w window starts covering a segment of epoch e). Per epoch the
t-integral gives g_e with Σ_e g_e = g (in the interior, where A_e preserves constants). The recursion is

  x = f( Σ_e A_e^T g_e(A_e x) ).

**Structure: yes.** With z_e = A_e x this is a coupled *vector* recursion z_e = A_e f(Σ_e' A_e'^T g_e'(z_e')), and
  U_c(z) = Σ_e [z_e·g_e(z_e) − 1·G_e(z_e)] − 1·F(Σ_e A_e^T g_e(z_e))
has ∇_{z_e} U_c = g_e'(z_e) ∘ (z_e − A_e f(·)), so the coupled fixed points are exactly its stationary points, for
*any* per-epoch window lengths L_e, open boundaries and a window position shared across epochs. Its homogeneous
restriction is exactly the scalar U above (Σ_e g_e = g). So the different L_e per epoch and the shared u do **not**
change the candidate threshold: it stays γ_pot.

**Proof: not yet.** The known theorems (Yedla et al. 2014 scalar; vector version ITW 2012; Kudekar–Richardson–Urbanke
2015 continuum) need hypotheses that fail here:
1. Regularity at 0: g(0) = −∞ and g'(x) ~ 1/x (each key has ~ln(d)/β edges; the hazard integral ∫dt/t diverges at
   the stream start). The theorems assume f, g ∈ C² on [0,1] (bounded derivatives). In the finite-d system g is
   truncated at t = 1/d and bounded, but its derivative bound grows like d, faster than the window grows (L_e ~ d^{1/3}).
   A proof would have to treat the region x < δ separately, using that 0 is strongly stable (h(x) ~ x^{1/β_max},
   1/β_max = 1.355 > 1).
2. Translation invariance: the shift argument needs one shift that maps every A_e to itself; the epoch grids
   (L_e different) are incommensurate, so this holds only in the continuum limit.
3. Joint limit: L_e → ∞ and the number of epochs → ∞ together with d.
4. Concentration of the finite-d peeling process around the DE (standard, but not written out for this ensemble).

Status: **conjecture with structural support** (the potential of the coupled system is the right one) plus numerics
(Section 4). Not a theorem.

## 4. Numerics: coupled DE of the exact epoch structure
`coupled_de.py` iterates the deterministic DE for the `base_open` law of sc_nb.py (epochs, L_e, S_e = L_e + 2,
per-segment thinning (L_e/w)/(1+βc), exact first epoch), u-grid with N ≈ 4 L_max points, 12-point Gauss–Legendre in
log c per epoch. Success = expected unresolved keys < 0.5.
- Calibration: uncoupled mode gives γ between 1.09 and 1.11 (scale 1.0, γ_BP = 1.1005) and between 1.16 and 1.175
  (scale 0.9, γ_BP = 1.1679) at d = 1.28M and 1e9.
- Grid sensitivity at d = 1.28M: N = 1024 → (1.03438, 1.03457], N = 4096 → (1.03379, 1.03398]
  (≈ 6e-4 coarse-grid bias).
- Series (bisection width 4.3e-4; finished 2026-12-23):

  | d | γ_DE(d) | γ_DE − γ_pot | measured M/d |
  |---|---|---|---|
  | 1.28e6 | (1.03396, 1.03439] | 0.022 | 1.0537 |
  | 5.12e6 | (1.02922, 1.02965] | 0.017 | 1.0387 |
  | 1.024e7 | (1.02706, 1.02749] | 0.015 | 1.0345 |
  | 1e8 | (1.02491, 1.02534] | 0.013 | – |
  | 1e9 | (1.02318, 1.02361] | 0.011 | – |
  | 1e10 | (1.02318, 1.02361] | 0.011 | – |

  Gap fits ≈ 0.23/ln d and ∝ L_max^(-1/3) about equally up to 1e9, but the value does NOT move from 1e9 to 1e10 (both fits predict ≈1.021–1.022): plateau near 1.023 (fixed w = 3, dyadic boundaries?) cannot be excluded. Numerics alone no longer support convergence to γ_pot. Measured − DE: 0.019, 0.009, 0.007 (finite-d effect shrinks).
  Proof route for an idealised translation-invariant ensemble: near 0, h(x) ~ C x^(1/β_max), 1/β_max = 1/0.738 > 1,
  so split [0,ε] (direct contraction) from [ε,1] (regular, YJNP14 applies). Not done.

## 5. Prior art found during this check (must go into the paper)
- V. Aref, R. Urbanke, "Universal rateless codes from coupled LT codes", ITW 2011, arXiv:1108.0535: spatially coupled
  LT (rateless erasure) codes; threshold saturation shown by density evolution, not proved.
- Sakata, Kasai, Sakaniwa, "Spatially-coupled precoded rateless codes", arXiv:1302.1511.
- XYZ-Sketch = "Toward Optimal Time-Space Tradeoffs for Set Reconciliation", arXiv:2609.14442 (compares with IBLT
  and its spatially coupled variants; names the rateless extension as open).
The H3 novelty is therefore narrower: coupling for *rateless IBLT set reconciliation* with the time-decaying
irregular profile of Yang et al. and a rateless dyadic epoch structure, not coupled rateless codes per se.
