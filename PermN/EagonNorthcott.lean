/-
# Eagon–Northcott and Kutz (re-export)

The proofs live in the standalone library `Determinantal` (`Determinantal/Minors.lean`,
`Determinantal/Height.lean`), which imports only Mathlib. This file keeps the old names.
-/
import Determinantal.Height

namespace PermN.EN

export Determinantal (minors minors_mul_le_right pivot_iff map_C_mem_minimalPrimes
  eagon_northcott kutz)

end PermN.EN
