#!/usr/bin/env bash
# Re-check the proof with independent kernels:
#   1. Lean's kernel            (lake build)
#   2. leanchecker              (replay of the project's .olean files)
#   3. lean4lean                (kernel re-implemented in Lean, by M. Carneiro)
#   4. nanoda                   (kernel re-implemented in Rust, by C. Bailey), run on the
#                               full export incl. all Mathlib dependencies, permitting only
#                               propext, Classical.choice, Quot.sound
# Usage: scripts/kernels.sh [tools-dir]   (needs lake, git, cargo)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TOOLS="${1:-$ROOT/.kernels}"
LEAN4LEAN_REV=d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
LEAN4EXPORT_REV=26cd00e9c7aee06dffe313226ada0edafb58a717
NANODA_REV=7aa17cf6d5aca6a298db935f5a317076db2d1e25
mkdir -p "$TOOLS"
MODULES="PermN.Basic PermN.Cubic PermN.Torus PermN.Schur PermN.Krylov PermN.Hyperbolic PermN.Matching PermN.Limit PermN.Codim PermN.NoVanish PermN.General PermN.ABP PermN.SchurHom PermN.Budget PermN.Symm PermN.SymmSchur PermN.SymmUpper PermN.Unrestricted PermN.Determinantal PermN.TorusGen Perm5.Combinatorics Perm5.Witness Perm5.Links Perm5.Witness2 Perm5.Main Perm6.Combinatorics Perm6.Witness Perm6.Links Perm6.Main Perm7.Combinatorics Perm7.Links Perm7.Main Chow.Basic Chow.NoVanish Chow.Main Chow.Upper Chow.Unrestricted Hafnian.Basic Hafnian.Matching Hafnian.Coef Hafnian.Main7 Hafnian.Shift Hafnian.Haf14 Hafnian.Generic Hafnian.Small"

fetch() { # name url rev
  if [ ! -d "$TOOLS/$1/.git" ]; then git clone -q "$2" "$TOOLS/$1"; fi
  git -C "$TOOLS/$1" fetch -q origin "$3" 2>/dev/null || true
  git -C "$TOOLS/$1" checkout -q "$3"
}

echo "== [1/4] Lean kernel: lake build"
cd "$ROOT" && lake build

echo "== [2/4] leanchecker"
for m in $MODULES; do
  lake env leanchecker "$m"   # sequential: each replay needs ~6 GB of RAM
done

echo "== [3/4] lean4lean"
fetch lean4lean https://github.com/digama0/lean4lean "$LEAN4LEAN_REV"
cp "$ROOT/lean-toolchain" "$TOOLS/lean4lean/lean-toolchain"
(cd "$TOOLS/lean4lean" && lake build lean4lean)
for m in $MODULES; do
  lake env "$TOOLS/lean4lean/.lake/build/bin/lean4lean" "$m"
done

echo "== [4/4] nanoda (full dependency closure)"
fetch lean4export https://github.com/leanprover/lean4export "$LEAN4EXPORT_REV"
cp "$ROOT/lean-toolchain" "$TOOLS/lean4export/lean-toolchain"
(cd "$TOOLS/lean4export" && lake build)
fetch nanoda_lib https://github.com/ammkrn/nanoda_lib "$NANODA_REV"
(cd "$TOOLS/nanoda_lib" && cargo build --release -q)
lake env "$TOOLS/lean4export/.lake/build/bin/lean4export" Perm5 Perm6 Perm7 Chow Hafnian -- \
  Perm5.rdc_perm5_ge_20 "Perm5.rdc_perm5_ge_20'" Perm5.rdc_perm5_ge_20_scaled \
  Perm5.rdc_perm5_complex Perm6.rdc_perm6_ge_23 "Perm6.rdc_perm6_ge_23'" \
  Perm6.rdc_perm6_ge_23_scaled Perm6.rdc_perm6_complex \
  Perm7.rdc_perm7_ge_26 "Perm7.rdc_perm7_ge_26'" Perm7.rdc_perm7_ge_26_scaled \
  Perm7.rdc_perm7_complex \
  Perm5.abp_perm5_ge_21 Perm6.abp_perm6_ge_24 Perm7.abp_perm7_ge_27 \
  Chow.rdc_chow5_ge Chow.rdc_chow5_le Chow.abp_chow5_ge \
  Perm5.rsdc_perm5_ge_39 Perm6.rsdc_perm6_ge_45 Perm7.rsdc_perm7_ge_51 Chow.rsdc_chow5_ge Chow.rsdc_chow5_le Chow.dc_chow5_ge Chow.sdc_chow5_ge Chow.chow5_two_sep \
  Hafnian.rdc_haf14_ge_49 Hafnian.abp_haf14_ge_50 Hafnian.rsdc_haf14_ge_97 \
  Hafnian.rdc_haf8_ge_19 Hafnian.abp_haf8_ge_20 Hafnian.rsdc_haf8_ge_37 \
  Hafnian.rdc_haf10_ge_28 Hafnian.abp_haf10_ge_29 Hafnian.rsdc_haf10_ge_55 \
  Hafnian.rdc_haf12_ge_38 Hafnian.abp_haf12_ge_39 Hafnian.rsdc_haf12_ge_75 > "$TOOLS/perm5.ndjson"
cat > "$TOOLS/nanoda.json" <<JSON
{
  "export_file_path": "$TOOLS/perm5.ndjson",
  "use_stdin": false,
  "num_threads": 4,
  "stack_size_bytes": 1073741824,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": ["Perm5.rdc_perm5_ge_20", "Perm6.rdc_perm6_ge_23", "Perm7.rdc_perm7_ge_26", "Perm5.abp_perm5_ge_21", "Chow.rdc_chow5_ge", "Chow.rdc_chow5_le", "Chow.dc_chow5_ge", "Chow.sdc_chow5_ge", "Hafnian.rdc_haf14_ge_49"],
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
"$TOOLS/nanoda_lib/target/release/nanoda_bin" "$TOOLS/nanoda.json"
echo "== all four kernels accepted the proof"
