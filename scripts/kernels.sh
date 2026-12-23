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
LIBS="Determinantal PermN Perm5 Perm6 Perm7 Chow Hafnian Pfaffian"
# every module of the project (all tracked .lean files of the libraries).  The library roots
# (PermN.lean, ...) contain only imports; they are left out because `leanchecker X` and
# `lean4lean X` check every module with prefix `X`, all at once (~20 GB for a whole library).
MODULES="$(cd "$ROOT" && git ls-files '*.lean' | grep -E "^(${LIBS// /|})/" | sed 's/\.lean$//; s#/#.#g' | tr '\n' ' ')"
for lib in $LIBS; do
  if grep -v -E '^[[:space:]]*(import |$)' "$ROOT/$lib.lean" | grep -q .; then
    echo "$lib.lean contains more than imports"; exit 1
  fi
done

fetch() { # name url rev
  if [ ! -d "$TOOLS/$1/.git" ]; then git clone -q "$2" "$TOOLS/$1"; fi
  git -C "$TOOLS/$1" fetch -q origin "$3" 2>/dev/null || true
  git -C "$TOOLS/$1" checkout -q "$3"
}

echo "== [1/4] Lean kernel: lake build"
cd "$ROOT" && lake build

echo "== axiom audit"
bash "$ROOT/scripts/audit.sh"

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
# every non-internal declaration of the project; lean4export adds the whole dependency closure
lake env lean --run "$ROOT/scripts/ProjectDecls.lean" $LIBS > "$TOOLS/decls.txt"
echo "exporting $(wc -l < "$TOOLS/decls.txt") project declarations"
lake env "$TOOLS/lean4export/.lake/build/bin/lean4export" $LIBS -- $(cat "$TOOLS/decls.txt") > "$TOOLS/perm5.ndjson"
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
  "pp_declars": ["Perm5.rdc_perm5_ge_20", "Perm6.rdc_perm6_ge_23", "Perm7.rdc_perm7_ge_26", "Chow.sdc_chow5_ge", "Hafnian.rdc_haf14_ge_49", "PermN.DetN.sdc_det3", "PermN.Det4T.sdc_det4_ge23", "PermN.DetGen.sdc_det_ge_gen", "Pfaffian.dc_pf6_ge", "Pfaffian.sdc_pf16_ge", "Pfaffian.dc_pf_large", "Pfaffian.sdc_pf_large", "Pfaffian.sdc_pf4", "Pfaffian.sdc_pf6", "Pfaffian.dc_pf6_bounds", "Determinantal.eagon_northcott", "Determinantal.kutz"],
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
"$TOOLS/nanoda_lib/target/release/nanoda_bin" "$TOOLS/nanoda.json"
echo "== all four kernels accepted the proof"
