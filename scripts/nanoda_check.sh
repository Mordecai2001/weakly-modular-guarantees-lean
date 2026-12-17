#!/bin/bash
# Checks the formalization in nanoda, a type checker for Lean written independently of the
# Lean kernel (https://github.com/ammkrn/nanoda_lib).
#
# Run from the project folder after `lake exe cache get` and `lake build`. Needs git and cargo.
#
#     bash scripts/nanoda_check.sh [work folder, default _nanoda]
#
# It exports every declaration of the namespace WeaklyModularCurvature together with every
# declaration it depends on (lean4export), then checks the export in nanoda. Only propext,
# Classical.choice and Quot.sound are permitted, and any other axiom in the export is an error.
# The pinned commits are the ones that checked these sources. nanoda's branch `debug`, which
# lean-action builds, cannot read export format 3.1.0, so the branch `master` is used.
set -euo pipefail
LEAN4EXPORT_REV=df81913eee5519d5a88ae5b0fd701b5298cc29ab   # writes export format 3.1.0
NANODA_REV=9d6964f78d0fa4c93fd22fe956e17afe7e72a441        # reads formats 3.1.0 to 3.2.0

mkdir -p "${1:-_nanoda}"
OUT=$(cd "${1:-_nanoda}" && pwd)

[ -d "$OUT/lean4export" ] || git clone -q https://github.com/leanprover/lean4export.git "$OUT/lean4export"
git -C "$OUT/lean4export" checkout -q "$LEAN4EXPORT_REV"
cp lean-toolchain "$OUT/lean4export/"
(cd "$OUT/lean4export" && lake build)

[ -d "$OUT/nanoda_lib" ] || git clone -q https://github.com/ammkrn/nanoda_lib.git "$OUT/nanoda_lib"
git -C "$OUT/nanoda_lib" checkout -q "$NANODA_REV"
(cd "$OUT/nanoda_lib" && cargo build --release)

lake env lean scripts/ListDecls.lean | sed -n 's/^DECL //p' > "$OUT/decls.txt"
echo "declarations of the namespace: $(wc -l < "$OUT/decls.txt")"
# shellcheck disable=SC2046
lake env "$OUT/lean4export/.lake/build/bin/lean4export" WeaklyModularCurvature \
  -- $(cat "$OUT/decls.txt") > "$OUT/export.ndjson"
echo "export: $(wc -l < "$OUT/export.ndjson") lines"

cat > "$OUT/config.json" <<EOF
{
  "export_file_path": "$OUT/export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF
"$OUT/nanoda_lib/target/release/nanoda_bin" "$OUT/config.json"
# Replay the same dependency closure in Lean's kernel, starting from an empty environment.
lake env leanchecker --from-export "$OUT/export.ndjson"
