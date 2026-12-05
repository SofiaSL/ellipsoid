#!/usr/bin/env bash
# Build the web blueprint into blueprint/web/, with every Lean declaration linked to its source
# on GitHub. Run from anywhere:  blueprint/build.sh [--branch main]
#
# Steps:
#   1. plasTeX builds the site from blueprint/src/ (what `leanblueprint web` does) and writes the
#      list of referenced declarations to blueprint/lean_decls.
#   2. Lean writes the file and line range of each of them to blueprint/decl_locations.json
#      (needs the project built: `lake build`).
#   3. link_sources.py rewrites the doc-gen4 links of step 1 into GitHub source links.
#   4. The build fails if any link to the nonexistent doc-gen4 site is left.
#
# Requirements: plastex with the leanblueprint plugins (`pip install leanblueprint`) and Graphviz.
# If TeX Live's kpsewhich or Graphviz's tred is missing, minimal stand-ins are used: plasTeX only
# needs kpsewhich to find \input files in blueprint/src/, and the \uses graph is already
# transitively reduced, so tred can pass it through unchanged.
set -euo pipefail

blueprint="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname "$blueprint")"
plastex="${PLASTEX:-$(command -v plastex || true)}"
[ -n "$plastex" ] || { echo "plastex not found (pip install leanblueprint, or set PLASTEX)" >&2; exit 1; }

shims="$(mktemp -d)"
trap 'rm -rf "$shims"' EXIT
if ! command -v kpsewhich >/dev/null; then
  cat > "$shims/kpsewhich" <<'EOF'
#!/bin/sh
IFS=:
for d in $TEXINPUTS; do
  [ -z "$d" ] && continue
  for f in "$d/$1" "$d/$1.tex"; do [ -f "$f" ] && { echo "$f"; exit 0; }; done
done
exit 1
EOF
fi
if ! command -v tred >/dev/null; then
  printf '#!/bin/sh\ncat "$@"\n' > "$shims/tred"
fi
chmod +x "$shims"/* 2>/dev/null || true
export PATH="$shims:$PATH"

echo "== plasTeX"
rm -rf "$blueprint/web"
(cd "$blueprint/src" && TEXINPUTS="$blueprint/src:" "$plastex" --kpsewhich="$(command -v kpsewhich)" \
  -c plastex.cfg web.tex > "$blueprint/plastex.log" 2>&1) \
  || { tail -20 "$blueprint/plastex.log" >&2; exit 1; }
grep -iE "warning|error" "$blueprint/plastex.log" | grep -v "vector imager" || true

echo "== declaration locations"
(cd "$root" && lake env lean blueprint/decl_locations.lean)

echo "== source links"
python3 "$blueprint/link_sources.py" "$@"

dochome="$(sed -n 's/^\\dochome{\(.*\)}/\1/p' "$blueprint/src/web.tex")"
if grep -lF "$dochome" "$blueprint"/web/*.html >/dev/null 2>&1; then
  echo "links to $dochome remain in blueprint/web" >&2
  exit 1
fi
echo "== done: blueprint/web ($(du -sh "$blueprint/web" | cut -f1))"
