#!/usr/bin/env bash
# Build the web blueprint: blueprint/src -> blueprint/web (see docs/BLUEPRINT.md).
# Run from anywhere; needs the project built (`lake build`) and leanblueprint on PATH.
# `--pdf` also builds blueprint/print/print.pdf (needs xelatex and latexmk) and copies it to the committed
# blueprint/blueprint.pdf.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"

lake env lean blueprint/DumpDeps.lean > blueprint/deps.jsonl   # declarations and their uses
python3 -I blueprint/gen.py                                    # -> blueprint/src/content.tex
rm -rf blueprint/web
leanblueprint web                                  # plasTeX; also writes blueprint/lean_decls
lake env lean scripts/DeclLocations.lean           # writes blueprint/decl_locations.tsv
python3 -I scripts/postprocess-blueprint-web.py blueprint/web
lake build Challenge Solution                     # the comparator modules (not default targets); checkdecls loads every library
lake exe checkdecls blueprint/lean_decls           # every \lean{...} name must exist
echo "blueprint/web is ready"
if [ "${1:-}" = "--pdf" ]; then
  rm -f blueprint/print/print.pdf                  # so a stale PDF is never copied
  leanblueprint pdf                                # -> blueprint/print/print.pdf
  [ -s blueprint/print/print.pdf ] || { echo "leanblueprint pdf did not produce blueprint/print/print.pdf" >&2; exit 1; }
  cp blueprint/print/print.pdf blueprint/blueprint.pdf
  echo "blueprint/blueprint.pdf is ready (copied from blueprint/print/print.pdf)"
fi
