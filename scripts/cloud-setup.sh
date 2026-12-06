#!/usr/bin/env bash
# Install everything the build and the blueprint need in a fresh (Ubuntu) cloud container.
set -euo pipefail
cd "$(dirname "$0")/.."

# Lean toolchain and the prebuilt Mathlib cache
command -v elan >/dev/null || curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get

# leanblueprint (plasTeX + graph) and LaTeX for the PDF
apt-get update -qq
DEBIAN_FRONTEND=noninteractive apt-get install -y -qq graphviz libgraphviz-dev pkg-config \
  latexmk texlive-latex-recommended texlive-latex-extra texlive-fonts-recommended \
  texlive-science texlive-xetex
if command -v uv >/dev/null; then
  uv tool install --force leanblueprint --with-executables-from plastex   # leanblueprint calls plastex
else
  pip install --user leanblueprint
fi

