# How the web blueprint is built and published

This is the pipeline behind the blueprint site of the O56 refutation, which is published with GitHub Pages from
`blueprint/web/` (section 4). It is
adapted from the Bruhat–Tits blueprint ([ananthakb/Bruhat-Tits-lean](https://github.com/ananthakb/Bruhat-Tits-lean),
`blueprint/`, `scripts/` and `docs/BLUEPRINT.md`) and can be reused for any Lean + leanblueprint
project.

## 1. Tools

| Tool | Install | Role |
|---|---|---|
| Lean + Lake | `elan` (toolchain from `lean-toolchain`) | builds the project; dumps declarations and their locations |
| leanblueprint | `uv tool install leanblueprint --with-executables-from plastex` (needs `graphviz`, `libgraphviz-dev`, `pkg-config`) | LaTeX → HTML (plasTeX) |
| Graphviz `dot` | `apt-get install graphviz` | renders the dependency graph to SVG at build time |
| checkdecls | Lake dependency (`[[require]] checkdecls` in `lakefile.toml`, commit `3d425859`, as in Bruhat–Tits) | checks every `\lean{...}` name exists |
| Python 3 (stdlib only) | — | `blueprint/gen.py` and `scripts/postprocess-blueprint-web.py` |
| TeX Live + `latexmk` | `apt-get install latexmk texlive-xetex texlive-latex-extra …` | the PDF (`leanblueprint pdf`, xelatex) |
| Playwright + Chromium (optional) | preinstalled in Claude Code cloud | browser tests of the built site |

`scripts/cloud-setup.sh` installs all of these in a fresh cloud container. `uv tool install` must
expose plasTeX's executable too (`--with-executables-from plastex`): leanblueprint calls it.

The checkdecls entry was added to `lake-manifest.json` by hand, pinned to the same commit, so adding
it did not re-resolve or rebuild Mathlib.

## 2. Source layout (`blueprint/src/`)

- `web.tex` and `print.tex`: the two entry points (web and PDF), each `\input{content.tex}`.
  `web.tex` loads `\usepackage[dep_graph, thms=definition+lemma+proposition+theorem+corollary+computation]{blueprint}`,
  so the custom `computation` environment (a certified computation outside Lean) appears in the graph.
- `content.tex`: every node, one `\chapter` per topic. It is **generated from the Lean code**,
  not written by hand:
  ```bash
  lake env lean blueprint/DumpDeps.lean > blueprint/deps.jsonl
  python3 blueprint/gen.py
  ```
  `gen.py` holds the node list (titles, statements, proof sketches, Lean names) and the chapter
  introductions, including the "Overview and trust base" chapter. There are two kinds of node:
  - **Lean nodes** own Lean declarations. Their statement gets `\leanok` (and a result's proof too),
    and their `\uses{…}` edges are the transitive reduction of the declarations' actual
    dependencies (through helper declarations that belong to no node), so they cannot drift from
    the code.
  - **Manual nodes** own no declaration: the certified computation that proves `SOSCert`
    (`thm:SOSCert-holds`), the main theorem (`thm:main`), and the three independent cross-check
    computations. Their edges are written in `gen.py` (`uses` for the statement, `puses` for the
    proof). They may display Lean names without owning them (`refs`), in which case the statement
    gets `\leanok` but the proof never does.

  `gen.py` fails if a Lean name (owned or displayed) is not in the dump, if a manual edge names no
  node, or if the graph has a cycle. The numbers of the certified computation are the constant
  `CERT` at the top of `gen.py`, taken from `certificates/theorem-U/out_certify_lean_hyp.txt`; a
  `None` value prints a visible `[pending: certify_lean_hyp.py]` placeholder.
- `macros-common.tex`, `macros-web.tex`, `macros-print.tex`: shared macros. `content.tex` uses no
  custom math macros, so MathJax needs no macro configuration.
- `plastex.cfg`: plasTeX settings (`plugins=plastexdepgraph leanblueprint`, `split-level=0`,
  output to `../web/`).
- Each node is a LaTeX environment, for example:
  ```latex
  \begin{definition}[The finite hypothesis \texttt{SOSCert}]
    \label{def:SOSCert}
    \lean{MAIS05.O56.SOSCert}               % Lean declaration(s)
    \leanok                                 % the statement is formalized
    \uses{def:Kfam, def:fourier-split}      % edges in the dependency graph
    For a factor $Y$ and reals $\varepsilon_0,\eta,\delta$: ...
  \end{definition}
  ```
  Labels are `def:` (definitions), `lem:`/`prop:`/`thm:`/`cor:` (results, whose `proof` block
  carries `\leanok` once proved in Lean) and `comp:` (computations outside Lean).

## 3. Build: `scripts/build-blueprint.sh`

```bash
lake env lean blueprint/DumpDeps.lean > blueprint/deps.jsonl
python3 -I blueprint/gen.py                        # writes blueprint/src/content.tex
rm -rf blueprint/web
leanblueprint web                                  # plasTeX; also writes blueprint/lean_decls
lake env lean scripts/DeclLocations.lean           # writes blueprint/decl_locations.tsv
python3 -I scripts/postprocess-blueprint-web.py blueprint/web
lake exe checkdecls blueprint/lean_decls           # every \lean{...} name must exist
leanblueprint pdf                                  # only with --pdf: blueprint/print/print.pdf,
cp blueprint/print/print.pdf blueprint/blueprint.pdf  #   then copied to the committed blueprint/blueprint.pdf
```

Run `lake build` first: `DumpDeps.lean` and `DeclLocations.lean` read the built `.olean` files, so
stale ones give stale edges and line numbers.

1. **`blueprint/DumpDeps.lean`** prints one JSON line per declaration of the `MAIS05` and
   `MAIS05Research` modules: its name, module, kind, the constants its type and value use, and its
   structure fields. **`blueprint/gen.py`** turns this and its node list into `content.tex`.
2. **`leanblueprint web`** runs plasTeX. It produces `index.html`, one page per chapter
   (`sect0001.html` … `sect0011.html`, one for each of the 11 chapters of `content.tex`) and
   `dep_graph_document.html`, and lists every `\lean{…}` name in `blueprint/lean_decls`.
3. **`scripts/DeclLocations.lean`** is a `run_cmd` script. For every name in
   `blueprint/lean_decls` it writes `name<TAB>module<TAB>line` to `blueprint/decl_locations.tsv`,
   using `findDeclarationRanges?`. This lets each "Lean" link point to the exact source line on
   GitHub instead of leanblueprint's default doc-gen search link.
4. **`scripts/postprocess-blueprint-web.py`** rewrites the generated HTML. All its logic reads
   `content.tex` and `decl_locations.tsv`, so nothing is hand-edited. It does the following:
   - **Head:** pins MathJax to its self-contained SVG build (`mathjax@3.2.2/es5/tex-svg-full.js`;
     the CHTML build fetches fonts at runtime), loads jQuery from `code.jquery.com` (the version
     plasTeX ships), and adds the fonts and the theme (`scripts/blueprint-theme.css`, copied to
     `web/styles/bt-theme.css`): light and dark colour tokens over plasTeX's own CSS, in the
     style of the audit ledger (white ground, black ink, concrete planes, square plates,
     Hanken Grotesk and JetBrains Mono; yellow only marks the current selection).
   - **Node status:** parses every environment of `content.tex`. The status is
     - *proved* if the proof has `\leanok`;
     - *stated* if only the statement has `\leanok`; a stated node with a proof block is a result
       whose proof is outside Lean, and its pill reads "Stated in Lean, proved outside Lean";
     - *informal* otherwise.

     Each node gets a coloured stripe and a status pill.
   - **Landing page:** hero text, four figures (results proved in Lean, definitions stated in Lean,
     results resting on the Arb computation, and all nodes, whose label also counts the independent
     cross-check computations that are not in Lean, so that the four numbers add up) and one card per chapter (from `CHAPTER_REF`
     and `CHAPTER_INFO`) with its node count and a status tally, in place of plasTeX's title page.
     Buttons link to the graph, the trust-base chapter, the paper (`paper/o56.pdf`) and the source.
   - **Lean links:** each `\lean{}` name links to `github.com/<repo>/blob/<commit>/<file>#L<line>`
     if it is a project declaration (pinned to the commit the site was built from, `git rev-parse
     HEAD`), and to the Mathlib docs otherwise. If a `.lean` file differs from that commit, the
     script warns that line links may be off: rebuild after committing.
   - **Dependency graph:** plasTeX renders the graph in the browser with Graphviz compiled to
     WebAssembly, in a Web Worker. The artifact sandbox may refuse both, so the post-processor
     renders it at build time with `dot -Tsvg` and replaces plasTeX's script. The page then has
     - node labels from the `.tex` titles (overridable in `NODE_NAMES`), wrapped to three lines.
       Titles are converted from TeX to Unicode by `unicode_title`, which reads control words as TeX
       does (so `\to\mathbb T` gives `→ 𝕋`, not `toT`) and knows the Greek letters, `\mapsto`, `\to`,
       `\mathbb`, `\mathcal`, `\mathrm` and the spacing commands such as `\,`;
     - fill and border by status (✓ marks proved nodes); boxes for definitions, ellipses for
       results, hexagons for computations, a double border for results proved outside Lean; a
       square marking the chapter; and a legend for all of these;
     - zoom buttons (−, Fit, +), with the SVG fitted to its box by default;
     - a docked statement panel instead of a modal, with "Uses" and "Used by" links;
     - click-to-highlight of ancestors and descendants;
     - keyboard access (Tab, Enter, Esc) and ARIA labels;
     - `prefers-reduced-motion` support.
   - **Label check:** at the end, the script reads back every generated short label (graph node
     texts and panel names, the graph legend, the landing page's chapter titles and tally tooltips,
     and page titles) and fails if any still contains TeX: a backslash, a command word such as
     `mapsto`, `mathrm` or `theta`, `to` fused with a letter (`toT`), `pi` used as a symbol, or a thin
     space `\,` left as a comma (`rank,D`). It prints `label check: N labels, none malformed`.
5. **Check:** `lake exe checkdecls blueprint/lean_decls` must print nothing and exit 0.
6. **PDF (`--pdf`):** `leanblueprint pdf` writes `blueprint/print/print.pdf` (git-ignored); the
   script then copies it to `blueprint/blueprint.pdf`, the PDF that the repository ships.

To adapt this to another project, edit `blueprint/DumpDeps.lean` (the module prefixes),
`blueprint/gen.py` (the nodes) and the constants at the top of the post-processor: `REPO`,
`BRANCH`, `TITLE`, `SUBTITLE`, `HERO`, `AUDIT`, `PROOF`, `CHAPTER_REF`, `CHAPTER_INFO`,
`NODE_NAMES` and `PROJECT_PREFIXES`.

## 4. Publish

**GitHub Pages (the public site).** `.github/workflows/pages.yml` runs on every push to `main` (and
on manual dispatch). It does not build anything: it uploads the committed directory `blueprint/web/`
as it is, all of it (including the vendored files that the pages do not load), and deploys it with
`actions/deploy-pages`. So to publish a change, rebuild locally with `scripts/build-blueprint.sh`,
commit `blueprint/web/` (and `blueprint/blueprint.pdf` after `--pdf`) and push. Because Lean links
are pinned to `git rev-parse HEAD` at build time, build from a committed state and commit the site
in a follow-up commit (the post-processor warns if Lean files differ from that commit).
`THIRD_PARTY_NOTICES.md` lists the third-party files in `blueprint/web/` and which of them the pages
load.

**Claude artifact (optional; private, shareable from the claude.ai Share menu).** This is an
alternative route, not used by the workflow. Publish
`blueprint/web/index.html` with `root = blueprint/web`, and pass every other file the pages use as
`files`: `sect0001.html` … `sect0011.html`, `dep_graph_document.html`, `styles/theme-white.css`,
`styles/amsthm.css`, `styles/blueprint.css`, `styles/extra_styles.css`, `styles/dep_graph.css`,
`styles/bt-theme.css`, `js/plastex.js`, `js/svgxuse.js` and `symbol-defs.svg`. The WebAssembly
graph renderer (`js/d3*.js`, `js/hpcc.min.js`, `js/*.wasm`), `js/jquery.min.js` and the unused
themes (`styles/theme-blue.css`, `styles/theme-green.css`) are not needed. Later publishes keep
files that are not re-sent, so unchanged assets need sending only once. Always publish to the same
artifact URL, so the link stays stable.

## 5. Verification used before each publish

- `lake build` passes, and `lake exe checkdecls blueprint/lean_decls` passes.
- `gen.py` reports no unknown declaration and no cycle; the post-processor reports
  `0 Lean links left unresolved` and passes its label check.
- `python3 -I scripts/check_artifacts.py` passes (it requires `index.html`, the graph page and
  `sect0001.html` … `sect0011.html`).
- A Playwright script serves `blueprint/web` with `python3 -m http.server`, then:
  - screenshots the landing page, a chapter page and the graph (kept outside the repository);
  - checks the chapter cards, the status pills and that Lean links point to GitHub source lines;
  - clicks a node and checks the selection, the highlighted ancestors and descendants, and the
    panel with its typeset statement and its "Uses" and "Used by" links;
  - presses Esc (panel closes), then Tab to a node and Enter (panel opens);
  - checks at phone width, in dark mode, that no page scrolls sideways;
  - checks that no JavaScript `pageerror` or console error occurred.
- A cycle in `\uses` makes plasTeX fail with `RecursionError`. `blueprint/gen.py` already refuses
  a cyclic graph before writing `content.tex`.
