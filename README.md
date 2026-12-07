# MAIS-O56: Conjecture 5.6 of MAIS-A5 is false

This repository contains the refutation of Conjecture 5.6 (O56) of the research agenda
[MAIS-A5](https://github.com/Math-for-AI-Safety/MAIS) ("Which irreducible representations does training select?"),
part of the Math for AI Safety program (L. Levine, *Math for AI safety: an invitation for mathematicians*,
arXiv:2609.15289).

**Claim.** For one-hidden-layer networks with quadratic activation trained by gradient flow on the cross-entropy loss with
weight decay λ on the multiplication table of S₃, deterministic selection of the class {sgn, std} fails at every width
m ≥ 10. For every detection threshold ε there is an open set of initializations, of positive Gaussian probability and
independent of λ for all small λ, from which the sign weight stays below ε for all time. In particular Conjecture 5.6
(stated for m ≥ 100) is false.

**Status.** The proof is formalized in Lean 4 / Mathlib (no `sorry`; `#print axioms` gives only `propext`,
`Classical.choice`, `Quot.sound`) from a single hypothesis `SOSCert`: a finite inequality about the 169 sample
matrices of an explicitly defined 210 × 210 matrix family. `SOSCert` is checked in interval (ball) arithmetic
(Arb, python-flint 0.9.0) by a program that rebuilds the matrices from the Lean definitions. The refutation is
therefore computer-assisted: Lean checks every mathematical step; Arb checks one finite inequality.

**Author.** Anantha Krishna B, with Claude Opus 5.5. The mathematics, Lean code, certificates and text were produced by Claude (Anthropic) under the author's direction. The author set the standards and checked the results against them, but did not verify the mathematics line by line; confidence in the main theorem rests on the Lean formalization and the certified computation, which anyone can rerun. An independent audit was carried out with Kimi K3.1 Pro on [Open Math OS](https://os.openmathmodel.org/app/). See "Use of AI" (Section 1.9) in the paper. We thank the SAIR Foundation's [Open Math Model](https://www.openmathmodel.org/) initiative for access to open-weight models.

## Contents

| Path | What |
|---|---|
| `paper/o56.pdf` (`.tex`) | The paper: self-contained exposition, all results with their status |
| `MAIS05/` | Lean statement of the problem (`MAIS05/Agenda.lean`: `O56At`, `O56`) |
| `MAIS05Research/` | Lean proof; the refutation is in `MAIS05Research/O56Refute/` |
| `certificates/` | Interval-arithmetic certificates; `certificates/theorem-U/certify_lean_hyp.py` checks `SOSCert` |
| `blueprint/` | Blueprint (leanblueprint) with dependency graph; `blueprint/web/` is published via GitHub Pages; `blueprint/blueprint.pdf` |
| `numerics/phase8-o56-numerics/` | Gradient-flow simulations cited in the paper (numerical evidence only, not part of the proof) |
| `exploration/` | Floating-point scripts behind the numerical observations of Appendices E and F.4 of the paper (evidence only; `exploration/README.md` maps every number to a script and output) |
| `numerics/phase5-certify/model.py` | Independent loop implementation used by `numerics/phase8-o56-numerics/check_grad.py` |
| `scripts/`, `docs/BLUEPRINT.md` | Blueprint build pipeline; `scripts/check_artifacts.py` checks that the advertised files are present and nonempty (see below) |
| `THIRD_PARTY_NOTICES.md` | Licences and copyright notices of the third-party files vendored in `blueprint/web/` |

## Verify

Lean (toolchain in `lean-toolchain`; Mathlib pinned to commit `f1182073`):

```bash
lake exe cache get
lake build
```

Final theorem: `MAIS05.O56.not_O56_of_SOSCert : SOSCert Y ε₀ η δ → ¬ O56` in
`MAIS05Research/O56Refute/Certificate.lean`. Check its axioms with `#print axioms MAIS05.O56.not_O56_of_SOSCert`.

Independent kernel check with `lake comparator` (needs `bubblewrap`; `nanoda_bin` ships in the Lean toolchain's
`bin/` folder, which must be on `PATH`). `Challenge.lean` restates the three headline theorems with `sorry`;
`Solution.lean` proves them; `comparator.json` permits only `propext`, `Quot.sound`, `Classical.choice` and adds
the nanoda kernel:

```bash
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator
```

It checks that the statements match, that no other axiom is used, and that Lean's kernel and nanoda both accept the
proofs and everything they depend on. It passed on 2026-12-07.

The finite hypothesis (Python 3, `pip install -r certificates/requirements.txt`; about 140 s):

```bash
cd certificates/theorem-U && python3 -I certify_lean_hyp.py
```

It prints `CERTIFIED` with ε₀ − η − δ ≥ 0.230499999994858 and exits with status 0. On any failure (a failed check, a
missing or changed input, an invalid command line, or an exception) it prints `NOT CERTIFIED: <reason>` and exits with
status 2; the run manifest hashes the data, the verifier script, `certkit.py` and the modules it imports
(`certificates/README.md`). `certificates/theorem-U/LEAN_HYP.md` maps each Lean definition to the Python
function that mirrors it.

## License

* Code (Lean, Python, shell scripts, and the project's own CSS and JavaScript): Apache-2.0 (`LICENSE`).
* The paper, the blueprint text, the documentation (the Markdown files, such as this README, the folder READMEs and
  `docs/`) and the data (certificate data, numerical results and outputs): CC BY 4.0 (`LICENSE-CC-BY-4.0`).
* Third-party files vendored in `blueprint/web/` (jQuery, D3, d3-graphviz, @hpcc-js/wasm with Graphviz and Expat,
  svgxuse, and plasTeX / leanblueprint / plastexdepgraph assets) keep their own licences, which are not changed by
  the above; see `THIRD_PARTY_NOTICES.md`, which also says which of them the published pages load.

## Continuous integration

`.github/workflows/lean.yml`: build, forbidden-primitive scan, exact axiom list of the final theorems, `checkdecls`.
`.github/workflows/certificate.yml`: artifact check, certkit self-test, `certify_lean_hyp.py` (primary), the three
cross-check certificates, and the gradient checks of the numerical model. `.github/workflows/pages.yml` deploys the
prebuilt blueprint site `blueprint/web/`. CI checks reproducibility; it does not replace reading the definitions.

The artifact check, `python3 -I scripts/check_artifacts.py`, requires every advertised file to exist and be nonempty:
about fifty files listed one by one, and every file of the advertised directory sets, namely all `exploration/`
scripts and their `out_*.txt` outputs, all 58 numerical results in `numerics/phase8-o56-numerics/results/` (including
the 48 raw `cell_*.jsonl`), every Lean module reachable by imports from `MAIS05.lean` and `MAIS05Research.lean` (all
of `MAIS05/` and `MAIS05Research/O56Refute/`), all of `certificates/theorem-U/find_sos/`, and the 13 blueprint pages.
It checks presence, not content; the content is checked by the build, the certificates and the gradient checks.
