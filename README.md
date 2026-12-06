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

**Author.** Anantha Krishna B (Department of Mathematics, IISc). The mathematics, Lean code, certificates and text were produced with Claude (Anthropic) under his direction; see "Who did what" in the papers. We thank [OpenMathModel](https://www.openmathmodel.org/) for providing access to open-source models.

## Contents

| Path | What |
|---|---|
| `paper/o56-expository.pdf` (`.tex`) | Main paper: self-contained exposition, all results with their status |
| `paper/companion/o56-refutation-proof.pdf` (`.tex`) | Technical companion specific to S₃ |
| `MAIS05/` | Lean statement of the problem (`MAIS05/Agenda.lean`: `O56At`, `O56`) |
| `MAIS05Research/` | Lean proof; the refutation is in `MAIS05Research/O56Refute/` |
| `certificates/` | Interval-arithmetic certificates; `certificates/theorem-U/certify_lean_hyp.py` checks `SOSCert` |
| `blueprint/` | Blueprint (leanblueprint) with dependency graph; `blueprint/web/` is published via GitHub Pages; `blueprint/blueprint.pdf` |
| `numerics/phase8-o56-numerics/` | Gradient-flow simulations cited in the paper (numerical evidence only, not part of the proof) |
| `scripts/`, `docs/BLUEPRINT.md` | Blueprint build pipeline |

## Verify

Lean (toolchain in `lean-toolchain`; Mathlib pinned to commit `f1182073`):

```bash
lake exe cache get
lake build
```

Final theorem: `MAIS05.O56.not_O56_of_SOSCert : SOSCert Y ε₀ η δ → ¬ O56` in
`MAIS05Research/O56Refute/Certificate.lean`. Check its axioms with `#print axioms MAIS05.O56.not_O56_of_SOSCert`.

The finite hypothesis (Python 3, `pip install -r certificates/requirements.txt`; about 2.5 minutes):

```bash
cd certificates/theorem-U && python3 -I certify_lean_hyp.py
```

It prints `CERTIFIED` with ε₀ − η − δ ≥ 0.2304999999948583 and exits with status 0; on any failed check it prints
`NOT CERTIFIED` and exits with status 2. `certificates/theorem-U/LEAN_HYP.md` maps each Lean definition to the Python
function that mirrors it.

## License

Code (Lean, Python, scripts): Apache-2.0 (`LICENSE`). Papers, blueprint text and data: CC BY 4.0 (`LICENSE-CC-BY-4.0`).

## Not yet in this repository

`exploration/` (the floating-point scripts behind the numerical observations in §9 and Appendix E of the paper) is
being curated and will be added with a table mapping each observation to its script and output.
