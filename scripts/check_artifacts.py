"""Fail (exit 1) if a file that the READMEs or the paper advertise as part of this repository is missing or empty.

Run from anywhere: python3 -I scripts/check_artifacts.py

What is checked (every file must exist and be nonempty):
  * individually listed files: top-level, workflow, certificate, numerics-script, blueprint and documentation files;
  * directory sets, each an explicit list of the files the documentation advertises, together with globs for
    its directory:
      - exploration/: every script (*.py, including prop-r-check/ and structure/) and every output out_*.txt;
      - numerics/phase8-o56-numerics/results/: all 58 archived results (the 48 raw cell_*.jsonl files, the three
        audits, the three continuations, the two summaries and the two logs);
      - Lean: every project module reachable by imports from MAIS05.lean and MAIS05Research.lean (this covers
        MAIS05/*.lean and all of MAIS05Research/O56Refute/**/*.lean);
      - certificates/theorem-U/find_sos/: all nine files of the SOS search;
      - blueprint/web/: the landing page, the graph page and the chapter pages sect0001-sect0011.
Each glob must match at least one file. A file that a glob matches but the list does not contain is printed as a
NOTE (it is not advertised); it does not change the exit status. This script checks presence only; the
certificates and the CI workflows check content."""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

INDIVIDUAL = """
README.md LICENSE LICENSE-CC-BY-4.0 THIRD_PARTY_NOTICES.md lakefile.toml lake-manifest.json lean-toolchain
MAIS05.lean MAIS05Research.lean
.github/workflows/lean.yml .github/workflows/certificate.yml .github/workflows/pages.yml
paper/o56.tex paper/o56.pdf
certificates/README.md certificates/requirements.txt certificates/certkit/certkit.py certificates/certkit/test_certkit.py
certificates/theorem-A/certify_std.py certificates/theorem-A/margin.py certificates/theorem-A/out_certify_std.txt
certificates/theorem-U/README.md certificates/theorem-U/LEAN_HYP.md certificates/theorem-U/certify_lean_hyp.py
certificates/theorem-U/leanmodel.py certificates/theorem-U/out_certify_lean_hyp.txt
certificates/theorem-U/certify_ut_sos.py certificates/theorem-U/out_certify_ut_sos.txt
certificates/theorem-U/certify_ut.py certificates/theorem-U/out_certify_ut.txt
certificates/theorem-U/extarb.py certificates/theorem-U/ucoeffs.py certificates/theorem-U/sos_factors_eps0.2305.npz
numerics/phase5-certify/model.py
numerics/phase8-o56-numerics/README.md numerics/phase8-o56-numerics/s3model.py numerics/phase8-o56-numerics/check_grad.py
numerics/phase8-o56-numerics/run_cell.py numerics/phase8-o56-numerics/run_grid.sh numerics/phase8-o56-numerics/run_extra.sh
numerics/phase8-o56-numerics/analyze.py numerics/phase8-o56-numerics/audit_integration.py
numerics/phase8-o56-numerics/continuation.py
exploration/README.md
blueprint/blueprint.pdf blueprint/lean_decls blueprint/gen.py blueprint/DumpDeps.lean
scripts/build-blueprint.sh scripts/postprocess-blueprint-web.py scripts/DeclLocations.lean docs/BLUEPRINT.md
Challenge.lean Solution.lean comparator.json THIRD_PARTY_NOTICES.md
""".split()


def exploration_set():
    scripts = ("aliasing danger family inclusion_test invariant_penalty kernel_split licq_svals pencil pencil1z "
               "pencil2 phase_lock rep sdp_tightness strata strata_points vphi").split()
    outputs = ("aliasing danger invariant_penalty kernel_split licq_svals pencil pencil1z pencil2 phase_lock "
               "sdp_tightness strata strata_points vphi").split()
    files = [f"exploration/{s}.py" for s in scripts] + [f"exploration/out_{s}.txt" for s in outputs]
    files += ["exploration/prop-r-check/adapted.py", "exploration/prop-r-check/check_reduction.py",
              "exploration/prop-r-check/extended.py", "exploration/prop-r-check/out_check_reduction.txt",
              "exploration/structure/probe1.py", "exploration/structure/out_probe1.txt"]
    return files


def numerics_results_set():
    d = "numerics/phase8-o56-numerics/results"
    lams = ["0.01", "0.003", "0.001", "0.0003", "0.0001"]
    cells = [(m, tau, lam) for m in (100, 128) for tau in ("1", "0.1") for lam in lams + ["3e-05", "1e-05"]]
    cells += [(m, tau, lam) for m in (8, 18) for tau in ("1", "0.1") for lam in lams]
    files = [f"{d}/cell_m{m}_tau{tau}_lam{lam}.jsonl" for m, tau, lam in cells]  # the 48 raw cells
    files += [f"{d}/audit_m100_tau1_lam0.0001.txt", f"{d}/audit_m100_tau0.1_lam3e-05.txt",
              f"{d}/audit_m100_tau0.1_lam0.01.txt",
              f"{d}/continuation_m100_tau1_lam3e-05.txt", f"{d}/continuation_m100_tau0.1_lam3e-05.txt",
              f"{d}/continuation_m8_tau0.1_lam0.0001.txt",
              f"{d}/summary.txt", f"{d}/summary_table.md", f"{d}/grid.log", f"{d}/extra.log"]
    return files


IMPORT = re.compile(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(MAIS05(?:Research)?(?:\.\w+)+)")


def lean_set():
    """Project modules reachable by imports from the two root files. A module that is imported but missing stays
    in the list (and is reported); it cannot be expanded further."""
    seen, todo = set(), ["MAIS05.lean", "MAIS05Research.lean"]
    while todo:
        path = os.path.join(ROOT, todo.pop())
        if not os.path.isfile(path):
            continue
        for line in open(path, encoding="utf-8"):
            m = IMPORT.match(line)
            if m:
                rel = m.group(1).replace(".", "/") + ".lean"
                if rel not in seen:
                    seen.add(rel)
                    todo.append(rel)
    return sorted(seen)


def find_sos_set():
    d = "certificates/theorem-U/find_sos"
    return [f"{d}/{f}" for f in ("README.md build_K.py symmetry.py reduce.py sos_sdp.py lift.py "
                                 "run_eps0.2305_SCS.txt out_lift_eps0.2305_SCS.txt gram_eps0.2305_d11_maxt.npz").split()]


def blueprint_web_set():
    return (["blueprint/web/index.html", "blueprint/web/dep_graph_document.html"]
            + [f"blueprint/web/sect{k:04d}.html" for k in range(1, 12)])


# (name, globs for the directory, the advertised files in it)
SETS = [
    ("exploration", ["exploration/**/*.py", "exploration/**/out_*.txt"], exploration_set()),
    ("numerics results", ["numerics/phase8-o56-numerics/results/*", "numerics/phase8-o56-numerics/results/cell_*.jsonl"],
     numerics_results_set()),
    ("Lean modules", ["MAIS05/*.lean", "MAIS05Research/**/*.lean", "MAIS05Research/O56Refute/**/*.lean"], lean_set()),
    ("find_sos", ["certificates/theorem-U/find_sos/*"], find_sos_set()),
    ("blueprint web pages", ["blueprint/web/*.html"], blueprint_web_set()),
]


def problem(rel):
    p = os.path.join(ROOT, rel)
    if not os.path.isfile(p):
        return "MISSING"
    if os.path.getsize(p) == 0:
        return "EMPTY"
    return None


def main():
    failures, notes, set_files = [], set(), []
    for name, globs, files in SETS:
        for g in globs:
            hits = [os.path.relpath(h, ROOT) for h in glob.glob(os.path.join(ROOT, g), recursive=True)]
            hits = [h for h in hits if os.path.isfile(os.path.join(ROOT, h))
                    and "__pycache__" not in h.split(os.sep) and not h.endswith(".pyc")]
            if not hits:
                failures.append(f"GLOB MATCHES NOTHING: {g} ({name})")
            notes |= {f"NOTE: {h} matches {g} but is not advertised ({name})" for h in set(hits) - set(files)}
        set_files += [f for f in files if f not in set_files]
    individual = [f for f in INDIVIDUAL if f not in set(set_files)]
    for rel in individual + set_files:
        why = problem(rel)
        if why:
            failures.append(f"{why}: {rel}")
    for line in sorted(notes) + failures:
        print(line)
    sizes = ", ".join(f"{name} {len(files)}" for name, _, files in SETS)
    print(f"{len(individual) + len(set_files)} files checked "
          f"({len(individual)} listed individually, {len(set_files)} from directory sets: {sizes})")
    if failures:
        print(f"FAILED: {len(failures)} problem(s)")
        return 1
    print("all advertised files present and nonempty")
    return 0


if __name__ == "__main__":
    sys.exit(main())
