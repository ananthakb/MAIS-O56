"""Fail (exit 1) if any file that the READMEs or papers advertise as part of this repository is missing.
Run from the repository root: python3 -I scripts/check_artifacts.py"""
import os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REQUIRED = """
README.md LICENSE LICENSE-CC-BY-4.0 lakefile.toml lake-manifest.json lean-toolchain
MAIS05/Agenda.lean MAIS05/Defs.lean MAIS05Research/O56Refute/Certificate.lean MAIS05Research/O56Refute/ExtModel.lean
MAIS05Research/O56Refute/Bridge.lean MAIS05Research/Existence.lean
paper/o56-expository.tex paper/o56-expository.pdf
paper/companion/o56-refutation-proof.tex paper/companion/o56-refutation-proof.pdf
certificates/README.md certificates/requirements.txt certificates/certkit/certkit.py certificates/certkit/test_certkit.py
certificates/theorem-A/certify_std.py certificates/theorem-A/margin.py certificates/theorem-A/out_certify_std.txt
certificates/theorem-U/README.md certificates/theorem-U/LEAN_HYP.md certificates/theorem-U/certify_lean_hyp.py
certificates/theorem-U/leanmodel.py certificates/theorem-U/out_certify_lean_hyp.txt
certificates/theorem-U/certify_ut_sos.py certificates/theorem-U/out_certify_ut_sos.txt
certificates/theorem-U/certify_ut.py certificates/theorem-U/out_certify_ut.txt
certificates/theorem-U/extarb.py certificates/theorem-U/ucoeffs.py certificates/theorem-U/sos_factors_eps0.2305.npz
certificates/theorem-U/find_sos/README.md
numerics/phase5-certify/model.py
numerics/phase8-o56-numerics/README.md numerics/phase8-o56-numerics/s3model.py numerics/phase8-o56-numerics/check_grad.py
numerics/phase8-o56-numerics/run_cell.py numerics/phase8-o56-numerics/run_grid.sh numerics/phase8-o56-numerics/run_extra.sh
numerics/phase8-o56-numerics/analyze.py numerics/phase8-o56-numerics/audit_integration.py
numerics/phase8-o56-numerics/continuation.py numerics/phase8-o56-numerics/results/summary.txt
numerics/phase8-o56-numerics/results/summary_table.md numerics/phase8-o56-numerics/results/grid.log
numerics/phase8-o56-numerics/results/extra.log
exploration/README.md
blueprint/web/index.html blueprint/web/dep_graph_document.html blueprint/blueprint.pdf blueprint/lean_decls
blueprint/gen.py blueprint/DumpDeps.lean scripts/build-blueprint.sh scripts/postprocess-blueprint-web.py docs/BLUEPRINT.md
""".split()
missing = [p for p in REQUIRED if not os.path.isfile(os.path.join(ROOT, p))]
for p in missing:
    print("MISSING:", p)
print(f"{len(REQUIRED) - len(missing)}/{len(REQUIRED)} advertised files present")
sys.exit(1 if missing else 0)
