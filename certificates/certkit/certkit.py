"""Shared helpers for the certificate scripts in certificates/ (fail-closed status, non-destructive output,
outward-rounded decimal printing, run manifest).

Usage pattern in a certificate script::

    import certkit
    ap = certkit.parser(__doc__); ap.add_argument(...); args = ap.parse_args()
    R = certkit.Run(__file__, args.out, inputs=[...], log_name="out_certify_xxx.txt")
    R.log("...")
    R.require(cond, "reason")          # prints "NOT CERTIFIED: reason", writes the manifest, exits 2
    R.success("CERTIFIED: ...")        # only after every required condition was checked

Output directory: --out DIR, default <script folder>/runs/<script stem>-<UTC timestamp>-<pid>/ (git-ignored).
Every file is created with mode "x" (exclusive): a run never overwrites an existing file, so it cannot touch a
committed reference output or an input.  Inputs are hashed (sha256) before and after the run; a change fails the run.
The hashed inputs are always the calling script (the verifier that decides CERTIFIED) and this file (certkit.py),
plus the files the script passes: its data file and every first-party module it imports.  A missing input fails
the run.  The manifest also lists every first-party module (a file under certificates/) loaded at the end of the run.

Exit-status contract (fail-closed).  0 only after R.success("CERTIFIED: ..."), i.e. after every required check
passed.  Every failure prints a line "NOT CERTIFIED: <reason>" and exits with status 2: a failed R.require, a
missing or changed input, an invalid command line, and any unhandled exception, including one raised before the Run
exists (importing this module installs a sys.excepthook that does this).  A certificate script imports certkit
before anything else, inside a guard that also turns a failure to import certkit into "NOT CERTIFIED", status 2.

Outward rounding: lo(x, d) / hi(x, d) print a decimal number that is <= (resp. >=) the exact lower (resp. upper)
endpoint of the arb ball x (or the exact binary value of a float / Fraction).  The conversion is done in exact
rational arithmetic from the endpoint's (mantissa, exponent), so the printed bound is rigorous whenever the ball is.
"""
import argparse
import datetime
import hashlib
import json
import os
import platform
import sys
import time
import traceback
from fractions import Fraction

EXIT_NOT_CERTIFIED = 2
CERT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))     # the certificates/ folder
_CURRENT_RUN = None                                                       # the Run of this process, once created


def _guard_excepthook(et, ev, tb):
    """Top-level guard: any unhandled exception ends the process with "NOT CERTIFIED: ..." and status 2."""
    reason = f"unhandled exception {et.__name__}: {ev}"
    try:
        msg = "".join(traceback.format_exception(et, ev, tb)).rstrip()
        run = _CURRENT_RUN
        if run is not None and not run._done:
            run._done = True
            run.log(msg)
            run.log(f"NOT CERTIFIED: {reason}")
            run._manifest("NOT CERTIFIED", reason)
        else:
            print(msg, file=sys.stderr, flush=True)
            after = " (raised after the run had finished)" if run is not None else ""
            print(f"NOT CERTIFIED: {reason}{after}", flush=True)
    except BaseException:                                   # noqa: BLE001  (still exit 2 below)
        pass
    finally:
        for fh in (sys.stdout, sys.stderr):
            try:
                fh.flush()
            except Exception:                               # noqa: BLE001
                pass
        os._exit(EXIT_NOT_CERTIFIED)


sys.excepthook = _guard_excepthook


# ------------------------------------------------------------------ exact outward-rounded decimal printing
def _to_fraction(x, side):
    """Exact rational value of the lower (side = -1) or upper (side = +1) endpoint of x.
    x: flint.arb, float, int or Fraction.  Returns Fraction, or the strings '-inf', '+inf', 'nan'."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int) and not isinstance(x, bool):
        return Fraction(x)
    if isinstance(x, float):
        if x != x:
            return "nan"
        if x in (float("inf"), float("-inf")):
            return "+inf" if x > 0 else "-inf"
        return Fraction(x)
    # numpy scalars
    if hasattr(x, "dtype") and hasattr(x, "item"):
        return _to_fraction(x.item(), side)
    # flint.arb
    if hasattr(x, "lower") and hasattr(x, "upper"):
        if x.is_nan():
            return "nan"
        e = x.lower() if side < 0 else x.upper()
        if not e.is_finite():
            return "-inf" if side < 0 else "+inf"
        if not e.is_exact():
            raise ValueError("arb endpoint is not exact")
        man, ex = e.man_exp()
        man, ex = int(man), int(ex)
        return Fraction(man * 2 ** ex) if ex >= 0 else Fraction(man, 2 ** (-ex))
    raise TypeError(f"cannot convert {type(x).__name__} to an exact endpoint")


def _floor_div(a, b):
    return a // b


def _ceil_div(a, b):
    return -((-a) // b)


def _fmt_fixed(q, digits, up):
    scale = 10 ** digits
    num, den = q.numerator * scale, q.denominator
    k = _ceil_div(num, den) if up else _floor_div(num, den)
    sign = "-" if k < 0 else ""
    k = abs(k)
    if digits == 0:
        return f"{sign}{k}"
    s = str(k).rjust(digits + 1, "0")
    return f"{sign}{s[:-digits]}.{s[-digits:]}"


def _fmt_sci(q, digits, up):
    """digits = number of digits after the point of the mantissa (like Python's '.{digits}e')."""
    if q == 0:
        return f"{0:.{digits}e}"
    a = abs(q)
    E = len(str(a.numerator)) - len(str(a.denominator))          # guess of floor(log10 a), off by at most 1
    while Fraction(10) ** E > a:
        E -= 1
    while Fraction(10) ** (E + 1) <= a:
        E += 1
    for _ in range(2):
        scaled = q / (Fraction(10) ** (E - digits))
        k = _ceil_div(scaled.numerator, scaled.denominator) if up else _floor_div(scaled.numerator, scaled.denominator)
        if len(str(abs(k))) > digits + 1:                            # carry, e.g. 9.999 -> 10.00
            E += 1
            continue
        if len(str(abs(k))) < digits + 1 and k != 0:                 # negative q rounded toward 0 below 10^E
            E -= 1
            continue
        break
    sign = "-" if k < 0 else ""
    s = str(abs(k))
    mant = s[0] + ("." + s[1:] if digits > 0 else "")
    return f"{sign}{mant}e{E:+03d}"


def _fmt(x, digits, style, side):
    q = _to_fraction(x, side)
    if isinstance(q, str):
        return q
    up = side > 0
    return _fmt_sci(q, digits, up) if style == "e" else _fmt_fixed(q, digits, up)


def lo(x, digits=6, style="f"):
    """Decimal string <= the exact lower endpoint of x (rounded toward -inf)."""
    return _fmt(x, digits, style, -1)


def hi(x, digits=6, style="f"):
    """Decimal string >= the exact upper endpoint of x (rounded toward +inf)."""
    return _fmt(x, digits, style, +1)


def interval(x, digits=6, style="f"):
    """'[lo, hi]' with outward rounding of both endpoints of x."""
    return f"[{lo(x, digits, style)}, {hi(x, digits, style)}]"


# ------------------------------------------------------------------ command line, output directory, status
class _Parser(argparse.ArgumentParser):
    def error(self, message):
        """An invalid command line is a failure: usage on stderr, "NOT CERTIFIED: ..." and status 2."""
        self.print_usage(sys.stderr)
        print(f"NOT CERTIFIED: invalid command line: {message}", flush=True)
        sys.exit(EXIT_NOT_CERTIFIED)


def parser(doc=None):
    ap = _Parser(description=(doc or "").split("\n")[0], formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", default=None,
                    help="output directory (default: a new <script folder>/runs/<stem>-<UTC time>-<pid>/); "
                         "files are created exclusively and never overwritten")
    return ap


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def default_out_dir(script_file):
    here = os.path.dirname(os.path.abspath(script_file))
    stem = os.path.splitext(os.path.basename(script_file))[0]
    ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    return os.path.join(here, "runs", f"{stem}-{ts}-{os.getpid()}")


def _versions():
    v = {"python": sys.version.split()[0], "platform": platform.platform()}
    for mod in ("numpy", "scipy", "flint"):
        try:
            v[mod] = __import__(mod).__version__
        except Exception:                                   # noqa: BLE001  (module absent: record nothing)
            pass
    v["threads_env"] = {k: os.environ.get(k) for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS")}
    return v


class Run:
    """One script run: output directory, tee'd log file, input hashes, manifest and fail-closed exit."""

    def __init__(self, script_file, out=None, inputs=(), log_name=None, kind="certificate"):
        """inputs: the data file(s) and the first-party modules the script imports; the script itself and
        certkit.py are always added.  All are hashed now and again before success."""
        global _CURRENT_RUN
        self.script = os.path.abspath(script_file)
        self.dir = os.path.abspath(out) if out else default_out_dir(script_file)
        self.kind = kind
        self.t0 = time.time()
        self.started = datetime.datetime.now(datetime.timezone.utc).isoformat()
        self.inputs = {}
        self.outputs = []
        self._log = None
        self._done = False
        _CURRENT_RUN = self                                 # from now on the guard also writes the manifest
        os.makedirs(self.dir, exist_ok=True)
        if log_name:
            self._log = self.open(log_name, "x")
        paths = [self.script, os.path.abspath(__file__)] + [os.path.abspath(p) for p in inputs]
        for p in dict.fromkeys(paths):                      # de-duplicated, order kept
            self.inputs[p] = sha256(p) if os.path.isfile(p) else None
        missing = [p for p, h in self.inputs.items() if h is None]
        if missing:
            self.fail(f"input file(s) missing: {missing}")

    # files -----------------------------------------------------------------
    def path(self, name):
        p = os.path.join(self.dir, name)
        if os.path.exists(p):
            raise FileExistsError(f"refusing to overwrite {p}")
        self.outputs.append(p)
        return p

    def open(self, name, mode="x"):
        if "x" not in mode:
            raise ValueError("outputs are created exclusively (mode 'x')")
        return open(self.path(name), mode)

    def save_npy(self, name, arr):
        import numpy as np
        with open(self.path(name), "xb") as fh:
            np.save(fh, arr)

    def savez(self, name, **arrays):
        import numpy as np
        with open(self.path(name), "xb") as fh:
            np.savez(fh, **arrays)

    # log -------------------------------------------------------------------
    def log(self, *a, end="\n"):
        s = " ".join(str(x) for x in a)
        print(s, end=end, flush=True)
        if self._log is not None:
            self._log.write(s + end)
            self._log.flush()

    # status ----------------------------------------------------------------
    def _manifest(self, status, reason=None, fh=None):
        inputs_after = {}
        for p, h in self.inputs.items():
            inputs_after[p] = sha256(p) if os.path.exists(p) else None
        if self._log is not None and not self._log.closed:
            self._log.close()
        outs = {p: sha256(p) for p in self.outputs if os.path.exists(p)}
        rec = dict(script=self.script, argv=sys.argv, cwd=os.getcwd(), kind=self.kind, status=status, reason=reason,
                   started_utc=self.started, runtime_s=round(time.time() - self.t0, 3), versions=_versions(),
                   inputs_sha256_before=self.inputs, inputs_sha256_after=inputs_after, outputs_sha256=outs,
                   first_party_modules_loaded=_first_party_modules())
        if fh is None:
            fh = open(os.path.join(self.dir, "manifest.json"), "x")
        with fh:
            json.dump(rec, fh, indent=1)
        return inputs_after

    def fail(self, reason):
        if self._done:
            raise RuntimeError("Run already finished")
        self._done = True
        self.log(f"NOT CERTIFIED: {reason}")
        self._manifest("NOT CERTIFIED", reason)
        sys.exit(EXIT_NOT_CERTIFIED)

    def require(self, cond, reason):
        """Fail closed unless cond is exactly True (arb comparisons that are undecided count as failure)."""
        ok = cond is True or (type(cond).__module__ == "numpy" and type(cond).__name__ in ("bool", "bool_")
                              and bool(cond))
        if not ok:
            self.fail(reason)

    def success(self, line, status="CERTIFIED"):
        if self._done:
            raise RuntimeError("Run already finished")
        changed = [p for p, h in self.inputs.items() if not os.path.exists(p) or sha256(p) != h]
        if changed:
            self.fail(f"input file(s) changed during the run: {changed}")
        self._done = True
        # Create the manifest file before the success line is printed, so that a manifest that cannot be written
        # fails the run (NOT CERTIFIED, exit 2) before anything says CERTIFIED.
        fh = open(os.path.join(self.dir, "manifest.json"), "x")
        self.log(line)
        print(f"output directory: {self.dir}", flush=True)       # stdout only: keeps the log machine-independent
        self._manifest(status, fh=fh)

    def finish(self, status="EVIDENCE"):
        """End an evidence (non-certificate) run: check inputs, write the manifest, print nothing to the log."""
        if self._done:
            raise RuntimeError("Run already finished")
        changed = [p for p, h in self.inputs.items() if not os.path.exists(p) or sha256(p) != h]
        if changed:
            self.fail(f"input file(s) changed during the run: {changed}")
        self._done = True
        print(f"output directory: {self.dir}", flush=True)
        self._manifest(status)


def _first_party_modules():
    """Files of the modules loaded from the certificates/ folder (the script itself is __main__)."""
    files = set()
    for mod in list(sys.modules.values()):
        f = getattr(mod, "__file__", None)
        if f and os.path.abspath(f).startswith(CERT_ROOT + os.sep):
            files.add(os.path.abspath(f))
    return sorted(files)
