#!/usr/bin/env python3
"""Post-process the plasTeX output of `leanblueprint web` (standard library only).

Adapted from the Bruhat-Tits blueprint pipeline (ananthakb/Bruhat-Tits-lean, scripts/).

Usage, from the repository root, after `leanblueprint web` and
`lake env lean scripts/DeclLocations.lean`:

    python3 -I scripts/postprocess-blueprint-web.py blueprint/web

Everything is computed from `blueprint/src/content.tex` and `blueprint/decl_locations.tsv`;
no generated HTML is edited by hand.  It

* pins MathJax to its self-contained SVG build and installs the theme (`styles/bt-theme.css`);
* gives every statement a status (proved / stated / informal) as a stripe and a pill;
* links each `\\lean{...}` name to its exact source line on GitHub (Mathlib docs for Mathlib);
* replaces the title page with a landing page (hero text and chapter cards);
* replaces the in-browser (WebAssembly) graph renderer with an SVG rendered at build time by
  Graphviz `dot`, with zoom, a docked statement panel, highlighting of ancestors and
  descendants, and keyboard access.

To adapt it to another project, edit the constants below.
"""
import html
import json
import os
import re
import shutil
import subprocess
import sys

# ---------------------------------------------------------------- configuration
REPO = "ananthakb/MAIS-O56"
BRANCH = "main"  # the paper link, and the fallback if `git rev-parse HEAD` fails; other links are pinned
TITLE = "Conjecture 5.6 (O56) is false"
SUBTITLE = ("MAIS-A5 Conjecture 5.6: a computer-assisted refutation, formalized in Lean 4 "
            "up to one certified finite computation")
HERO = ("Conjecture 5.6 of the MAIS-A5 agenda says that training a quadratic network on S₃ selects "
        "both nontrivial classes {sgn, std} with probability tending to 1, first as t → ∞ and then as "
        "λ → 0. It is false: for every threshold ε, an open set of initializations keeps the sign "
        "weight below ε at all times, for every small weight decay. Lean proves ¬O56 from SOSCert, a "
        "finite statement about the 169 samples of an explicit 210 × 210 matrix family, and one "
        "fail-closed Arb computation establishes SOSCert. The last chapter formalizes the paper's "
        "results beyond S₃, which the refutation does not use. Every node with a Lean counterpart links to "
        "its declarations, and its edges are computed from the Lean code.")
PROOF = "paper/o56.pdf"  # the paper, linked from the landing page (on BRANCH, not pinned to REF)
CHAPTER_REF = [  # the eyebrow of each chapter card
    "Overview",
    "Paper §2–§3",
    "Paper §5",
    "Paper §6–§7",
    "Paper §4",
    "Paper §8.8–8.9",
    "Paper §8.4–8.5",
    "Paper §8.5–8.6",
    "Paper §8.5–8.8",
    "Paper §8.10–8.11",
    "Paper §9, App. F",
]
CHAPTER_INFO = [
    "The claim, the argument in one line, what Lean checks, what the one Arb computation checks, "
    "and the audits.",
    "The quadratic network, class weights, key sets, the selection law, and Conjecture 5.6 as the "
    "Lean proposition O56.",
    "For every finite group, the smoothed margin is nondecreasing along rays, and a margin barrier "
    "traps an open set of initializations uniformly in λ (Capture).",
    "Barriers from strict local maxima, padding, the variance penalty and the nearest-point "
    "Morse–Bott lemma: a trap family refutes O56 at every larger width.",
    "A seven-parameter family Φ: ℝ⁷ → Θ₁₀ of S₃ networks with exact logits, no sign content and one "
    "KKT multiplier, and the second-order condition S3SOSC.",
    "The radial direction is an eigenvector of K_C with eigenvalue −2, so positivity on the normal "
    "spaces (S3SOSCN) suffices.",
    "Pair rotations and frame maps give the two-angle reduction: S3SOSCN on 𝕋⁷ follows from ExtPos, "
    "a bound on one fixed normal space at all frame angles.",
    "Exact sampling of trigonometric polynomials by the 13 × 13 DFT, and the sum-of-Hermitian-"
    "squares bound.",
    "The explicit matrix family Kfam, its Fourier degree, the finite certificate SOSCert and the "
    "one computation that establishes it, with three independent cross-checks.",
    "In Lean, SOSCert implies ¬O56; with the certified computation, Conjecture 5.6 is false "
    "(Pentagon trap). The local trap at the base point also follows from SOSCert.",
    "Single-irrep configurations for every group, the Hessian spectrum, nuclear decompositions, "
    "the conditional trap (its hypothesis holds for S₃), aliasing, and no aliasing for Dₙ, n ≥ 7.",
]
NODE_NAMES = {  # label -> graph label, overriding the title from content.tex
    "thm:SO": "Strict maximum from second order",
    "lem:bridge": "Bridge: S3SOSCN to S3SOSC",
    "thm:final-SOSCN": "S3SOSCN refutes O56",
    "thm:S3SOSC": "S3SOSC refutes O56",
    "thm:S3SOSCN-of-SOSCert": "Uniform second-order bound",
    "thm:extPos-of-sos": "From SOS data to ExtPos",
    "thm:not-O56-of-SOSCert": "Pentagon trap from SOSCert (Lean)",
    "thm:SOSCert-holds": "Finite certificate (Arb computation)",
    "thm:main": "Pentagon trap: Conjecture 5.6 is false",
    "comp:ut-sos": "SOS certificate, paper form (cross-check)",
    "comp:ut-gersh": "Vertex-grid certificate (cross-check)",
    "comp:A": "Local certificate at p = 0 (cross-check)",
    "def:fam": "The pentagon network Φ",
    "def:O56": "Conjecture 5.6 in Lean",
    "def:s3trap": "Pentagon trap family",
    "prop:F": "Pentagon family: exact logits (Prop. F)",
    "lem:K": "One KKT multiplier (Lemma K)",
    "thm:T": "Capture: Theorem T",
    "def:NE": "Base point and fixed normal space",
    "prop:sgn": "Pentagon family: no sign content",
    "lem:famreg": "Pentagon family: smooth, compact",
    "lem:conv": "Pentagon family in the extended model",
    "thm:R": "Two-angle reduction 𝕋⁷ → 𝕋² (Prop. R)",
    "lem:radial": "Radial direction: K_C Φ = −2Φ",
    "lem:mu0": "Bounds on μ₀",
    "thm:Fprime": "Fourier degree (Prop. F′)",
    "lem:FCexp": "Second variation of F_C",
    "ex:onecon": "One-constraint sanity check",
    "lem:elem-c": "Centring keeps template correlations",
    "ex:signonly": "Sign-only network cannot classify",
    "ex:singlemargin": "Equality for a single margin",
    "def:det": "Deterministic selection, any G",
    "cor:law-general": "No deterministic selection, any G",
    "def:HJG": "The forms H, J and Γ",
    "def:sphereHess": "Riemannian Hessian on a sphere",
    "lem:secondvar": "Second variation: value, gradient, Hessian",
    "lem:4U": "Compact Morse–Bott (extrinsic)",
    "def:trapset": "Trap set (set form)",
    "lem:MBset": "Nearest point for compact sets",
    "thm:trapset": "Trap-family theorem, any G",
    "lem:fam-fibres": "Φ is two-to-one on 𝕋⁷",
    "thm:localtrap": "Local trap from SOSCert",
    "def:orthrep": "Schur orthogonality",
    "lem:split-particular": "Splitting: trivial, real-type parts",
    "ex:nuS3": "The splitting for S₃",
    "cor:2I": "H = 2I off ρ",
    "def:config": "The configuration θ(F)",
    "thm:config": "Single-irrep configurations (1)–(5)",
    "thm:config6": "Symmetry orbit (item 6)",
    "ex:S3config": "The S₃ instance",
    "lem:torus": "Torus orbit; rank DΦ(p) = 7",
    "def:soschyp": "Second-order hypothesis (set form)",
    "thm:condtrap-S3": "The hypothesis holds for S₃",
    "prop:orbit-fails": "Orbit form fails for S₃",
    "prop:alias": "Aliasing, any G",
    "prop:alias-S3": "Aliasing for S₃",
    "prop:nogo": "No-go for invariant penalties",
    "prop:Dn": "No aliasing for Dₙ, n ≥ 7",
}
# Chapters beyond the ten colour slots of the theme: (light hue, light label ink, dark hue, dark label
# ink). Chapter 10 (Beyond S₃) is a neutral grey, distinct from the ink of chapters 0 and 9 and from
# the eight categorical hues.
EXTRA_CHAPTER_COLOURS = {10: ("#8a8a85", "#0b0b0b", "#9a9a95", "#0b0b0b")}
MATHJAX = "https://cdn.jsdelivr.net/npm/mathjax@3.2.2/es5/tex-svg-full.js"
FONTS = ("https://fonts.googleapis.com/css2?family=Hanken+Grotesk:wght@400;500;700"
         "&family=JetBrains+Mono:wght@400;500&display=swap")
PROJECT_PREFIXES = ("MAIS05", "MAIS05Research")
JQUERY = "https://code.jquery.com/jquery-1.11.1.min.js"  # the version plasTeX ships, pinned

# ---------------------------------------------------------------- paths
WEB = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "blueprint/web")
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "blueprint", "src", "content.tex")
LOCS = os.path.join(ROOT, "blueprint", "decl_locations.tsv")
THEME = os.path.join(ROOT, "scripts", "blueprint-theme.css")


def git_ref():
    try:
        return subprocess.check_output(["git", "-C", ROOT, "rev-parse", "HEAD"], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        return BRANCH


def lean_dirty():
    """Lean files that differ from HEAD: their line numbers may not match the pinned links."""
    try:
        out = subprocess.check_output(["git", "-C", ROOT, "status", "--porcelain", "--", "*.lean"],
                                      text=True)
    except (OSError, subprocess.CalledProcessError):
        return []
    return [line[3:] for line in out.splitlines() if line.strip() and not line.startswith("??")]


REF = git_ref()

# ---------------------------------------------------------------- content.tex
ENV = r"(definition|theorem|lemma|proposition|corollary|computation)"


def parse_content():
    tex = open(SRC, encoding="utf-8").read()
    chapters, nodes = [], {}
    for ci, cm in enumerate(re.finditer(r"\\chapter\{(.*?)\}\n(.*?)(?=\\chapter\{|\Z)", tex, re.S)):
        chapters.append({"title": cm.group(1), "labels": []})
        pat = re.compile(r"\\begin\{" + ENV + r"\}(?:\[(.*?)\])?\n(.*?)\\end\{\1\}"
                         r"(\s*\\begin\{proof\}(.*?)\\end\{proof\})?", re.S)
        for em in pat.finditer(cm.group(2)):
            kind, title, body, proofblk, proof = em.groups()
            label = re.search(r"\\label\{(.*?)\}", body).group(1)

            def names(cmd, s):
                m = re.search("\\\\" + cmd + r"\{(.*?)\}", s or "")
                return [x.strip() for x in m.group(1).split(",") if x.strip()] if m else []

            stated = "\\leanok" in body
            proved = bool(proofblk) and "\\leanok" in (proof or "")
            status = "proved" if proved else ("stated" if stated else "informal")
            nodes[label] = {"kind": kind, "title": title or "", "chapter": ci, "status": status,
                            "outside": status == "stated" and bool(proofblk),
                            "uses": names("uses", body), "proof_uses": names("uses", proof)}
            chapters[-1]["labels"].append(label)
    return chapters, nodes


# ---------------------------------------------------------------- TeX to Unicode (labels)
GREEK = {"alpha": "α", "beta": "β", "gamma": "γ", "Gamma": "Γ", "delta": "δ", "Delta": "Δ", "epsilon": "ϵ",
         "varepsilon": "ε", "zeta": "ζ", "eta": "η", "theta": "θ", "Theta": "Θ", "vartheta": "ϑ", "iota": "ι",
         "kappa": "κ", "lambda": "λ", "Lambda": "Λ", "mu": "μ", "nu": "ν", "xi": "ξ", "Xi": "Ξ", "pi": "π",
         "Pi": "Π", "rho": "ρ", "sigma": "σ", "Sigma": "Σ", "tau": "τ", "upsilon": "υ", "phi": "φ", "Phi": "Φ",
         "varphi": "φ", "chi": "χ", "psi": "ψ", "Psi": "Ψ", "omega": "ω", "Omega": "Ω"}
SYM = dict(GREEK, **{
    "nabla": "∇", "subseteq": "⊆", "subsetneq": "⊊", "subset": "⊂", "prec": "≺", "cong": "≅", "times": "×",
    "to": " → ", "mapsto": " ↦ ", "rightarrow": " → ", "Rightarrow": " ⟹ ", "cap": "∩", "cup": "∪",
    "sqcup": "⊔", "in": "∈", "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥", "neq": "≠", "ne": "≠",
    "emptyset": "∅", "circ": "∘", "cdot": "·", "pm": "±", "dots": "…", "ldots": "…", "cdots": "⋯",
    "vee": "∨", "natural": "♮", "prod": "∏", "sum": "Σ", "S": "§", "infty": "∞", "neg": "¬", "otimes": "⊗",
    "oplus": "⊕", "perp": "⊥", "langle": "⟨", "rangle": "⟩", "quad": " ", "qquad": " ",
    "texttt": "", "mathbb": "", "textrm": "", "text": "", "mathrm": "", "operatorname": ""})
SUP = str.maketrans("0123456789+-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻")
SUB = dict(zip("0123456789aehijklmnoprstuvx", "₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ"))
BB = {"G": "𝔾", "Q": "ℚ", "Z": "ℤ", "R": "ℝ", "N": "ℕ", "C": "ℂ", "T": "𝕋"}
CAL = {"F": "ℱ", "H": "ℋ", "L": "ℒ", "B": "ℬ", "E": "ℰ", "M": "ℳ", "R": "ℛ", "I": "ℐ"}
END = "\x00"  # marks the end of a control word, so that a later substitution cannot fuse it with letters


def unicode_title(t):
    """TeX title -> plain Unicode label.  Control words are first delimited as TeX reads them (the letters after
    the backslash; following spaces are swallowed), so `\\to\\mathbb T` cannot become `toT`."""
    t = re.sub(r"\$([^$]*)\$", lambda m: m.group(1).replace("'", "′"), t)
    t = re.sub(r"\\[,;:> ]", " ", t).replace("\\!", "")                   # spacing commands
    t = re.sub(r"(\\[A-Za-z]+)\s*", lambda m: m.group(1) + END, t)
    t = re.sub(r"\\mathbb" + END + r"(?:\{(\w)\}|(\w))", lambda m: BB.get(m.group(1) or m.group(2), m.group(1) or m.group(2)), t)
    t = re.sub(r"\\mathcal" + END + r"(?:\{(\w)\}|(\w))", lambda m: CAL.get(m.group(1) or m.group(2), m.group(1) or m.group(2)), t)
    t = re.sub(r"\\(?:mathfrak|mathsf|mathrm|mathit|operatorname|texttt|textrm|text)" + END + r"\{([^}]*)\}", r"\1", t)
    t = re.sub(r"\\(?:mathfrak|mathsf|mathrm|mathit)" + END + r"(\w)", r"\1", t)
    t = re.sub(r"\\bar" + END + r"(?:\{(\w)\}|(\w))", lambda m: (m.group(1) or m.group(2)) + "\u0304", t)
    t = re.sub(r"\\([A-Za-z]+)" + END, lambda m: SYM.get(m.group(1), m.group(1)), t)
    t = t.replace(END, "")
    t = re.sub(r"\^\{([0-9+\-]+)\}", lambda m: m.group(1).translate(SUP), t)
    t = re.sub(r"\^([0-9+\-])", lambda m: m.group(1).translate(SUP), t)
    t = re.sub(r"_\{?([0-9a-z])\}?(?![0-9A-Za-z])", lambda m: SUB.get(m.group(1), "_" + m.group(1)), t)
    t = t.replace("---", "—").replace("--", "–").replace("{", "").replace("}", "").replace("\\", "")
    return re.sub(r"\s+", " ", t).strip()


def graph_name(label, node):
    if label in NODE_NAMES:
        return NODE_NAMES[label]
    return unicode_title(node["title"]) or label


def wrap(text, width=18, lines=3):
    words, out, cur = text.split(), [], ""
    for w in words:
        if cur and len(cur) + 1 + len(w) > width:
            out.append(cur)
            cur = w
        else:
            cur = (cur + " " + w).strip()
    out.append(cur)
    if len(out) > lines:
        out = out[:lines]
        out[-1] = out[-1][: width - 1].rstrip(" ,;:") + "…"
    return out


# ---------------------------------------------------------------- Lean links
def load_locations():
    locs = {}
    if not os.path.exists(LOCS):
        print("warning: blueprint/decl_locations.tsv missing; run scripts/DeclLocations.lean")
        return locs
    for line in open(LOCS, encoding="utf-8"):
        parts = line.rstrip("\n").split("\t")
        if len(parts) == 3 and parts[1]:
            locs[parts[0]] = (parts[1], parts[2])
    return locs


def lean_href(name, locs):
    if name not in locs:
        return None
    mod, line = locs[name]
    path = mod.replace(".", "/") + ".lean"
    if mod.split(".")[0] in PROJECT_PREFIXES:
        return f"https://github.com/{REPO}/blob/{REF}/{path}" + (f"#L{line}" if line else "")
    return f"https://leanprover-community.github.io/mathlib4_docs/{mod.replace('.', '/')}.html#{name}"


def fix_lean_links(page, locs):
    """Point every doc-gen search link at the declaration's source line (or Mathlib docs)."""
    def sub(m):
        href = lean_href(html.unescape(m.group(1)), locs)
        return f'href="{html.escape(href)}" target="_blank" rel="noopener"' if href else m.group(0)
    return re.sub(r'href="https://leanprover-community\.github\.io/mathlib4_docs/find/#doc/([^"]+)"', sub, page)


# ---------------------------------------------------------------- head: MathJax, fonts, theme
MATHJAX_BLOCK = (
    '<script>window.MathJax = { tex: { inlineMath: [["\\\\(", "\\\\)"]], '
    'displayMath: [["\\\\[", "\\\\]"]] }, svg: { fontCache: "global" } };</script>\n'
    f'<script src="{MATHJAX}" async></script>\n')


def fix_head(page, title=None):
    page = re.sub(r'<script type="text/x-mathjax-config">.*?</script>\s*', "", page, flags=re.S)
    page = re.sub(r"<script>\s*MathJax\s*=.*?</script>\s*", "", page, flags=re.S)
    page = re.sub(r'<script type="text/javascript" src="https://cdn\.jsdelivr\.net/npm/mathjax@3/es5/tex-chtml\.js">\s*</script>\s*', "", page)
    theme = (f'<link rel="stylesheet" href="{FONTS}" />\n'
             '<link rel="stylesheet" href="styles/bt-theme.css" />\n')
    page = page.replace("</head>", theme + MATHJAX_BLOCK + "</head>", 1)
    if title:
        page = re.sub(r"<title>.*?</title>", f"<title>{html.escape(title)}</title>", page, count=1, flags=re.S)
    page = re.sub(r'(<h1 id="doc_title">(?:<a [^>]*>)?)[^<]*', lambda m: m.group(1) + html.escape(TITLE), page, count=1)
    return header_bar(page)


def header_bar(page):
    """The page header: every page shows the title (truncated on phones) and, on wide screens, quick links."""
    m = re.search(r"<body>\s*<header>(.*?)</header>", page, flags=re.S)
    if not m:
        return page
    inner = m.group(1)
    if 'id="doc_title"' not in inner:
        inner = inner.rstrip() + f'\n<h1 id="doc_title"><a href="index.html">{html.escape(TITLE)}</a></h1>\n'
    links = ('<nav class="bt-header-links" aria-label="Site">'
             '<a href="dep_graph_document.html">Graph</a>'
             f'<a href="https://github.com/{REPO}/blob/{BRANCH}/{PROOF}" target="_blank" rel="noopener">Paper</a>'
             f'<a href="https://github.com/{REPO}" target="_blank" rel="noopener">GitHub</a></nav>\n')
    return page[:m.start(1)] + inner + links + page[m.end(1):]


# ---------------------------------------------------------------- chapter pages: status
PILL = {"proved": "Proved in Lean", "stated": "Stated in Lean", "informal": "Not in Lean"}
OUTSIDE = "Stated in Lean, proved outside Lean"  # a result whose proof is not in Lean


def pill(node):
    return OUTSIDE if node.get("outside") else PILL[node["status"]]


def span_end(text, cls):
    """End of the first `<span class="…{cls}">…</span>` in `text`, nested spans included."""
    m = re.search(r'<span class="\w+' + cls + '">', text)
    if not m:
        return None
    depth, i = 1, m.end()
    for t in re.finditer(r"<span\b|</span>", text[i:]):
        depth += 1 if t.group(0) == "<span" else -1
        if depth == 0:
            return i + t.end()
    return None


def add_status(page, nodes):
    out, pos = [], 0
    for m in re.finditer(r'<div class="(\w+)_thmwrapper([^"]*)" id="([^"]+)">', page):
        label = m.group(3)
        if label not in nodes:
            continue
        status = nodes[label]["status"]
        out.append(page[pos:m.start()])
        out.append(m.group(0)[:-1] + f' data-status="{status}">')
        pos = m.end()
        # pill after the title (or the number if there is no title)
        rest_end = page.find("</div>", pos)
        head = page[pos:rest_end]
        end = span_end(head, "_thmtitle") or span_end(head, "_thmlabel")
        if end:
            out.append(head[:end] + f'\n    <span class="bt-pill {status}">{pill(nodes[label])}</span>')
            pos = pos + end
    out.append(page[pos:])
    return "".join(out)


def extra_chapter_css():
    """Theme rules for the chapters listed in EXTRA_CHAPTER_COLOURS, in the pattern of the theme."""
    out = []
    for i, (light, kl, dark, kd) in sorted(EXTRA_CHAPTER_COLOURS.items()):
        out.append(f":root {{ --bt-c{i}: {light}; --bt-k{i}: {kl}; }}")
        out.append(f'@media (prefers-color-scheme: dark) {{ :root:not([data-theme="light"]) '
                   f"{{ --bt-c{i}: {dark}; --bt-k{i}: {kd}; }} }}")
        out.append(f':root[data-theme="dark"] {{ --bt-c{i}: {dark}; --bt-k{i}: {kd}; }}')
        shapes = lambda st: ", ".join(f".bt-graph-box svg .node.ch{i}.{st} {el}"
                                      for el in ("polygon", "ellipse", "path"))
        out.append(f"{shapes('proved')} {{ fill: var(--bt-c{i}); stroke: var(--bt-c{i}); }}")
        out.append(f".bt-graph-box svg .node.ch{i}.proved text {{ fill: var(--bt-k{i}); }}")
        out.append(f"{shapes('stated')} {{ fill: color-mix(in srgb, var(--bt-c{i}) 20%, var(--bt-bg)); "
                   f"stroke: var(--bt-c{i}); }}")
        out.append(f"{shapes('informal')} {{ fill: var(--bt-bg); stroke: var(--bt-c{i}); "
                   f"stroke-dasharray: 4 3; }}")
        out.append(f".bt-sw.c{i} {{ background: var(--bt-c{i}); border-color: var(--bt-c{i}); }}")
        out.append(f".bt-card.c{i} {{ border-top-color: var(--bt-c{i}); }}")
    return "\n".join(out) + "\n" if out else ""


# ---------------------------------------------------------------- landing page
def landing(page, chapters, nodes):
    order = {"proved": 0, "stated": 1, "informal": 2}
    cards = []
    for ci, ch in enumerate(chapters):
        n = len(ch["labels"])
        title = unicode_title(ch["title"])
        meta = CHAPTER_REF[ci] if ci < len(CHAPTER_REF) else "Chapter " + str(ci + 1)
        count = f"{n} node{'s' if n != 1 else ''}" if n else "Read this first"
        blurb = CHAPTER_INFO[ci] if ci < len(CHAPTER_INFO) else ""
        cells = "".join(
            f'<span class="bt-cell {nodes[lab]["status"]}" title="{html.escape(unicode_title(nodes[lab]["title"]))}"></span>'
            for lab in sorted(ch["labels"], key=lambda lab: order[nodes[lab]["status"]]))
        cards.append(f'''<a class="bt-card c{ci}" href="sect{ci + 1:04d}.html">
  <span class="bt-meta">{html.escape(meta)}</span>
  <h2>{html.escape(title)}</h2>
  <p>{html.escape(blurb)}</p>
  <span class="bt-count">{count}</span>
  <span class="bt-tally" aria-hidden="true">{cells}</span>
</a>''')
    total = len(nodes)
    proved = sum(1 for x in nodes.values() if x["status"] == "proved")
    defs = sum(1 for x in nodes.values() if x["status"] == "stated" and not x["outside"])
    outside = sum(1 for x in nodes.values() if x["outside"])
    informal = [x for x in nodes.values() if x["status"] == "informal"]
    if proved + defs + outside + len(informal) != total:
        raise AssertionError("the landing-page figures do not add up to the number of nodes")
    if informal and all(x["kind"] == "computation" for x in informal):
        rest = (f", with {len(informal)} independent cross-check computation{'s' if len(informal) != 1 else ''} "
                "not in Lean")
    else:
        rest = f", with {len(informal)} not in Lean" if informal else ""
    hero = f'''<div class="bt-hero">
  <div class="bt-hero-text">
  <span class="bt-meta">{html.escape(SUBTITLE)}</span>
  <h1>{html.escape(TITLE)}</h1>
  <p class="bt-lead">{html.escape(HERO)}</p>
  <div class="bt-actions">
    <a class="bt-button primary" href="dep_graph_document.html">Dependency graph</a>
    <a class="bt-button" href="sect0001.html">Trust base</a>
    <a class="bt-button" href="https://github.com/{REPO}/blob/{BRANCH}/{PROOF}" target="_blank" rel="noopener">Paper (PDF)</a>
    <a class="bt-button" href="https://github.com/{REPO}/tree/{REF}" target="_blank" rel="noopener">Source on GitHub</a>
  </div>
  </div>
  <div class="bt-figs">
    <div class="bt-fig dark"><span class="n">{proved}</span><span class="l">results proved in Lean</span></div>
    <div class="bt-fig"><span class="n">{defs}</span><span class="l">definitions stated in Lean</span></div>
    <div class="bt-fig"><span class="n">{outside}</span><span class="l">results resting on the one Arb computation</span></div>
    <div class="bt-fig"><span class="n">{total}</span><span class="l">nodes in the graph{rest}</span></div>
  </div>
</div>
<div class="bt-section-head"><h2>Chapters</h2>
<span class="bt-key"><span><i class="bt-cell proved"></i>proved</span><span><i class="bt-cell stated"></i>stated</span><span><i class="bt-cell informal"></i>not in Lean</span></span></div>
<div class="bt-cards">
{chr(10).join(cards)}
</div>
<p class="bt-source">Built from <code>blueprint/src/content.tex</code> at commit
<a href="https://github.com/{REPO}/tree/{REF}" target="_blank" rel="noopener"><code>{REF[:7]}</code></a>.
Every <code>\\lean{{…}}</code> name is checked by <code>checkdecls</code>.</p>'''
    page = re.sub(r'<div class="titlepage">.*?</div>\s*', lambda _: hero, page, count=1, flags=re.S)
    page = re.sub(r'<nav class=local_toc>.*?</nav>\s*', "", page, count=1, flags=re.S)
    return page


# ---------------------------------------------------------------- dependency graph
def render_svg(chapters, nodes):
    gid = {lab: f"g{i}" for i, lab in enumerate(nodes)}
    dot = ['digraph G {', 'graph [rankdir=TB, nodesep=0.25, ranksep=0.55, bgcolor="transparent"];',
           'node [fontname="Helvetica", fontsize=12, margin="0.14,0.07"];', 'edge [arrowsize=0.65];']
    for lab, n in nodes.items():
        text = "\\n".join(s.replace('"', "'") for s in wrap(graph_name(lab, n)))
        if n["status"] == "proved":
            text = "✓ " + text
        shape = {"definition": "box", "computation": "hexagon"}.get(n["kind"], "ellipse")
        style = '"rounded"' if shape == "box" else '""'
        periph = 2 if n["outside"] else 1  # double border: the proof is outside Lean
        dot.append(f'"{lab}" [id="{gid[lab]}", label="{text}", shape={shape}, style={style}, '
                   f'peripheries={periph}, class="node {n["status"]} ch{n["chapter"]}"];')
    eid = 0
    edges = []
    for lab, n in nodes.items():
        for u in n["uses"] + n["proof_uses"]:
            if u in nodes:
                style = "solid" if u in n["proof_uses"] and u not in n["uses"] else "dashed"
                dot.append(f'"{u}" -> "{lab}" [id="e{eid}", style={style}, class="edge"];')
                edges.append({"id": f"e{eid}", "from": gid[u], "to": gid[lab]})
                eid += 1
    dot.append("}")
    svg = subprocess.run(["dot", "-Tsvg"], input="\n".join(dot), capture_output=True, text=True,
                         check=True).stdout
    svg = svg[svg.index("<svg"):]
    svg = re.sub(r"<!--.*?-->", "", svg, flags=re.S)
    svg = re.sub(r"<title>.*?</title>", "", svg, flags=re.S)
    svg = re.sub(r'\s(fill|stroke|font-family)="[^"]*"', "", svg)
    w = re.search(r'<svg width="([\d.]+)pt" height="([\d.]+)pt"', svg)
    svg = re.sub(r'<svg width="[\d.]+pt" height="[\d.]+pt"',
                 f'<svg id="bt-graph" role="group" aria-label="Dependency graph" data-w="{w.group(1)}" data-h="{w.group(2)}"', svg, count=1)
    # chapter chip in each node: a small square at the top-left corner of its shape
    def chip(m):
        g = m.group(0)
        pm = re.search(r'<polygon points="([^"]+)"', g)
        em = re.search(r'<ellipse cx="([-\d.]+)" cy="([-\d.]+)" rx="([\d.]+)" ry="([\d.]+)"', g)
        if pm:
            pts = [tuple(map(float, p.split(","))) for p in pm.group(1).split()]
            x, y = min(p[0] for p in pts) + 4, min(p[1] for p in pts) + 4
        elif em:
            cx, cy, rx, ry = map(float, em.groups())
            x, y = cx - rx * 0.72, cy - ry * 0.72
        else:
            return g
        return g.replace("</g>", f'<rect class="chip" x="{x:.1f}" y="{y:.1f}" width="6" height="6" rx="1"/></g>', 1)
    svg = re.sub(r'<g id="g\d+" class="node[^"]*">.*?</g>', chip, svg, flags=re.S)
    meta = {gid[lab]: {"label": lab, "name": graph_name(lab, n), "status": n["status"],
                       "pill": pill(n), "chapter": n["chapter"]} for lab, n in nodes.items()}
    return svg, meta, edges


GRAPH_JS = r"""
<script>
(function () {
  var META = __META__, EDGES = __EDGES__;
  var svg = document.getElementById("bt-graph");
  var box = document.getElementById("bt-graph-box");
  var page = document.getElementById("bt-graph-page");
  var panel = document.getElementById("bt-panel");
  var body = document.getElementById("bt-panel-body");
  var natural = parseFloat(svg.getAttribute("data-w")) * 4 / 3;
  var zoom = null; // null = fit to the box
  var parents = {}, children = {};
  Object.keys(META).forEach(function (k) { parents[k] = []; children[k] = []; });
  EDGES.forEach(function (e) { parents[e.to].push(e); children[e.from].push(e); });

  function size() {
    var w = zoom === null ? box.clientWidth - 2 : natural * zoom;
    svg.style.width = Math.max(w, 120) + "px";
    document.getElementById("bt-zoom-level").textContent = zoom === null ? "Fit" : Math.round(zoom * 100) + "%";
  }
  function setZoom(z) { zoom = z; size(); }
  document.getElementById("bt-zoom-in").onclick = function () {
    var cur = zoom === null ? (box.clientWidth - 2) / natural : zoom; setZoom(Math.min(cur * 1.25, 3)); };
  document.getElementById("bt-zoom-out").onclick = function () {
    var cur = zoom === null ? (box.clientWidth - 2) / natural : zoom; setZoom(Math.max(cur / 1.25, 0.2)); };
  document.getElementById("bt-zoom-fit").onclick = function () { setZoom(null); };
  window.addEventListener("resize", size);

  function walk(start, dir, lit, litEdges) {
    var stack = [start];
    while (stack.length) {
      var k = stack.pop();
      (dir === "up" ? parents[k] : children[k]).forEach(function (e) {
        litEdges[e.id] = true;
        var n = dir === "up" ? e.from : e.to;
        if (!lit[n]) { lit[n] = true; stack.push(n); }
      });
    }
  }
  function chips(title, list) {
    if (!list.length) return null;
    var wrapEl = document.createElement("div"); wrapEl.className = "bt-rel";
    var h = document.createElement("h3"); h.textContent = title; wrapEl.appendChild(h);
    var c = document.createElement("div"); c.className = "chips";
    list.forEach(function (k) {
      var b = document.createElement("button"); b.type = "button"; b.textContent = META[k].name;
      b.onclick = function () { select(k, true); }; c.appendChild(b);
    });
    wrapEl.appendChild(c); return wrapEl;
  }
  function select(k, focus) {
    var lit = {}, litEdges = {}; lit[k] = true;
    walk(k, "up", lit, litEdges); walk(k, "down", lit, litEdges);
    svg.classList.add("has-selection");
    svg.querySelectorAll(".node").forEach(function (g) {
      g.classList.toggle("lit", !!lit[g.id]); g.classList.toggle("selected", g.id === k);
      g.setAttribute("aria-pressed", String(g.id === k));
    });
    svg.querySelectorAll(".edge").forEach(function (g) { g.classList.toggle("lit", !!litEdges[g.id]); });
    var m = META[k];
    document.getElementById("bt-panel-title").textContent = m.name;
    body.innerHTML = "";
    var src = document.getElementById(m.label + "_modal");
    var thm = src && src.querySelector(".thm");
    if (thm) { var copy = thm.cloneNode(true); copy.removeAttribute("id"); copy.style.display = "block"; body.appendChild(copy); }
    var up = parents[k].map(function (e) { return e.from; }), down = children[k].map(function (e) { return e.to; });
    [chips("Uses", up), chips("Used by", down)].forEach(function (el) { if (el) body.appendChild(el); });
    panel.hidden = false; page.classList.remove("no-panel"); size();
    if (window.MathJax && MathJax.typesetPromise) { MathJax.typesetPromise([body]).catch(function () {}); }
    var g = document.getElementById(k);
    if (focus && g) { g.focus({ preventScroll: true }); g.scrollIntoView({ block: "nearest", inline: "nearest" }); }
  }
  function clear() {
    svg.classList.remove("has-selection");
    svg.querySelectorAll(".lit,.selected").forEach(function (g) { g.classList.remove("lit"); g.classList.remove("selected"); });
    svg.querySelectorAll(".node").forEach(function (g) { g.setAttribute("aria-pressed", "false"); });
    panel.hidden = true; page.classList.add("no-panel"); size();
  }
  svg.querySelectorAll(".node").forEach(function (g) {
    var m = META[g.id]; if (!m) return;
    g.setAttribute("tabindex", "0"); g.setAttribute("role", "button"); g.setAttribute("aria-pressed", "false");
    g.setAttribute("aria-label", m.name + ", " + m.pill.toLowerCase());
    g.addEventListener("click", function () { select(g.id, false); });
    g.addEventListener("keydown", function (ev) {
      if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); select(g.id, false); }
    });
  });
  document.getElementById("bt-panel-close").onclick = clear;
  document.addEventListener("keydown", function (ev) { if (ev.key === "Escape") clear(); });
  // Phones: legend folded, graph at a readable zoom, scrolled to the main theorem.
  if (window.matchMedia("(max-width: 700px)").matches) {
    document.getElementById("bt-legend-box").open = false;
    zoom = 0.75;
  }
  size();
  if (zoom !== null) {
    var mainId = Object.keys(META).filter(function (k) { return META[k].label === "thm:main"; })[0];
    var main = mainId && document.getElementById(mainId);
    if (main) {
      var r = main.getBoundingClientRect(), b = box.getBoundingClientRect();
      box.scrollLeft += r.left - b.left - (box.clientWidth - r.width) / 2;
      box.scrollTop += r.top - b.top - (box.clientHeight - r.height) / 2;
    }
  }
})();
</script>
"""


def graph_page(page, chapters, nodes):
    svg, meta, edges = render_svg(chapters, nodes)
    legend_status = "".join(f'<li><span class="bt-sw {s}"></span>{PILL[s]}</li>'
                            for s in ("stated", "proved", "informal")
                            if any(n["status"] == s for n in nodes.values()))
    if any(n["outside"] for n in nodes.values()):
        legend_status += '<li><span class="bt-sw stated double"></span>Proof outside Lean</li>'
    legend_ch = "".join(
        f'<li><span class="bt-sw c{i}"></span>{html.escape(re.sub(r" *[(].*", "", unicode_title(ch["title"])))}</li>'
        for i, ch in enumerate(chapters) if ch["labels"])
    ui = f'''<div class="bt-graph-page no-panel" id="bt-graph-page">
<div class="bt-graph-main">
  <div class="bt-toolbar">
    <div class="group" role="group" aria-label="Zoom">
      <button type="button" id="bt-zoom-out" aria-label="Zoom out">−</button>
      <button type="button" id="bt-zoom-fit" aria-label="Fit to width"><span id="bt-zoom-level">Fit</span></button>
      <button type="button" id="bt-zoom-in" aria-label="Zoom in">+</button>
    </div>
    <details class="bt-legend-box" id="bt-legend-box" open><summary>Legend</summary>
    <ul class="bt-legend" aria-label="Status">{legend_status}</ul>
    <ul class="bt-legend" aria-label="Chapter">{legend_ch}</ul>
    </details>
  </div>
  <div class="bt-graph-box" id="bt-graph-box">
{svg}
  </div>
  <p class="bt-graph-note">Boxes are definitions, ellipses are results, hexagons are computations
  outside Lean; a double border marks a result whose proof is outside Lean. Arrows point from a
  node to the nodes that use it (dashed: used by the statement, solid: used only by the proof). The
  colour of a node is its chapter, and its fill shows the status: a solid fill with ✓ for proved in
  Lean, a light tint for stated in Lean, and a dashed outline for not in Lean. Select a node, or focus it with Tab and press Enter, to see
  its statement and highlight everything it depends on and everything that depends on it; Esc clears.</p>
</div>
<aside class="bt-panel" id="bt-panel" hidden aria-live="polite">
  <div class="bt-panel-head"><h2 id="bt-panel-title"></h2>
  <button type="button" class="close" id="bt-panel-close">Close</button></div>
  <div id="bt-panel-body"></div>
</aside>
</div>
'''
    page = re.sub(r'<div id="Legend">.*?<div id="graph"></div>', lambda _: ui, page, count=1, flags=re.S)
    page = re.sub(r'<script src="js/d3\.min\.js"></script>\s*<script src="js/hpcc\.min\.js"></script>\s*'
                  r'<script src="js/d3-graphviz\.js"></script>\s*<script type="text/javascript">.*?</script>',
                  lambda _: GRAPH_JS.replace("__META__", json.dumps(meta, ensure_ascii=False))
                  .replace("__EDGES__", json.dumps(edges)), page, count=1, flags=re.S)
    page = page.replace('<h1 id="doc_title">Dependencies</h1>', f'<h1 id="doc_title">{html.escape(TITLE)}</h1>')
    page = page.replace('<a class="toc" href="index.html">Home</a>', '<a class="toc" href="index.html">← Home</a>')
    assert "d3-graphviz" not in page and 'id="bt-graph"' in page, "graph page layout not recognised"
    return page


# ---------------------------------------------------------------- label check
# Residues of an incomplete TeX-to-Unicode conversion: a backslash, a TeX command word left in the text (alone or
# fused with letters, as in "mapsto", "toT", "theta"), "pi" as a symbol, or a thin space "\," left as a comma.
BAD_LABEL = re.compile(
    r"\\"
    r"|mapsto|mathrm|mathcal|mathbb|mathfrak|mathsf|texttt|textrm|operatorname|varepsilon|varphi|vartheta"
    r"|subseteq|subsetneq|emptyset|nabla|Rightarrow|rightarrow|otimes|oplus|ldots|cdots|infty"
    r"|(?<![A-Za-z])to[A-Z]|(?<=[0-9⁰¹²³⁴⁵⁶⁷⁸⁹₀₁₂₃₄₅₆₇₈₉)])to(?![a-z])"
    r"|(?<![A-Za-z])pi(?![a-z])"
    r"|\b(?:alpha|beta|gamma|Gamma|delta|Delta|epsilon|zeta|eta|theta|Theta|iota|kappa|lambda|Lambda|mu|nu|xi|"
    r"Xi|Pi|rho|sigma|Sigma|tau|upsilon|phi|Phi|chi|psi|Psi|omega|Omega|cdot|circ|times|leq|geq|neq)\b"
    r"|[a-z]{2},[A-Za-z\u0370-\u03ff]")


def page_labels(name, page):
    """The generated short labels of a page: graph node texts and their panel names, landing-page tallies and
    card titles, the graph legend, and the page title."""
    labels = [m.group(1) for m in re.finditer(r"<title>(.*?)</title>", page, re.S)]
    labels += re.findall(r'<span class="bt-cell [a-z]+" title="([^"]*)"', page)
    labels += re.findall(r'<a class="bt-card[^"]*"[^>]*>\s*<span class="bt-meta">[^<]*</span>\s*<h2>(.*?)</h2>', page, re.S)
    if name == "dep_graph_document.html":
        svg = page[page.index('<svg id="bt-graph"'):page.index("</svg>")]
        labels += re.findall(r"<text[^>]*>(.*?)</text>", svg, re.S)
        labels += re.findall(r'<li><span class="bt-sw c\d+"></span>(.*?)</li>', page)
        meta = re.search(r"var META = (\{.*?\}), EDGES", page, re.S)
        labels += [v["name"] for v in json.loads(meta.group(1)).values()]
    return [html.unescape(x) for x in labels]


def check_labels(web, pages):
    bad = []
    for f in pages:
        for lab in page_labels(f, open(os.path.join(web, f), encoding="utf-8").read()):
            m = BAD_LABEL.search(lab)
            if m:
                bad.append(f"{f}: {lab!r} (at {m.group(0)!r})")
    if bad:  # an explicit raise, so that `python3 -O` cannot skip the check
        raise AssertionError("malformed labels (TeX not converted):\n  " + "\n  ".join(bad))
    return sum(len(page_labels(f, open(os.path.join(web, f), encoding="utf-8").read())) for f in pages)


# ---------------------------------------------------------------- main
def main():
    chapters, nodes = parse_content()
    locs = load_locations()
    shutil.copy(THEME, os.path.join(WEB, "styles", "bt-theme.css"))
    with open(os.path.join(WEB, "styles", "bt-theme.css"), "a", encoding="utf-8") as css:
        css.write(extra_chapter_css())
    pages = sorted(f for f in os.listdir(WEB) if f.endswith(".html"))
    for f in pages:
        path = os.path.join(WEB, f)
        page = open(path, encoding="utf-8").read()
        if 'href="styles/bt-theme.css"' in page:
            sys.exit(f"{f} is already post-processed; rebuild with `leanblueprint web` first")
        if f == "index.html":
            page = landing(fix_head(page, TITLE), chapters, nodes)
        elif f == "dep_graph_document.html":
            page = graph_page(fix_head(page, "Dependency graph · " + TITLE), chapters, nodes)
        else:
            m = re.search(r"<title>(.*?)</title>", page, re.S)
            page = fix_head(page, (unicode_title(html.unescape(m.group(1))) + " · " + TITLE) if m else TITLE)
        page = add_status(page, nodes)
        page = fix_lean_links(page, locs)
        page = page.replace('src="js/jquery.min.js"', f'src="{JQUERY}"')
        open(path, "w", encoding="utf-8").write(page)
    unlinked = sum(1 for f in pages for _ in re.finditer(
        r"mathlib4_docs/find/#doc/", open(os.path.join(WEB, f), encoding="utf-8").read()))
    counts = {s: sum(1 for n in nodes.values() if n["status"] == s) for s in PILL}
    print(f"post-processed {len(pages)} pages: {len(nodes)} nodes {counts}, "
          f"{len(locs)} declaration locations, {unlinked} Lean links left unresolved")
    print(f"label check: {check_labels(WEB, pages)} labels, none malformed")
    dirty = lean_dirty()
    if dirty:
        print(f"warning: Lean files differ from {REF[:7]} ({', '.join(dirty)}); line links may be off "
              "until the site is rebuilt from a commit")


if __name__ == "__main__":
    main()
