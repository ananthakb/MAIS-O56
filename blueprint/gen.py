#!/usr/bin/env python3
r"""Generate blueprint/src/content.tex from the node list below and the Lean dependency dump.

Adapted from the Bruhat-Tits blueprint pipeline (ananthakb/Bruhat-Tits-lean, blueprint/gen.py).

There are two kinds of node.

* **Lean nodes** carry Lean declarations (`decls`).  Their statement gets `\leanok`, and a result's
  proof gets `\leanok` too.  Their `\uses` edges are computed from the code, not written by hand:
  a node uses another node if one of its declarations refers, directly or through helper
  declarations that belong to no node, to a declaration of the other node.
* **Manual nodes** carry no owned declaration.  They are the certified computation that
  establishes the finite hypothesis `SOSCert`, the main theorem that combines it with Lean, and the
  older cross-check computations.  Their edges (`uses` for the statement, `puses` for the proof)
  are written below.  A manual node may display Lean names (`refs`) without owning them: its
  statement then gets `\leanok` (status *stated*), but its proof never does.

Edges are transitively reduced over the union of both kinds, so the graph shows direct
dependencies only.  Every Lean name (owned or displayed) must exist in the library, every manual
edge must name a node, and the graph must be acyclic; otherwise generation fails.  This name
check is the same as `lake exe checkdecls blueprint/lean_decls`, which the build also runs.

Usage (from the repository root):
    lake env lean blueprint/DumpDeps.lean > blueprint/deps.jsonl
    python3 blueprint/gen.py
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent
O = "MAIS05.O56."
M = "MAIS05."
SOS = O + "SOS."


def L(prefix, names):
    return [prefix + n for n in names.split()]


# Numbers of the certified computation `certify_lean_hyp.py` (from
# certificates/theorem-U/out_certify_lean_hyp.txt).  `None` prints a visible placeholder.
PENDING = r"\textbf{[pending: certify\_lean\_hyp.py]}"
CERT = {
    "eta": r"5.142\times10^{-12}",       # decimal witness for the SOS residual sum (1)
    "delta": r"1.897\times10^{-30}",     # decimal witness for the off-affine Fourier mass (2)
    "m0": "0.2304999999948583",          # lower bound for eps0 - eta - delta (3)
    "time": r"138\,s, 2026-12-06",       # wall-clock time of the reference run
}


def cert(key):
    return PENDING if CERT[key] is None else CERT[key]


def bound(lhs, rel, key):
    """`$lhs rel value$`, or the placeholder if the value is pending."""
    v = CERT[key]
    return f"${lhs}{rel}$ {PENDING}" if v is None else f"${lhs}{rel}{v}$"


def chapter(title, intro=""):
    return {"chapter": title, "intro": intro}


def node(label, env, title, decls, text, proof=None, *, uses=(), puses=(), refs=(), stated=True):
    return {"label": label, "env": env, "title": title, "decls": list(decls), "text": text,
            "proof": proof, "uses": list(uses), "puses": list(puses), "refs": list(refs),
            "stated": stated}


OVERVIEW = (r"""
\paragraph{The claim.} Conjecture~5.6 of the MAIS-A5 research agenda (formal statement
\texttt{MAIS05.O56}, Definition~\ref{def:O56}) is false: Theorem~\ref{thm:main}.

\paragraph{The argument in one line.}
\[
\text{Arb} \;\Longrightarrow\; \texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta
\;\overset{\text{Lean}}{\Longrightarrow}\; \neg\,\texttt{O56}.
\]
The first step is the one computation outside Lean (Theorem~\ref{thm:SOSCert-holds}).
\texttt{SOSCert} (Definition~\ref{def:SOSCert}) is a Lean \emph{definition}: a finite statement about
the $169$ sample matrices $K(2\pi a/13, 2\pi b/13)$ of an explicitly defined $210\times210$ matrix family
\texttt{Kfam}, a factor $Y$ and three real numbers. Everything from \texttt{SOSCert} to $\neg\texttt{O56}$
is proved in Lean (Theorem~\ref{thm:not-O56-of-SOSCert}); this includes the steps that were pen and
paper in earlier versions of the proof: the extended pair model and the reduction
$\mathbb T^7\to\mathbb T^2$ (Prop.~R), the exact Fourier structure (Prop.~F$'$) and the SOS lemma.

\paragraph{How to read this blueprint.} Every node has one of three statuses, shown as a stripe
and a pill on the chapter pages and as the fill of the node in the dependency graph.
\begin{itemize}
\item \textbf{Proved in Lean}: the statement and its proof are formalized, with no \texttt{sorry}.
\item \textbf{Stated in Lean}: a Lean definition; or a result whose statement is a Lean proposition but
  whose proof is outside Lean. Exactly two results are of the second kind:
  Theorem~\ref{thm:SOSCert-holds} (the certified computation) and Theorem~\ref{thm:main}, which
  combines it with the Lean theorem.
\item \textbf{Not in Lean}: the older cross-check computations, which are \emph{not used} by the proof.
\end{itemize}
Edges are computed from the Lean code (the transitive reduction of the declarations' actual
dependencies), except for the edges of the nodes that are not proved in Lean.

\paragraph{What Lean checks.} The theorems \texttt{MAIS05.O56.not\_O56\_of\_SOSCert} and
\texttt{not\_O56At\_of\_SOSCert}: for every factor $Y$ and all reals $\varepsilon_0,\eta,\delta$,
\texttt{SOSCert}\,$Y\,\varepsilon_0\,\eta\,\delta$ implies $\neg\texttt{O56}$, and
$\neg\texttt{O56At}(m,\tau)$ for every $m\ge10$ and every $\tau$. \texttt{\#print axioms} gives only
\texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}; there is no \texttt{sorry},
\texttt{native\_decide} or \texttt{axiom} in \texttt{MAIS05} or \texttt{MAIS05Research}.

\paragraph{What Arb checks.} One fail-closed computation,
\texttt{certificates/theorem-U/certify\_lean\_hyp.py}, in ball arithmetic (Arb via
\texttt{python-flint}). It rebuilds \texttt{Kfam} from the Lean definitions (module
\texttt{leanmodel.py}, which mirrors them literally), reads the factor $Y$ from
\texttt{sos\_factors\_eps0.2305.npz} (exact dyadic rationals), and verifies the three conjuncts of
\texttt{SOSCert}. It prints \texttt{CERTIFIED} and exits with status $0$ only if all checks pass.
Result (Theorem~\ref{thm:SOSCert-holds}): """ + bound(r"\eta", r"\le", "eta") + ", " +
    bound(r"\delta", r"\le", "delta") + ", " + bound(r"m_0=\varepsilon_0-\eta-\delta", r"\ge", "m0") +
    r""" (reference run: """ + cert("time") + r""").
The trust base outside Lean is therefore: Arb, python-flint, the script and \texttt{leanmodel.py}, and
the claim that \texttt{leanmodel.py} computes the Lean definitions (it is cross-checked against the
independent paper-style construction \texttt{extarb.py}/\texttt{ucoeffs.py}). The factor $Y$ was found
by an untrusted SDP search; any $Y$ is legitimate, since the residual is computed against the
Lean-defined coefficients.

\paragraph{Audits.} The audits of 2026-12-06 (\texttt{notes/audits-2026-12-06/}) were run by fresh AI
agents: a mathematical referee of the proof document, an audit of the Lean statements, an audit of
the SOS certificate (mathematics and code, including a tamper test), a referee of the general
write-up, and an adversarial audit of \texttt{ExtModel.lean} and \texttt{Certificate.lean}. They found no
mathematical error and no Lean defect; the last one confirmed that the chain
\texttt{SOSCert} $\to$ \texttt{ExtPos} $\to$ \texttt{S3SOSCN} $\to$ \texttt{S3SOSC} $\to$ $\neg$\texttt{O56}
is machine-checked and that \texttt{SOSCert} is finite and not vacuous, and it flagged that the finite
hypothesis itself must be checked by a script that mirrors the Lean definitions: this is
\texttt{certify\_lean\_hyp.py} (Theorem~\ref{thm:SOSCert-holds}).
""")

NODES = [
    # ================================================================== overview
    chapter("Overview and trust base", OVERVIEW),

    # ================================================================== problem statement
    chapter("The problem statement",
            r"The Lean statement of Conjecture~5.6, in \texttt{MAIS05/Defs.lean} and "
            r"\texttt{MAIS05/Agenda.lean}. These definitions are the problem; the refutation does not "
            r"change them."),
    node("def:logit", "definition", "Parameters and logits",
         L(M, "Param logit"),
         r"For a finite group $G$ and width $m$, $\Theta_m=(\mathbb R^G)^{3m}$ is the Euclidean space "
         r"indexed by (neuron $i$, slot $u/v/w$, $g\in G$). The quadratic network has logits "
         r"$f_\theta(a,b)(c)=\sum_i (u_i(a)+v_i(b))^2 w_i(c)$."),
    node("def:keyset", "definition", "Class weights and key sets",
         L(M, "centeredLogit classWeight keySet RG"),
         r"For a class $T$ of nontrivial irreducible characters, $b_T(\theta)$ is the normalized weight "
         r"of the centred logits on the isotypic component of $T$; $\mathcal R(G)$ is the set of "
         r"classes. The key set is $K_\varepsilon(\theta)=\{T: b_T(\theta)\ge\varepsilon\}$."),
    node("def:law", "definition", "Training selections and the selection law",
         L(M, "TrainingSelection initLaw selectionLaw"),
         r"A training selection is a measurable choice of gradient-flow trajectories of "
         r"$L_\lambda=\mathrm{CE}+\lambda\|\theta\|^2$ from $\theta_0\sim N(0,\tau^2 I)$. The selection "
         r"law $\mu^\lambda_t$ is the law of $K_\varepsilon(\theta(t))$."),
    node("def:O56", "definition", "Conjecture 5.6, Lean form",
         L(M, "ForAeSmallEps O56At O56"),
         r"$\texttt{O56At}(m,\tau)$ says that $m\ge100$, $\tau>0$, selections exist, and for every "
         r"family of training selections and for a.e.\ small $\varepsilon$, "
         r"$\lim_{\lambda\to0^+}\liminf_{t\to\infty}\mu^\lambda_t(\{\mathcal R(S_3)\})=1$: both classes "
         r"$\{\mathrm{sgn},\mathrm{std}\}$ are selected with probability tending to $1$. Then "
         r"$\texttt{O56}=\forall m\ge100,\ \forall\tau>0,\ \texttt{O56At}(m,\tau)$. The audit checked "
         r"that this is faithful to the agenda's Conjecture~5.6, and if anything weaker; the source is "
         r"quoted in \texttt{MAIS05/Agenda.lean}."),

    # ================================================================== margins, capture
    chapter("Margins and uniform capture",
            r"For a general finite group: the smoothed margin is monotone along rays (L2), and a margin "
            r"barrier captures an open set of initializations uniformly in $\lambda$ (Theorem T). "
            r"Proof document \S3--\S4."),
    node("def:margin", "definition", "Margins, normalized margin, smoothed margin",
         L(O, "margin marginSet qmin gammaBar smoothedLoss smoothedMargin"),
         r"The margins are $q_{(a,b),c}(\theta)=f_\theta(a,b)(ab)-f_\theta(a,b)(c)$ for $c\ne ab$. "
         r"Further, $q_{\min}=\min q$, $\bar\gamma(\theta)=q_{\min}(\theta)/\|\theta\|^3$ and "
         r"$S(\theta)=-\log(e^{\mathcal L(\theta)}-1)/\|\theta\|^3$."),
    node("lem:L2", "lemma", "L2: radial monotonicity of the smoothed margin",
         [O + "radial_mono"],
         r"$r\,\partial_r S\ge0$ along rays. (Credited to Lyu--Li 2020, Lemma B.5/G.2, after "
         r"translation.)",
         r"An algebraic inequality on the expansion over partial choice functions."),
    node("def:barrier", "definition", r"Margin barrier $(W_\varepsilon)$",
         [O + "MarginBarrier"],
         r"A closed set $N$ in the unit sphere with a point $\varphi^*$ and a sphere-neighbourhood of "
         r"$\varphi^*$ inside $N$, a value $\gamma_\partial<\bar\gamma(\varphi^*)$ with "
         r"$\gamma_\partial\ge\bar\gamma$ on the relative boundary of $N$, and $b_T<\varepsilon$ on "
         r"$N\cap\{\bar\gamma>0\}$."),
    node("def:sgn", "definition", "The sign class",
         L(O, "sgnChar sgnClass sgnClass_mem_RG"),
         r"The sign character of $S_3$ and its class $\{\mathrm{sgn}\}\in\mathcal R(S_3)$."),
    node("thm:T", "theorem", "Theorem T: uniform capture",
         L(O, "capture capture_selection"),
         r"Under $(W_\varepsilon)$ there are a nonempty open $U$ and $\lambda_0>0$ such that, for every "
         r"$\lambda\in(0,\lambda_0)$, every training trajectory from $U$ has "
         r"$T\notin K_\varepsilon(\theta(t))$ for all $t\ge0$.",
         r"Phase 1: while the norm grows, $S$ increases (Lemma~\ref{lem:L2}). Phase 2: once the norm "
         r"stops growing, $L_\lambda$ itself is a barrier (\texttt{phase2\_real}). A connectedness "
         r"argument keeps the direction in $N$."),
    node("cor:barrier", "corollary", "A barrier refutes O56At",
         L(O, "selectionLaw_le_of_barrier not_tendsto_liminf_of_barrier not_O56At_of_barrier"),
         r"If $(W_\varepsilon)$ holds for a class $T\in\mathcal R(S_3)$ for all small $\varepsilon$, "
         r"then $\neg\texttt{O56At}(m,\tau)$ for every $\tau$. The fixed-$\varepsilon$ form also holds.",
         r"The Gaussian initial law charges the open set $U$, so "
         r"$\mu^\lambda_t(\{\mathcal R\})\le 1-N_\tau(U)$."),

    # ================================================================== abstract layer
    chapter("The abstract second-order layer",
            r"For a general finite group: a compact family of KKT points satisfying a second-order "
            r"condition is a strict local maximum of the normalized margin modulo the family, which "
            r"gives a barrier at every larger width. Proof document \S5--\S6."),
    node("lem:finsler", "lemma", "Finsler's lemma, uniform version",
         [O + "finsler_uniform"],
         r"Let $Q_G\ge0$, and let $Q_H>0$ wherever $Q_G=0$ on the unit sphere, with both continuous "
         r"over a compact parameter space. Then $Q_H+cQ_G\ge a>0$ on the unit sphere, for one $c\ge0$ "
         r"and one $a>0$.",
         r"Directed open cover of a compact set."),
    node("lem:var", "lemma", "Lemma 1: variance-penalty bound",
         [O + "variance_penalty_bound"],
         r"If $m\le q_k\le m+C$ and $\bar q$ is the $\mu$-weighted mean, then "
         r"$(\sum\mu)\,m\le\sum\mu q-\frac1C\sum\mu(q-\bar q)^2$.",
         r"Termwise $(q-m)^2\le C(q-m)$; the variance is at most the second moment."),
    node("def:smm", "definition", "Strict local maximum modulo a compact set",
         [O + "StrictMaxModulo"],
         r"$M$ is compact and nonempty and lies in the unit sphere, $\bar\gamma\equiv\gamma_s>0$ on $M$, "
         r"and $\bar\gamma<\gamma_s$ on $(V\cap S)\setminus M$ for some open $V\supseteq M$."),
    node("thm:smm-barrier", "theorem", "Barrier from a strict maximum",
         L(O, "marginBarrier_of_strictMaxModulo not_O56At_of_StrictMaxModulo"),
         r"Suppose $M$ satisfies Definition~\ref{def:smm} with $b_T<\varepsilon$ and nonzero centred "
         r"logits on $M$. Then $(W_\varepsilon)$ holds. If moreover $b_{\mathrm{sgn}}\equiv0$ on $M$, "
         r"then $\neg\texttt{O56At}(m,\tau)$.",
         r"Take a closed tube of radius $\delta$ around $M$. Its relative boundary is compact and "
         r"disjoint from $M$, so $\bar\gamma$ attains a maximum on it that is less than $\gamma_s$."),
    node("def:expansion", "definition", "Linear and quadratic parts of the margins",
         L(O, "logitD1 logitD2 marginD1 marginD2"),
         r"The linear and quadratic parts $D_1(\theta,h)$ and $D_2(\theta,h)$ of $q(\theta+h)$."),
    node("lem:expansion", "lemma", "Margins are cubic: exact expansion",
         L(O, "logit_add margin_add abs_marginD1_le abs_marginD2_le abs_margin_le"),
         r"$q(\theta+h)=q(\theta)+D_1+D_2+q(h)$ exactly. Moreover "
         r"$|D_1|\le24m\|\theta\|^2\|h\|$, $|D_2|\le24m\|\theta\|\|h\|^2$ and $|q(h)|\le8m\|h\|^3$.",
         r"\texttt{ring} for each neuron; coordinates are bounded by the norm."),
    node("def:FC", "definition", "Penalized Lagrangian and second variation",
         L(O, "FC Qform"),
         r"$F_C=\mu_0\sum_Aq-\frac{\mu_0}{C}\sum_A(q-\bar q)^2$, and "
         r"$Q(h)=h^\top K_Ch=2\|h\|^2-2\mu_0\sum_AD_2+\frac{2\mu_0}{C}\sum_A(D_1-\bar D_1)^2$."),
    node("lem:FCexp", "lemma", r"Expansion of $F_C$ with a uniform cubic remainder",
         [O + "FC_expansion"],
         r"At a KKT point with active margins equal to $1$: "
         r"$F_C(\theta+h)\le\mu_0|A|+2\langle\theta,h\rangle+\|h\|^2-Q(h)/2+C_r\|h\|^3$ for $\|h\|\le1$.",
         r"Exact expansion plus explicit bounds."),
    node("lem:qminFC", "lemma", "Lemma 1 for margins",
         [O + "qmin_le_FC"],
         r"On $V_C$ (active margins within $C/2$ of $1$, inactive margins above $1+C/2$): "
         r"$\mu_0|A|\,q_{\min}\le F_C$.",
         r"The minimum is attained on $A$; apply Lemma~\ref{lem:var}."),
    node("lem:MB", "lemma", "One-sided Morse--Bott lemma on a sphere",
         [O + "morseBott_sphere"],
         r"Let a compact differentiable family lie on a sphere. Suppose "
         r"$F(\Phi_p+h)\le F_0+2\langle\Phi_p,h\rangle+\|h\|^2-Q_p(h)/2+C_r\|h\|^3$ and "
         r"$Q_p(h)\ge m_0\|h\|^2-B\langle\Phi_p,h\rangle^2$ for "
         r"$h\perp\mathrm{range}\,D\Phi_p$. Then $F<F_0$ at points of the sphere near the family but "
         r"off it.",
         r"Take a nearest point of the family; its first-order condition gives "
         r"$h\perp\mathrm{range}\,D\Phi_p$. The sphere identity is $2\langle\Phi_p,h\rangle=-\|h\|^2$."),
    node("thm:SO", "theorem", r"Second-order condition implies a strict maximum",
         [O + "strictMaxModulo_of_secondOrder"],
         r"A compact family of KKT points on the sphere of radius $R$, with active margins $1$, "
         r"inactive margins $\ge1+C$ and the second-order condition, normalizes to a set satisfying "
         r"Definition~\ref{def:smm}.",
         r"Combine Lemmas~\ref{lem:MB}, \ref{lem:FCexp} and~\ref{lem:qminFC}."),
    node("def:pad", "definition", "Padding map",
         [O + "padParam"],
         r"Extend by zero neurons from width $n$ to width $m\ge n$. This is a linear isometry that "
         r"preserves logits."),
    node("thm:pad", "theorem", "R3: padding",
         L(O, "StrictMaxModulo.pad classWeight_padParam"),
         r"A strict maximum modulo $M$ at width $n$ gives a strict maximum modulo $\mathrm{pad}(M)$ at "
         r"every width $m\ge n$.",
         r"Margins split as core plus rest, and $|q(\text{rest})|\le8mR^3$. Hence "
         r"$\bar\gamma\le\gamma_s(1-R^2)+8mR^3<\gamma_s$ (cubic gain against quadratic cost)."),
    node("def:trapfam", "definition", "Trap family",
         [O + "TrapFamily"],
         r"A bundle of data: a family $\Phi:\mathbb R^k\to\Theta_n$ with derivative, compact range and "
         r"constant norm; an active set $A$; $\mu_0$ and $C$; active margins $1$ and slack $1+C$; the "
         r"KKT identity; $b_T\equiv0$; nonzero centred logits; and the second-order condition."),
    node("thm:trapfam", "theorem", "A trap family refutes O56",
         L(O, "TrapFamily.strictMaxModulo not_O56At_of_trapFamily not_O56_of_trapFamily"),
         r"A trap family at width $n$ refutes $\texttt{O56At}(m,\tau)$ for every $m\ge n$ and every "
         r"$\tau$.",
         r"Theorem~\ref{thm:SO}, then padding, then Theorem~\ref{thm:smm-barrier}."),

    # ================================================================== S3 family
    chapter("The S3 trap family",
            r"The concrete seven-parameter family $\Phi:\mathbb R^7\to\Theta_{10}$ for $S_3$, its exact "
            r"logits and margins, and the KKT identity. Proof document \S5."),
    node("def:fam", "definition", r"The representation, $\kappa$, the family $\Phi$, the active set",
         L(O, "rho κ fam Afam famD"),
         r"$\rho$ is the standard representation of $S_3$ in the orthonormal basis "
         r"$e_1=(1,-1,0)/\sqrt2$, $e_2=(1,1,-2)/\sqrt6$; $\kappa=5^{-1/3}$; the family "
         r"$\Phi:\mathbb R^7\to\Theta_{10}$ with $p=(\alpha,\beta,t_0,\ldots,t_4)$, where neuron $(j,s)$ "
         r"has $u=\kappa\,p_j^\top\rho(\cdot)q$, $v=\kappa\,q^\top\rho(\cdot)r_j$ and "
         r"$w=\kappa\,p_j^\top\rho(\cdot)r_j$, with $p_j=e(\alpha+j\pi/5)$, $r_j=e(\beta+3j\pi/5)$ and "
         r"$q=e(t_j+s\pi/2)$; the active set $A$ of the 108 margins with $abc^{-1}$ a transposition; "
         r"and the derivative $D\Phi$."),
    node("prop:F", "proposition", "Prop. F: exact logits and margins",
         L(O, "κ_cube logit_fam margin_fam' Afam_card norm_fam_eq"),
         r"$\kappa^3=1/5$ and $f_{\Phi(p)}=\frac52\kappa^3\chi_{\mathrm{std}}(abc^{-1})$. The margins "
         r"are $1$ on $A$ ($|A|=108$) and $3/2$ on the remaining $72$, and "
         r"$\|\Phi(p)\|=\sqrt{90}\,\kappa$, for every $p$.",
         r"The matrices $M_j=p_jr_j^\top$ form a regular simplex: the sums over fifth roots of unity "
         r"vanish. The pair identity, Schur orthogonality over $S_3$, and counting by \texttt{decide} "
         r"finish the proof."),
    node("lem:K", "lemma", "Lemma K: KKT with one multiplier",
         [O + "kkt_fam"],
         r"$\frac1{9\kappa}\sum_{x\in A}D_1(\Phi(p),h)_x=2\langle\Phi(p),h\rangle$ for all $p$ and $h$.",
         r"Gradient identities for the $u$, $v$ and $w$ blocks via the $\nu$-template."),
    node("prop:sgn", "proposition", r"The trap ignores sgn",
         L(O, "classWeight_fam_sgn centeredLogit_fam_ne"),
         r"$b_{\mathrm{sgn}}(\Phi(p))=0$ exactly, and the centred logits are nonzero.",
         r"Character orthogonality."),
    node("lem:famreg", "lemma", "Regularity and compactness",
         L(O, "contDiff_fam hasFDerivAt_famD isCompact_range_fam"),
         r"$\Phi$ is $C^\infty$, and its range is compact ($2\pi$-periodicity).",
         r"Composition of smooth maps; the range is the image of $[0,2\pi]^7$."),
    node("def:s3trap", "definition", "The trap family, given the second-order condition",
         L(O, "S3SOSC s3TrapFamily"),
         r"$\texttt{S3SOSC}\,C$ is the second-order condition in the \texttt{TrapFamily} form. Given "
         r"it with $0<C\le1/2$, the data above form a \texttt{TrapFamily S3 10 7 sgnClass}."),
    node("thm:S3SOSC", "theorem", r"The second-order condition refutes O56",
         L(O, "not_O56At_of_S3SOSC not_O56_of_S3SOSC"),
         r"If $0<C\le1/2$ and $\texttt{S3SOSC}\,C$, then $\neg\texttt{O56}$, and "
         r"$\neg\texttt{O56At}(m,\tau)$ for every $m\ge10$ and every $\tau$.",
         r"Theorem~\ref{thm:trapfam} applied to \texttt{s3TrapFamily}."),

    # ================================================================== bridge
    chapter("The bridge to normal-space positivity",
            r"The second-order condition only needs positivity of $K_C(p)$ on the normal spaces "
            r"$N_p=\mathrm{span}(\Phi_p,D\Phi_p)^\perp$, because $K_C\Phi=-2\Phi$ in the radial "
            r"direction. Proof document \S6.6."),
    node("lem:radial", "lemma", r"$K_C\Phi=-2\Phi$: the radial direction",
         L(O, "marginD2_add_smul_self Qform_add_smul_self"),
         r"$D_2(\theta,h+t\theta)=D_2+2tD_1+3t^2q$. At a KKT point with active margins $1$: "
         r"$Q(n+t\theta)=Q(n)-4t\langle\theta,n\rangle-2t^2\|\theta\|^2$.",
         r"Euler identities for cubic forms, and $3\mu_0|A|=2\|\theta\|^2$ from KKT."),
    node("lem:tangent", "lemma", "A constant-norm family is tangent to its sphere",
         [O + "inner_fderiv_eq_zero_of_norm_const"],
         r"$\langle\Phi(p),D\Phi(p)v\rangle=0$.",
         r"Uniqueness of the derivative of the constant function $\|\Phi\|^2$."),
    node("def:SOSCN", "definition", r"Normal-space positivity \texttt{S3SOSCN}",
         [O + "S3SOSCN"],
         r"$\texttt{S3SOSCN}\,C$: there is $m_0>0$ such that for all $p\in\mathbb R^7$ and all "
         r"$n\perp\Phi(p)$ with $n\perp\mathrm{range}\,D\Phi(p)$, "
         r"$m_0\|n\|^2\le n^\top K_C(p)\,n$ (that is, "
         r"$\lambda_{\min}(K_C(p)|_{N_p})\ge m_0$), with $\mu_0=1/(9\kappa)=5^{1/3}/9$."),
    node("lem:bridge", "lemma", "Bridge: normal-space positivity gives the TrapFamily form",
         L(O, "sosc_of_normal S3SOSC_of_S3SOSCN"),
         r"If $Q\ge m_0\|n\|^2$ on $N_p$, then "
         r"$Q(h)\ge m_0\|h\|^2-\frac{m_0+2}{R^2}\langle\Phi_p,h\rangle^2$ for all "
         r"$h\perp\mathrm{range}\,D\Phi_p$. Hence $\texttt{S3SOSCN}\,C$ implies $\texttt{S3SOSC}\,C$.",
         r"Write $h=n+t\Phi_p$ with $n\in N_p$ and use Lemma~\ref{lem:radial}."),
    node("thm:final-SOSCN", "theorem", r"Normal-space positivity refutes O56",
         L(O, "not_O56_of_S3SOSCN not_O56At_of_S3SOSCN not_tendsto_liminf_of_S3SOSCN"),
         r"Let $0<C\le1/2$ and assume $\texttt{S3SOSCN}\,C$. Then $\neg\texttt{O56}$, and "
         r"$\neg\texttt{O56At}(m,\tau)$ for every $m\ge10$ and every $\tau$. Moreover, for every "
         r"$\varepsilon>0$, $\tau\ne0$, $m\ge10$ and every family of selections, "
         r"$\lim_{\lambda\to0^+}\liminf_t\mu_t^\lambda(\{\mathcal R(S_3)\})=1$ fails.",
         r"Lemma~\ref{lem:bridge} gives \texttt{S3SOSC}, hence a \texttt{TrapFamily}; then apply "
         r"Theorem~\ref{thm:trapfam}."),

    # ================================================================== extended model
    chapter("The extended pair model and Prop. R",
            r"\texttt{ExtModel.lean}: the reduction of \texttt{S3SOSCN} (all $p\in\mathbb T^7$) to a "
            r"statement about a fixed extended model depending only on the two frame angles "
            r"$(\alpha,\beta)$. Proof document \S6.2--6.3; in Lean the reduction is an exact "
            r"transport, not the paper's compression argument."),
    node("def:ext", "definition", "The extended pair model",
         L(O, "ExtIdx ExtE extEmb logitExt marginExt"),
         r"$E=\mathbb R^{210}$ adds to the $180$ coordinates of $\Theta_{10}$ thirty coordinates "
         r"$\varepsilon_j(c)$, one per pair $j<5$ and $c\in S_3$. The extended logit is "
         r"$f_{\mathrm{ext}}(\theta)(a,b,c)=\sum_i(u_i(a)+v_i(b))^2w_i(c)"
         r"+\sum_j\sqrt2\,z_{j0}z_{j1}\varepsilon_j(c)=\sum_j z_j^\top W_j(c)z_j$ with "
         r"$W_j=\begin{pmatrix}w_{2j}&\varepsilon_j/\sqrt2\\ \varepsilon_j/\sqrt2&w_{2j+1}\end{pmatrix}$. "
         r"$\iota:\Theta_{10}\to E$ is the isometric slice $\varepsilon=0$."),
    node("def:QformExt", "definition", "Extended second variation",
         L(O, "marginD1Ext marginD2Ext D2bil marginD2Bil cD1Ext QformExt QbilExt"),
         r"The linear and quadratic parts of the extended margins, the symmetric bilinear form of the "
         r"quadratic part, and the extended second variation "
         r"$Q_{\mathrm{ext}}(\theta;h)=2\|h\|^2-2\mu_0\sum_AD_2+\frac{2\mu_0}{C}\sum_A(D_1-\bar D_1)^2$ "
         r"with its bilinear form $Q_{\mathrm{ext}}(\theta;h,k)$."),
    node("lem:ext-expansion", "lemma", "Exact cubic expansion of the extended margins",
         L(O, "logitExt_eq logitExt_add marginExt_add D2bil_self D2bil_comm QformExt_eq_QbilExt "
              "QbilExt_comm"),
         r"$q_{\mathrm{ext}}(\theta+h)=q_{\mathrm{ext}}(\theta)+D_1+D_2+q_{\mathrm{ext}}(h)$ exactly; "
         r"$D_2$ is the diagonal of a symmetric bilinear form, and "
         r"$Q_{\mathrm{ext}}(\theta;h)=Q_{\mathrm{ext}}(\theta;h,h)$ with a symmetric bilinear form.",
         r"\texttt{ring} on the pair form $z_j^\top W_j z_j$."),
    node("def:pairRot", "definition", "Pair rotations",
         L(O, "rotM pairRot"),
         r"$\hat M(s)$, $s\in\mathbb R^5$: on pair $j$, with $R=R(s_j)$, "
         r"$(u_{2j},u_{2j+1})\mapsto R(u_{2j},u_{2j+1})$, $(v_{2j},v_{2j+1})\mapsto R(v_{2j},v_{2j+1})$ "
         r"pointwise and $W_j\mapsto RW_jR^\top$. It is a linear isometry of $E$."),
    node("thm:pairRot", "theorem", "Pair rotations are exact symmetries",
         L(O, "pairRot_pairRot pairRot_zero logitExt_pairRot QformExt_pairRot QbilExt_pairRot"),
         r"$\hat M(s)\hat M(s')=\hat M(s+s')$, and $f_{\mathrm{ext}}$, $Q_{\mathrm{ext}}$ and its "
         r"bilinear form are invariant: "
         r"$Q_{\mathrm{ext}}(\hat M\theta;\hat Mh)=Q_{\mathrm{ext}}(\theta;h)$.",
         r"$z_j^\top W_jz_j$ is invariant under $z\mapsto Rz$, $W\mapsto RWR^\top$."),
    node("def:frameMap", "definition", r"The frame map $L(\alpha,\beta)$",
         L(O, "stdMat frameMap"),
         r"On each slot function $g:S_3\to\mathbb R$, $L(\alpha,\beta)$ acts through the std matrix "
         r"$A(g)=\frac13\sum_xg(x)\rho(x)$ (the trivial and sign parts are fixed), by "
         r"$A\mapsto R_\alpha A$ on $u$-slots, $A\mapsto AR_\beta^\top$ on $v$-slots and "
         r"$A\mapsto R_\alpha AR_\beta^\top$ on $w$-slots and every $\varepsilon_j$. It is a linear "
         r"isometry."),
    node("thm:frameMap", "theorem", "Frame maps compose and commute with pair rotations",
         L(O, "frameMap_frameMap frameMap_zero frameMap_pairRot"),
         r"$L(\alpha,\beta)L(\alpha',\beta')=L(\alpha+\alpha',\beta+\beta')$, $L(0,0)=1$ and "
         r"$L(\alpha,\beta)\hat M(s)=\hat M(s)L(\alpha,\beta)$.",
         r"Rotation matrices act on different sides of the std matrix."),
    node("lem:slice", "lemma", r"The slice $\varepsilon=0$ is the true model",
         L(O, "logitExt_extEmb D1ext_extEmb D2ext_extEmb QformExt_extEmb"),
         r"$f_{\mathrm{ext}}(\iota\theta)=f_\theta$, and "
         r"$Q_{\mathrm{ext}}(\iota\theta;\iota h)=Q(\theta;h)$ (the second variation of "
         r"Definition~\ref{def:FC}).",
         r"The $\varepsilon$ terms vanish on the slice."),
    node("def:NE", "definition", "Base point, tangent vectors and the fixed normal space",
         L(O, "x₀E Tvec NE"),
         r"$x_0=\iota(\Phi(0))$, the seven tangent vectors $T_k=\iota(D\Phi(0)e_k)$, and "
         r"$\tilde N=\mathrm{span}(x_0,T_0,\ldots,T_6)^\perp\subset E$."),
    node("lem:conv", "lemma", "Convention check: the family in the extended model",
         L(O, "extEmb_fam extEmb_famD famD_eq_famDir"),
         r"For $p=(\alpha,\beta,t_0,\ldots,t_4)$: $\iota(\Phi(p))=\hat M(-t)L(\alpha,\beta)x_0$ and "
         r"$\iota(D\Phi(p)v)=\hat M(-t)L(\alpha,\beta)\iota(D\Phi(0)v)$; $D\Phi$ is given by an explicit "
         r"formula.",
         r"$q_{j,s}(t)=R(t_j)e_s$, so the pairs of $\Phi(\alpha,\beta,t)$ are rotated by $R(-t_j)$; "
         r"$p_j=R_\alpha p_j(0)$ and $r_j=R_\beta r_j(0)$. The derivative is transported by the chain "
         r"rule."),
    node("thm:transport", "theorem", "Transport of the normal space",
         [O + "normal_transport"],
         r"If $h\perp\Phi(p)$ and $h\perp\mathrm{range}\,D\Phi(p)$, then "
         r"$y=L(\alpha,\beta)^{-1}\hat M(-t)^{-1}\iota(h)$ lies in $\tilde N$ and $\|y\|=\|h\|$.",
         r"$\hat M$ and $L$ are isometries, and Lemma~\ref{lem:conv} transports $\Phi(p)$ and "
         r"$D\Phi(p)$ to $x_0$ and $T$."),
    node("def:ExtPos", "definition", r"The extended-model statement \texttt{ExtPos}",
         [O + "ExtPos"],
         r"$\texttt{ExtPos}\,C\,m_0$: for all $\alpha,\beta\in\mathbb R$ and all $y\in\tilde N$, "
         r"$m_0\|y\|^2\le Q_{\mathrm{ext}}(L(\alpha,\beta)x_0;\,L(\alpha,\beta)y)$."),
    node("thm:R", "theorem", r"Prop. R: the reduction $\mathbb T^7\to\mathbb T^2$",
         [O + "S3SOSCN_of_ExtPos"],
         r"If $m_0>0$ and $\texttt{ExtPos}\,C\,m_0$, then $\texttt{S3SOSCN}\,C$.",
         r"Given $p$ and $n\in N_p$, transport $n$ to $y\in\tilde N$ (Theorem~\ref{thm:transport}); "
         r"the slice identity and the invariance under $\hat M$ give "
         r"$Q(\Phi(p);n)=Q_{\mathrm{ext}}(L x_0;Ly)\ge m_0\|y\|^2=m_0\|n\|^2$."),
    node("lem:frame-fourier", "lemma", "Trigonometric structure of the frame map",
         L(O, "frameMono frameCoef frameMap_fourier frameMap_apply_fourier"),
         r"$L(\alpha,\beta)=\sum_{m<9}\mathrm{mono}_m(\alpha,\beta)\,C_m$ with the nine monomials "
         r"$1,\cos\alpha,\sin\alpha,\cos\beta,\sin\beta,\cos\alpha\cos\beta,\cos\alpha\sin\beta,"
         r"\sin\alpha\cos\beta,\sin\alpha\sin\beta$ and fixed linear maps $C_m$.",
         r"Expand $R_\alpha AR_\beta^\top$ entrywise."),

    # ================================================================== trig polys, DFT, SOS
    chapter("Trigonometric polynomials, DFT and SOS",
            r"\texttt{TrigPoly.lean}, \texttt{SOSLemma.lean} and \texttt{FourierSOS.lean}: a matrix "
            r"family of bidegree $\le(6,6)$ is determined by its $13\times13$ samples, and a "
            r"sum-of-Hermitian-squares identity with a small residual gives a uniform lower bound. "
            r"Proof document \S6.4."),
    node("def:trigpoly", "definition", "Two-variable trigonometric polynomials",
         L(O, "trigIdx trigBasis TrigPoly2 TrigPoly2R"),
         r"$f:\mathbb R^2\to\mathbb C$ is $\texttt{TrigPoly2}\,N$ if "
         r"$f(\alpha,\beta)=\sum_{|k|,|l|\le N}c_{kl}\,e^{i(k\alpha+l\beta)}$; \texttt{TrigPoly2R} is "
         r"the same for real-valued $f$."),
    node("lem:trig-closure", "lemma", "Closure properties",
         L(O, "TrigPoly2.const TrigPoly2.add TrigPoly2.sum TrigPoly2.mul TrigPoly2.mono "
              "TrigPoly2R.const TrigPoly2R.add TrigPoly2R.sub TrigPoly2R.sum TrigPoly2R.mul "
              "TrigPoly2R.const_mul TrigPoly2R.mono TrigPoly2R.cos_fst TrigPoly2R.sin_fst "
              "TrigPoly2R.cos_snd TrigPoly2R.sin_snd"),
         r"Constants, $\cos$ and $\sin$ of $\alpha$ or $\beta$ (degree $1$), sums, differences, "
         r"scalar multiples and finite sums; products, with degrees adding; monotonicity in $N$.",
         r"Products of basis characters are basis characters."),
    node("def:dft", "definition", "Sample points and the 2-D DFT",
         L(O, "samplePt dft2 dft2Mat"),
         r"$\mathrm{dft2}_M f(k,l)=\frac1{M^2}\sum_{a,b<M}f(2\pi a/M,2\pi b/M)\,"
         r"e^{-i(k2\pi a/M+l2\pi b/M)}$, and entrywise for matrices."),
    node("lem:roots", "lemma", "Orthogonality of roots of unity",
         [O + "sum_range_exp_samplePt"],
         r"$\sum_{a<M}e^{ij2\pi a/M}=M$ if $M\mid j$, and $0$ otherwise.",
         r"Geometric sum."),
    node("thm:sampling", "theorem", "Exact sampling",
         L(O, "dft2_eq_coeff TrigPoly2.eq_sum_dft2 eq_sum_dft2Mat map_ofReal_eq_sum_dft2Mat"),
         r"If $2N<M$, the DFT of the samples of a $\texttt{TrigPoly2}\,N$ returns its coefficients "
         r"exactly, and $f(\alpha,\beta)=\sum_{|k|,|l|\le N}\mathrm{dft2}_Mf(k,l)\,"
         r"e^{i(k\alpha+l\beta)}$ everywhere; the same for matrix-valued and real matrix-valued "
         r"families.",
         r"Lemma~\ref{lem:roots}: $|k-k'|<M$ for $|k|,|k'|\le N$."),
    node("def:sos-data", "definition", "SOS data",
         L(SOS, "box OnTorus Kz Wz resid frob vnormSq"),
         r"$K(z)=\sum_{e\in\{-1,0,1\}^2}z^e\hat K_e$, $W(z)=\sum_{q\in\{0,1\}^2}z^qY_q$, the residuals "
         r"$R_e=\hat K_e-\varepsilon_0[e=0]I-\sum_{q-p=e}Y_p^*Y_q$ and the Frobenius norm "
         r"$\|A\|_F=(\sum|A_{ij}|^2)^{1/2}$, written out explicitly; the torus "
         r"$|z_1|=|z_2|=1$."),
    node("lem:sos-identity", "lemma", "Algebraic SOS identity",
         [SOS + "Kz_sub_eq"],
         r"On the torus, $K(z)-\varepsilon_0I=W(z)^*W(z)+\sum_ez^eR_e$.",
         r"$\overline{z^p}z^q=z^{q-p}$ on the torus."),
    node("thm:sos-bound", "theorem", "SOS bound",
         L(SOS, "norm_qform_le sos_bound sos_bound_real"),
         r"If $\sum_e\|R_e\|_F\le\eta$, then $(\varepsilon_0-\eta)\|v\|^2\le\mathrm{Re}\,v^*K(z)v$ for "
         r"every $z$ on the torus and every $v$. No eigenvalue computation is needed.",
         r"$v^*W^*Wv=\|Wv\|^2\ge0$, and $|v^*Av|\le\|A\|_F\|v\|^2$ (Cauchy--Schwarz)."),
    node("def:fourier-split", "definition", "Affine and off-affine Fourier coefficients",
         L(O, "cfMat khatOf affIdx offIdx epsE"),
         r"For a real family $K(\alpha,\beta)$: \texttt{cfMat} are the $13\times13$ DFT coefficients of "
         r"its samples, $\hat K_e=\texttt{cfMat}(3e_1,3e_2)$ for $e\in\{-1,0,1\}^2$, and "
         r"$\varepsilon_E(K)=\sum\|\texttt{cfMat}(k,l)\|_F$ over the other $(k,l)\in[-6,6]^2$."),
    node("lem:fourier-split", "lemma", "Fourier decomposition",
         [O + "map_eq_Kz_add_rest"],
         r"If every entry of $K$ is $\texttt{TrigPoly2R}\,6$, then "
         r"$K(\alpha,\beta)=K(e^{3i\alpha},e^{3i\beta})+\sum_{\mathrm{off}}e^{i(k\alpha+l\beta)}"
         r"\texttt{cfMat}(k,l)$.",
         r"Exact sampling with $2\cdot6<13$, split by frequency."),
    node("thm:fourier-sos", "theorem", "Uniform bound from finitely many samples",
         [O + "fourier_sos_bound"],
         r"If every entry of $K$ is $\texttt{TrigPoly2R}\,6$ and the SOS residual of $\hat K$ is at most "
         r"$\eta$, then $(\varepsilon_0-\eta-\varepsilon_E(K))\|v\|^2\le v^\top K(\alpha,\beta)v$ for "
         r"all $\alpha,\beta$ and all real $v$.",
         r"Lemma~\ref{lem:fourier-split}, the SOS bound on the affine part, and "
         r"$|v^\top Av|\le\|A\|_F\|v\|^2$ on the rest."),

    # ================================================================== certificate
    chapter("The certified matrix family and the finite hypothesis",
            r"\texttt{Certificate.lean}: the explicit matrix family \texttt{Kfam}, Prop.~F$'$, and the "
            r"finite hypothesis \texttt{SOSCert}; then the one computation outside Lean that "
            r"establishes it. Proof document \S6.3--6.5."),
    node("lem:frame-degree", "lemma", "The frame map has degree one",
         L(O, "trigBasis_sep TrigPoly2.mul_sep TrigPoly2R.mul_sep frameMono_trigPoly coord_trigPoly"),
         r"Every coordinate of $L(\alpha,\beta)v$ is $\texttt{TrigPoly2R}\,1$. A product "
         r"$f(\alpha)g(\beta)$ of degree-$\le N$ polynomials in one variable each has degree $\le N$ in "
         r"each variable.",
         r"Lemma~\ref{lem:frame-fourier}."),
    node("lem:Qbil-degree", "lemma", "Degrees of the margin terms",
         L(O, "zE_trigPoly pairTri_trigPoly marginD2Bil_trigPoly marginD1Ext_trigPoly "
              "cD1Ext_trigPoly QbilExt_trigPoly"),
         r"In the rotated frame, the margin terms are trilinear in the coordinates (degree $\le3$) and "
         r"$Q_{\mathrm{ext}}(Lx_0;Lh,Lk)$ has degree $\le6$ in each of $\alpha,\beta$.",
         r"Closure under products; the penalty is a product of two degree-$3$ terms."),
    node("def:Kfam", "definition", r"The certified matrix family \texttt{Kfam}",
         L(O, "μ₀ augE Qmat Kfam"),
         r"$\mu_0=1/(9\kappa)$. $\texttt{Kfam}(\alpha,\beta)=Q(\alpha,\beta)+\texttt{augE}$ "
         r"($210\times210$), where $Q(\alpha,\beta)_{ij}=Q_{\mathrm{ext}}(L x_0;Le_i,Le_j)$ with "
         r"$C=\mu_0$ (penalty $2\mu_0/C=2$) and "
         r"$\texttt{augE}=\sum_kT_kT_k^\top+3x_0x_0^\top/\|x_0\|^2$, which vanishes on $\tilde N$."),
    node("thm:Fprime", "theorem", r"Prop. F$'$: exact Fourier structure",
         [O + "Kfam_trigPoly"],
         r"Every entry of \texttt{Kfam} is a trigonometric polynomial of degree $\le6$ in each of "
         r"$\alpha,\beta$.",
         r"Lemma~\ref{lem:Qbil-degree} for $Q$; \texttt{augE} is constant."),
    node("lem:Kfam-qform", "lemma", r"\texttt{Kfam} on the normal space",
         L(O, "augE_mulVec QformExt_frame Kfam_qform"),
         r"For $y\in\tilde N$: $y^\top\texttt{Kfam}(\alpha,\beta)y=Q_{\mathrm{ext}}(Lx_0;Ly)$.",
         r"\texttt{augE} kills $\tilde N$; expand $Q_{\mathrm{ext}}$ bilinearly in coordinates."),
    node("thm:extPos-of-sos", "theorem", r"From the SOS data to \texttt{ExtPos}",
         [O + "extPos_of_sos"],
         r"If the SOS residual of $\hat K=\texttt{khatOf Kfam}$ is at most $\eta$ and "
         r"$\varepsilon_E(\texttt{Kfam})\le\delta$, then "
         r"$\texttt{ExtPos}\,\mu_0\,(\varepsilon_0-\eta-\delta)$.",
         r"Theorem~\ref{thm:fourier-sos} with Prop.~F$'$, and Lemma~\ref{lem:Kfam-qform}."),
    node("def:SOSCert", "definition", r"The finite hypothesis \texttt{SOSCert}",
         [O + "SOSCert"],
         r"For a factor $Y$ ($|\rho|\times210$ complex matrices $Y_q$, $q\in\{0,1\}^2$) and reals "
         r"$\varepsilon_0,\eta,\delta$: (1) $\sum_{e\in\{-1,0,1\}^2}\|R_e\|_F\le\eta$, where "
         r"$R_e=\hat K_e-\varepsilon_0[e=0]I-\sum_{q-p=e}Y_p^*Y_q$ and $\hat K_e$ is the $(3e_1,3e_2)$ "
         r"DFT coefficient of the $13\times13$ samples of \texttt{Kfam}; (2) "
         r"$\sum\|\hat K_{(k,l)}\|_F\le\delta$ over the other $(k,l)\in[-6,6]^2$; (3) "
         r"$0<\varepsilon_0-\eta-\delta$. Every quantity is a finite expression in the $169$ samples "
         r"$\texttt{Kfam}(2\pi a/13,2\pi b/13)$."),
    node("lem:mu0", "lemma", r"$0<\mu_0\le1/2$",
         L(O, "two_ninths_le_κ μ₀_pos μ₀_le_half"),
         r"$2/9\le\kappa$, hence $0<\mu_0=1/(9\kappa)\le1/2$.",
         r"$\kappa^3=1/5>(2/9)^3$."),
    node("thm:S3SOSCN-of-SOSCert", "theorem", r"\texttt{SOSCert} gives normal-space positivity",
         [O + "S3SOSCN_of_SOSCert"],
         r"$\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$ implies $\texttt{S3SOSCN}\,\mu_0$.",
         r"Theorem~\ref{thm:extPos-of-sos}, then Prop.~R (Theorem~\ref{thm:R})."),
    node("thm:SOSCert-holds", "theorem", r"\texttt{SOSCert} holds (certified computation)",
         [],
         r"There are a factor $Y$ ($4$ blocks of size $516\times210$) and reals $\varepsilon_0$ (the "
         r"binary double nearest $0.2305$), $\eta$, $\delta$ such that "
         r"$\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$ holds, with " + bound(r"\eta", r"\le", "eta") + ", " +
         bound(r"\delta", r"\le", "delta") + " and " +
         bound(r"m_0=\varepsilon_0-\eta-\delta", r"\ge", "m0") + r". The statement is a Lean proposition; its proof is a computation outside Lean.",
         r"Run \texttt{python3 -I certificates/theorem-U/certify\_lean\_hyp.py} (data "
         r"\texttt{sos\_factors\_eps0.2305.npz}: $F\in\mathbb C^{4\times516\times210}$ read as exact "
         r"dyadic rationals, $Y_q=F_qP$ with the coordinate permutation $P$, here the identity). In Arb ball arithmetic at "
         r"128 bits it rebuilds the $169$ samples of \texttt{Kfam} from the Lean definitions "
         r"(\texttt{leanmodel.py}), takes the DFT, and bounds the two Frobenius sums of "
         r"\texttt{SOSCert}; it checks conjunct (3) for outward-rounded decimal values in exact "
         r"rational arithmetic, prints \texttt{CERTIFIED} and exits with status $0$; on any failed "
         r"check it prints \texttt{NOT CERTIFIED} and exits with status $2$. Reference run: " +
         cert("time") + r". Output: \texttt{certificates/theorem-U/out\_certify\_lean\_hyp.txt}. It also "
         r"cross-checks \texttt{Kfam}, entry by entry at four sample points, against the independent "
         r"paper-style construction, and the Lean formulas against each other (not used in the bound). The factor was found by an untrusted SDP "
         r"(\texttt{find\_sos/}); the true minimum of the affine part is about $0.230946$.",
         uses=["def:SOSCert"], refs=[O + "SOSCert"]),
    node("comp:ut-sos", "computation", "Certificate U, paper form (cross-check, not used)",
         [],
         r"\texttt{certificates/theorem-U/certify\_ut\_sos.py} certifies, with the same factor data, "
         r"the paper's statement $\lambda_{\min}(K_{\mathrm{ext}}|_{\tilde N})\ge0.2304999999948583$ on "
         r"the whole torus (residual $\rho\le5.1417\times10^{-12}$, $c\,\varepsilon_E\le1.81\times"
         r"10^{-30}$; about 100\,s). It builds its matrices with the paper's construction "
         r"(\texttt{ucoeffs.py}, \texttt{extarb.py}), not from the Lean definitions, so it certifies a "
         r"different finite statement from \texttt{SOSCert}. Kept as a cross-check; not used.",
         uses=["def:ExtPos"], stated=False),
    node("comp:ut-gersh", "computation", "Certificate U, Gershgorin form (cross-check, not used)",
         [],
         r"\texttt{certificates/theorem-U/certify\_ut.py}: bidisk concavity, $32\times32$ polygon "
         r"vertex pairs and Gershgorin after near-diagonalization give "
         r"$\lambda_{\min}(K_{\mathrm{ext}}|_{\tilde N})\ge0.1355012894697$ on the whole torus "
         r"(about 6\,min). An independent method for the same paper statement; not used.",
         uses=["def:ExtPos"], stated=False),
    node("comp:A", "computation", r"Certificate A: Theorem A at $p=0$ (cross-check, not used)",
         [],
         r"\texttt{certificates/theorem-A/certify\_std.py}: at $C=1/100$, 200-bit Arb, Gershgorin after "
         r"near-diagonalization: $\lambda_{\min}(K_C+TT^\top+3dd^\top/\|d\|^2)\ge0.371371$ and "
         r"$\mathrm{rank}\,D\Phi(0)=7$. Independent corroboration at $p=0$, at a different $C$ and by a "
         r"different method; not used.",
         uses=["def:FC", "def:fam"], stated=False),

    # ================================================================== main theorem
    chapter("Main theorem",
            r"The Lean theorem from \texttt{SOSCert} to $\neg\texttt{O56}$, and the main theorem: "
            r"Lean plus the one certified computation."),
    node("thm:not-O56-of-SOSCert", "theorem", r"\texttt{SOSCert} refutes O56 (Lean)",
         L(O, "not_O56_of_SOSCert not_O56At_of_SOSCert"),
         r"For every factor $Y$ and all reals $\varepsilon_0,\eta,\delta$: if "
         r"$\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$, then $\neg\texttt{O56}$, and "
         r"$\neg\texttt{O56At}(m,\tau)$ for every $m\ge10$ and every $\tau$.",
         r"Theorem~\ref{thm:S3SOSCN-of-SOSCert}, Lemma~\ref{lem:mu0} and "
         r"Theorem~\ref{thm:final-SOSCN}. \texttt{\#print axioms}: \texttt{propext}, "
         r"\texttt{Classical.choice}, \texttt{Quot.sound}."),
    node("thm:main", "theorem", "Conjecture 5.6 is false",
         [],
         r"$\neg\texttt{O56}$. More precisely, $\neg\texttt{O56At}(m,\tau)$ for every $m\ge10$ and every "
         r"$\tau$; for every $m\ge10$, $\tau>0$ and $\varepsilon\in(0,1)$ there are a nonempty open set "
         r"$U$ and $\lambda_0>0$ such that every training trajectory from $U$ with "
         r"$\lambda<\lambda_0$ has $b_{\mathrm{sgn}}<\varepsilon$ for all time.",
         r"Apply Theorem~\ref{thm:not-O56-of-SOSCert} (Lean) to the data of "
         r"Theorem~\ref{thm:SOSCert-holds} (Arb). Status: \textbf{computer-assisted}; everything "
         r"except the computation of Theorem~\ref{thm:SOSCert-holds} is checked by Lean. A Lean proof "
         r"of that computation (a verified interval checker) would make the refutation fully formal.",
         puses=["thm:SOSCert-holds", "thm:not-O56-of-SOSCert"], refs=[M + "O56", M + "O56At"]),
]


def main():
    deps = {}
    struct_fields = {}
    for line in open(ROOT / "deps.jsonl"):
        d = json.loads(line)
        deps[d["name"]] = d["uses"]
        struct_fields[d["name"]] = d.get("fields", [])
    nodes = [n for n in NODES if "label" in n]
    labels = [n["label"] for n in nodes]
    if len(set(labels)) != len(labels):
        sys.exit("duplicate labels")
    owner = {}
    missing = []
    for n in nodes:
        for name in n["decls"] + n["refs"]:
            if name not in deps:
                missing.append(name)
        for name in n["decls"]:
            if name in owner:
                sys.exit(f"{name} is owned by both {owner[name]} and {n['label']}")
            owner[name] = n["label"]
        for u in n["uses"] + n["puses"]:
            if u not in labels:
                sys.exit(f"{n['label']}: unknown node {u}")
    if missing:
        sys.exit("unknown Lean declarations: " + ", ".join(missing))

    def parent(name):
        return name.rsplit(".", 1)[0] if "." in name else None

    # statement edges (computed for Lean nodes, manual otherwise) and proof edges (manual)
    uses, puses = {}, {}
    for n in nodes:
        label, decls = n["label"], n["decls"]
        puses[label] = set(n["puses"])
        if not decls:
            uses[label] = set(n["uses"])
            continue
        found, seen, todo = set(), set(), list(decls)
        while todo:
            c0 = todo.pop()
            if c0 in seen:
                continue
            seen.add(c0)
            refs = list(deps.get(c0, ()))
            if c0 in decls and any(f in owner and owner[f] != label for f in struct_fields.get(c0, ())):
                refs = [f for f in struct_fields[c0] if f in owner] + [
                    c for c in refs if c not in struct_fields[c0]]
            for c in refs:
                if c == parent(c0) and c0 in struct_fields.get(c, ()):
                    continue  # a field does not depend on its own record
                if c in owner:
                    if owner[c] != label:
                        found.add(owner[c])
                elif c in deps and c not in seen:
                    todo.append(c)
        uses[label] = found | set(n["uses"])
    allu = {a: uses[a] | puses[a] for a in labels}

    # the graph must be acyclic
    state = {}

    def visit(a, path):
        state[a] = 1
        for b in allu[a]:
            if state.get(b) == 1:
                sys.exit("dependency cycle: " + " -> ".join(path[path.index(b):] + [b]))
            if b not in state:
                visit(b, path + [b])
        state[a] = 2

    for a in labels:
        if a not in state:
            visit(a, [a])

    # transitive reduction over statement and proof edges together
    def reach(a, skip):
        out, stack = set(), [b for b in allu[a] if b != skip]
        while stack:
            b = stack.pop()
            if b in out:
                continue
            out.add(b)
            stack.extend(allu[b])
        return out

    keep = {a: {b for b in bs if b not in reach(a, b)} for a, bs in allu.items()}

    out = ["% Generated by blueprint/gen.py from the Lean dependency dump; do not edit by hand.\n"]
    for n in NODES:
        if "chapter" in n:
            out.append(f"\n\\chapter{{{n['chapter']}}}\n")
            if n["intro"]:
                out.append(n["intro"].strip() + "\n\n")
            continue
        label, env = n["label"], n["env"]
        su = sorted(keep[label] & uses[label])
        pu = sorted(keep[label] & puses[label] - uses[label])
        out.append(f"\\begin{{{env}}}[{n['title']}]\n  \\label{{{label}}}\n")
        shown = n["decls"] or n["refs"]
        if shown:
            out.append(f"  \\lean{{{', '.join(shown)}}}\n")
        if n["decls"] or n["stated"]:
            out.append("  \\leanok\n")
        if su:
            out.append(f"  \\uses{{{', '.join(su)}}}\n")
        out.append(f"  {n['text']}\n\\end{{{env}}}\n")
        if env != "definition" and (n["decls"] or n["proof"] or pu):
            out.append("\\begin{proof}\n")
            if n["decls"]:
                out.append("  \\leanok\n")
            if pu:
                out.append(f"  \\uses{{{', '.join(pu)}}}\n")
            out.append(f"  {n['proof'] or 'Formalized in Lean.'}\n\\end{{proof}}\n")
        out.append("\n")
    (ROOT / "src" / "content.tex").write_text("".join(out))

    status = {}
    for n in nodes:
        status[n["label"]] = ("proved" if n["decls"] and n["env"] != "definition" else
                              "stated" if n["decls"] or n["stated"] else "informal")
    counts = {s: sum(1 for v in status.values() if v == s) for s in ("proved", "stated", "informal")}
    edges = sum(len(v) for v in keep.values())
    by = {s: sum(len(keep[a]) for a in labels if status[a] == s) for s in counts}
    print(f"{len(nodes)} nodes {counts}, {edges} edges (into nodes by status: {by}; "
          f"{sum(len(v) for v in allu.values())} before reduction)")
    if any(v is None for v in CERT.values()):
        print("warning: certified numbers pending (CERT in blueprint/gen.py)")


if __name__ == "__main__":
    main()
