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
  independent cross-check computations.  Their edges (`uses` for the statement, `puses` for the proof)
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
GN = O + "General."
NUC = O + "Nuclear."
AL = O + "Alias."
NG = O + "NoGo."
GE = O + "GenExt."


def L(prefix, names):
    return [prefix + n for n in names.split()]


# Numbers of the certified computation `certify_lean_hyp.py` (from
# certificates/theorem-U/out_certify_lean_hyp.txt).  `None` prints a visible placeholder.
PENDING = r"\textbf{[pending: certify\_lean\_hyp.py]}"
CERT = {
    "eta": r"5.142\times10^{-12}",       # decimal witness for the SOS residual sum (1)
    "delta": r"1.897\times10^{-30}",     # decimal witness for the off-affine Fourier mass (2)
    "m0": "0.230499999994858",           # lower bound for eps0 - eta - delta (3); the decimal witnesses give 0.23049999999485801...
    "time": r"about 140\,s, 2026-12-06", # wall-clock time of the reference run (138 s)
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
How can one refute a statement about a double limit ($t\to\infty$, then $\lambda\to0$) of a random
dynamical system without understanding the long-time behaviour of the flow? It suffices to find one
open set of initializations whose trajectories, for every small $\lambda$ and at every time, never
acquire sign weight. This blueprint follows that argument node by node, from the Lean statement of the
problem to the theorem that refutes it. Its reference text is the paper \texttt{paper/o56.pdf}, and
section numbers refer to it.

\paragraph{The claim.} Conjecture~5.6 of the MAIS-A5 research agenda (Lean statement
\texttt{MAIS05.O56}, Definition~\ref{def:O56}) is false. This is Theorem~\ref{thm:main}, the
\textbf{pentagon trap}: for every width $m\ge10$, initialization scale $\tau>0$ and threshold
$\varepsilon\in(0,1)$, there are a nonempty open set of initializations and a number $\lambda_0>0$ such
that, for every weight decay $\lambda<\lambda_0$, training from that set keeps the sign weight below
$\varepsilon$ at all times.

\paragraph{The argument in one line.}
\[
\text{Arb} \;\Longrightarrow\; \texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta
\;\overset{\text{Lean}}{\Longrightarrow}\; \neg\,\texttt{O56}.
\]
The first arrow is the one computation outside Lean, the \textbf{finite certificate}
(Theorem~\ref{thm:SOSCert-holds}). Its conclusion \texttt{SOSCert} (Definition~\ref{def:SOSCert}) is a
Lean \emph{definition}: a finite statement about the $169$ sample matrices $K(2\pi a/13, 2\pi b/13)$ of
an explicitly defined $210\times210$ matrix family \texttt{Kfam}, a factor $Y$ and three real numbers.
Everything from \texttt{SOSCert} to $\neg\texttt{O56}$ is proved in Lean
(Theorem~\ref{thm:not-O56-of-SOSCert}), including the extended pair model and the reduction
$\mathbb T^7\to\mathbb T^2$ (Prop.~R), the exact Fourier structure (Prop.~F$'$) and the sum-of-squares
lemma.

\paragraph{How to read this blueprint.} Every node has one of three statuses, shown as a stripe
and a pill on the chapter pages and as the fill of the node in the dependency graph.
\begin{itemize}
\item \textbf{Proved in Lean}: the statement and its proof are formalized, with no \texttt{sorry}.
\item \textbf{Stated in Lean}: a Lean definition, or a result whose statement is a Lean proposition but
  whose proof is outside Lean. Two results are of the second kind:
  Theorem~\ref{thm:SOSCert-holds} (the certified computation) and Theorem~\ref{thm:main}, which
  combines it with the Lean theorem.
\item \textbf{Not in Lean}: three independent cross-check computations, which the proof does not use.
\end{itemize}
Edges are computed from the Lean code, as the transitive reduction of the declarations' actual
dependencies. The exceptions are the edges of the five nodes that own no Lean declaration (the certified
computation, the main theorem and the three cross-checks), which are listed explicitly in
\texttt{blueprint/gen.py}. Node titles use
the names of the results in the paper. Short labels in parentheses are the names also used in the Lean
docstrings and the certificate scripts: Theorem~T is the capture theorem (Theorem~5.6 of the paper),
Prop.~F and Lemma~K together are Proposition~4.1 (Lemma~K is its part~(d)), Prop.~R is
Proposition~8.1 and Prop.~F$'$ is Proposition~8.3. The paper's appendix on the Lean formalization
(Appendix~C) maps the results to Lean names.

\paragraph{Beyond the refutation.} The last chapter, \emph{Beyond $S_3$}, and a few nodes in earlier
chapters formalize results of the paper that the refutation does not use: the template lemma and two
toy examples, the single-neuron bound, qualitative positivity, the rest of the second variation of
$F_C$, the compact Morse--Bott lemma, the trap-family theorem for every finite group, the local trap at
the base point, and the general-group theory of paper \S9 (single-irrep configurations, the equivalence
of Schur orthogonality with irreducibility of real type, the Hessian spectrum and its $S_3$ instance,
nuclear decompositions, the conditional trap, aliasing, the $\pi/2$ symmetry of the $S_3$ strata, and the
dihedral groups). The template lemma holds for every representation affording the character, through
Weyl's unitary trick. Where a Lean statement carries an explicit hypothesis or differs in form from the
paper, the node says so.

\paragraph{What Lean checks.} Lean checks the theorems \texttt{MAIS05.O56.not\_O56\_of\_SOSCert} and
\texttt{not\_O56At\_of\_SOSCert}. Together they say that, for every factor $Y$ and all reals
$\varepsilon_0,\eta,\delta$, the hypothesis \texttt{SOSCert}\,$Y\,\varepsilon_0\,\eta\,\delta$ implies
$\neg\texttt{O56}$, and also $\neg\texttt{O56At}(m,\tau)$ for every $m\ge10$ and every $\tau$ (for $m<100$
this is immediate from the definition, since $\texttt{O56At}(m,\tau)$ requires $m\ge100$; at those widths the
substantive statement is $\neg\texttt{DetSelectedAt}$, Theorem~\ref{thm:condtrap-S3}). The command
\texttt{\#print axioms} reports only \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound},
and there is no \texttt{sorry}, \texttt{native\_decide} or \texttt{axiom} in \texttt{MAIS05} or
\texttt{MAIS05Research}.

\paragraph{What Arb checks.} Arb checks one computation, in ball arithmetic (Arb via
\texttt{python-flint}). The script that runs it, \texttt{certificates/theorem-U/certify\_lean\_hyp.py},
is \textbf{fail-closed}: it prints \texttt{CERTIFIED} and exits with status $0$ only if all checks pass.
It rebuilds \texttt{Kfam} from the Lean definitions (module
\texttt{leanmodel.py}, which mirrors them literally), reads the factor $Y$ from
\texttt{sos\_factors\_eps0.2305.npz} (exact dyadic rationals), and verifies the three conjuncts of
\texttt{SOSCert}. The result (Theorem~\ref{thm:SOSCert-holds}) is """ + bound(r"\eta", r"\le", "eta") + ", " +
    bound(r"\delta", r"\le", "delta") + " and " + bound(r"m_0=\varepsilon_0-\eta-\delta", r"\ge", "m0") +
    r""" (reference run: """ + cert("time") + r""").
So the \textbf{trust base} outside Lean consists of Arb, \texttt{python-flint}, the script and
\texttt{leanmodel.py}, together with one claim: that \texttt{leanmodel.py} computes the Lean
definitions. That claim is cross-checked against an independent implementation of the paper's
construction (\texttt{extarb.py} and \texttt{ucoeffs.py}). The factor $Y$ was found by an untrusted
semidefinite-programming search. Its origin does not matter: any $Y$ that passes the check is valid,
because the residual is computed against the Lean-defined coefficients; a corrupted $Y$ can make the check fail, never pass falsely. The SHA-256 digest of the data file, which the script prints and records in its run manifest, is
\begin{center}\texttt{5bd39c8b91974614f2611b2a3bb141117ed710c42bd622b33ddc63a340ff0f05}\end{center}

\paragraph{Audits.} The internal audits of 2026-12-06 were run by separate AI agents: a mathematical
referee of the proof, an audit of the Lean statements, an audit of the sum-of-squares certificate
(mathematics and code, including a tamper test), a referee of the general write-up, and an adversarial
audit of \texttt{ExtModel.lean} and \texttt{Certificate.lean}. They found no mathematical error and no
Lean defect. The adversarial audit confirmed that the chain
\texttt{SOSCert} $\to$ \texttt{ExtPos} $\to$ \texttt{S3SOSCN} $\to$ \texttt{S3SOSC} $\to$ $\neg$\texttt{O56}
is machine-checked and that \texttt{SOSCert} is finite and not vacuous. The finite hypothesis itself is
checked by \texttt{certify\_lean\_hyp.py}, which mirrors the Lean definitions
(Theorem~\ref{thm:SOSCert-holds}). A later Lean-fidelity audit (2026-12-07) found that the orbit form of the
hypothesis of the conditional trap cannot hold for $S_3$, so the claim that the hypothesis holds for $S_3$ was
then false. This is fixed: the hypothesis now has the set form (Definition~\ref{def:soschyp}), which Lean
instantiates for $S_3$ from \texttt{SOSCert} (\texttt{soscHyp\_S3\_of\_SOSCert}, Theorem~\ref{thm:condtrap-S3}),
and the orbit form is kept and shown to fail (Proposition~\ref{prop:orbit-fails}). An independent adversarial
audit of the public repository was
carried out with Kimi K3.1 Pro on Open Math OS; its findings, all in documentation and side claims,
have been addressed.
""")

NODES = [
    # ================================================================== overview
    chapter("Overview and trust base", OVERVIEW),

    # ================================================================== problem statement
    chapter("The problem statement",
            r"How can one tell, from the output table alone, which representation a network uses? "
            r"Schur orthogonality answers this: the centred logits correlate with one character "
            r"template per representation, and these correlations are the class weights of the "
            r"conjecture. This chapter gives the Lean statement of Conjecture~5.6, in "
            r"\texttt{MAIS05/Defs.lean} and \texttt{MAIS05/Agenda.lean} (paper \S\S2--3). These "
            r"definitions are the problem, and the refutation does not change them. Each of them is "
            r"stated in Lean. The last four nodes are proved in Lean but not used by the refutation: "
            r"the template lemma that makes class weights computable, the fact that centring the "
            r"logits does not change template correlations, and two toy examples."),
    node("def:logit", "definition", "Quadratic network: parameters and logits",
         L(M, "Param logit"),
         r"For a finite group $G$ and a width $m$, the \textbf{parameter space} "
         r"$\Theta_m=(\mathbb R^G)^{3m}$ is the Euclidean space indexed by a neuron $i$, a slot $u$, $v$ "
         r"or $w$, and a group element $g\in G$. The \textbf{quadratic network} with parameter $\theta$ "
         r"has the logits $f_\theta(a,b)(c)=\sum_i (u_i(a)+v_i(b))^2 w_i(c)$. In words: neuron $i$ reads "
         r"the input $a$ through $u_i$ and the input $b$ through $v_i$, squares the sum, and adds it to "
         r"the score of each candidate answer $c$ with weight $w_i(c)$."),
    node("def:keyset", "definition", "Class weights and key sets",
         L(M, "centeredLogit classWeight keySet RG"),
         r"For a class $T$ of nontrivial irreducible characters, the \textbf{class weight} "
         r"$b_T(\theta)$ is the normalized weight of the centred logits on the isotypic component of "
         r"$T$, and $\mathcal R(G)$ is the set of classes. The \textbf{key set} is "
         r"$K_\varepsilon(\theta)=\{T: b_T(\theta)\ge\varepsilon\}$. In words: the key set records the "
         r"representations that the network uses, in the sense that their weight in the output "
         r"reaches the threshold $\varepsilon$."),
    node("def:law", "definition", "Training selections and the selection law",
         L(M, "TrainingSelection initLaw selectionLaw"),
         r"A \textbf{training selection} is a measurable choice of gradient-flow trajectories of "
         r"$L_\lambda=\mathrm{CE}+\lambda\|\theta\|^2$, one from each initial point; the initial "
         r"point is drawn as $\theta_0\sim N(0,\tau^2 I)$. The \textbf{selection law} $\mu^\lambda_t$ is "
         r"the law of "
         r"$K_\varepsilon(\theta(t))$. In words: draw a Gaussian initialization, train with weight "
         r"decay $\lambda$ up to time $t$, and record the key set; the selection law is the "
         r"distribution of the recorded set."),
    node("def:O56", "definition", "Deterministic selection: Conjecture 5.6 in Lean",
         L(M, "ForAeSmallEps O56At O56"),
         r"The proposition $\texttt{O56At}(m,\tau)$ says that $m\ge100$, that $\tau>0$, that selections "
         r"exist, and that for every family of training selections and for almost every small "
         r"$\varepsilon$, $\lim_{\lambda\to0^+}\liminf_{t\to\infty}\mu^\lambda_t(\{\mathcal R(S_3)\})=1$. "
         r"In words: both classes $\{\mathrm{sgn},\mathrm{std}\}$ are selected with probability "
         r"tending to $1$, first as $t\to\infty$ and then as $\lambda\to0$. The conjecture "
         r"$\texttt{O56}$ asserts $\texttt{O56At}(m,\tau)$ for every $m\ge100$ and every $\tau>0$; this "
         r"is \textbf{deterministic selection} for $S_3$. The audit of the Lean statements found it "
         r"faithful to the agenda's Conjecture~5.6, and if anything weaker; the source is quoted in "
         r"\texttt{MAIS05/Agenda.lean}."),
    node("ex:onecon", "proposition", "A sanity check with one constraint",
         L(O, "onecon_euler onecon_mu onecon_critical onecon_kkt_of_critical "
           "onecon_gammaBar"),
         r"Let $q$ be a single cubic form on a finite-dimensional inner product space. Then "
         r"$\langle\theta,\nabla q(\theta)\rangle=3q(\theta)$; a point $\theta$ with $q(\theta)=1$ "
         r"is a KKT point $2\theta=\mu\nabla q(\theta)$ exactly when it is a critical point of $q$ on "
         r"its sphere, and then $\mu=2\|\theta\|^2/3$; and $\bar\gamma(\varphi)=q(\varphi)$ on the "
         r"unit sphere. In words: with nothing to compete with, maximizing the normalized margin is "
         r"maximizing a cubic form on the sphere. Lean states the example for an abstract cubic form; "
         r"the paper's preliminary remark that the loss is then a function of $q$ alone is not stated.",
         r"Euler's identity for a cubic form, paired with $\theta$."),
    node("lem:templates", "lemma", "Templates",
         L(O, "templates_a templates_b templates_c templates_c_projection exists_conj_unitary "
           "isotypicSubspace_conjBy templates_c_of_rep templates_c_irr"),
         r"Let $\chi$ be a nontrivial irreducible character of $G$ and "
         r"$\psi_\chi(a,b,c)=\chi(abc^{-1})$. (a) $\langle g,\psi_\chi\rangle=0$ for every function "
         r"$g$ on $G^3$ that depends on only two of the three variables. (b) "
         r"$\langle f_\theta,\psi_\chi\rangle=2\sum_i\Lambda_\chi(u_i,v_i,w_i)$. (c) "
         r"$\Lambda_\chi(u,v,w)=\mathrm{tr}(\hat u(\bar\rho)\hat v(\bar\rho)\hat w(\bar\rho)^*)$, so "
         r"$\Lambda_\chi$ depends only on the components of $u,v,w$ in $V_{[\rho]}$. Part (c) is proved "
         r"for every matrix representation affording $\chi$, irreducible or not, made unitary by "
         r"Weyl's unitary trick (\texttt{exists\_conj\_unitary}: it is conjugate to a unitary "
         r"representation with the same character and the same isotypic subspace); the trace formula "
         r"is stated for the unitary conjugate, which is the paper's convention. In "
         r"words: a character template sees only the cross term $2u_i(a)v_i(b)w_i(c)$ of each neuron, "
         r"and of that only the components in the isotypic subspace of $\rho$.",
         r"(a) A sum of a nontrivial irreducible character over the group vanishes. (b) Expand the "
         r"square; the two squared terms depend on two variables only. (c) Average $\rho(g)^*\rho(g)$ "
         r"over the group to get an invariant inner product, and conjugate $\rho$ to a unitary "
         r"representation; then write $\overline{\chi(abc^{-1})}$ as a trace of a product of three "
         r"matrices."),
    node("lem:elem-c", "lemma", "Centring does not change template correlations",
         [O + "elem_c"],
         r"For every nontrivial irreducible character $\chi$ and every activation, "
         r"$\langle\tilde\ell_\theta,\psi_\chi\rangle=\langle f_\theta,\psi_\chi\rangle$ "
         r"(part (c) of the paper's Elementary properties). In words: subtracting the mean over the "
         r"candidate answer does not change the correlation with any nontrivial template.",
         r"The subtracted term depends on $(a,b)$ only; apply Lemma~\ref{lem:templates}(a)."),
    node("lem:elem-b", "lemma", "A positive margin needs nonzero centred logits",
         [O + "centeredLogit_ne_zero_of_gammaBar_pos"],
         r"For a nontrivial finite group, if $\bar\gamma(\theta)>0$ then $\tilde\ell_\theta\ne0$ "
         r"(part (b) of the paper's Elementary properties). In words: a network that classifies the "
         r"whole table has centred logits that are not identically zero.",
         r"If $\tilde\ell_\theta=0$, each $f_\theta(a,b)(\cdot)$ is constant, so every margin is $0$."),
    node("ex:signonly", "proposition", "A sign-only network cannot classify",
         L(O, "thetaSgn signonly_logit signonly_centeredLogit signonly_orthogonal "
              "signonly_classWeight_std signonly_classWeight_sgn signonly_keySet signonly_margin "
              "margin_eq_zero_of_w_sign qmin_nonpos_of_w_sign"),
         r"For $G=S_3$ and the single neuron $u=v=w=\mathrm{sgn}$: $f(a,b)(c)=2\,\mathrm{sgn}\,c+"
         r"2\psi_{\mathrm{sgn}}(a,b,c)$, $b_{\mathrm{std}}=0$, $b_{\mathrm{sgn}}=1/\sqrt2$, the key set "
         r"is $\{\mathrm{sgn}\}$ for every $\varepsilon\in(0,1/\sqrt2]$, and $q_{\min}\le0$. More "
         r"generally, every network whose output functions depend only on the sign has "
         r"$q_{\min}\le0$. In words: the sign character is not faithful, so a network that uses only "
         r"it gives the same score to the correct answer and to a wrong one.",
         r"The correct answer $ab$ and the wrong answer $abg$, with $g$ a $3$-cycle, have the same "
         r"sign, hence the same logit."),

    # ================================================================== margins, capture
    chapter("Margins and uniform capture",
            r"Can a property of a static landscape control a dynamical system, for all small values of "
            r"a parameter at once? For gradient flow with weight decay $\lambda$ the answer is yes, for "
            r"every finite group. The smoothed margin is nondecreasing along rays, and a margin barrier "
            r"traps an open set of initializations uniformly in $\lambda$; this is the capture theorem "
            r"(paper \S5 and its appendix on gradient flows). The last three nodes add an example and "
            r"the failure of deterministic selection for every finite group. Every result in this "
            r"chapter is proved in Lean."),
    node("def:margin", "definition", "Margins, normalized margin, smoothed margin",
         L(O, "margin marginSet qmin gammaBar smoothedLoss smoothedMargin"),
         r"For an input $(a,b)$ and a wrong answer $c\ne ab$, the \textbf{margin} "
         r"$q_{(a,b),c}(\theta)=f_\theta(a,b)(ab)-f_\theta(a,b)(c)$ is the amount by which the correct "
         r"logit beats the logit of $c$. Further, $q_{\min}=\min q$ is the minimum margin, "
         r"$\bar\gamma(\theta)=q_{\min}(\theta)/\|\theta\|^3$ is the \textbf{normalized margin}, and "
         r"$S(\theta)=-\log(e^{\mathcal L(\theta)}-1)/\|\theta\|^3$ is the \textbf{smoothed margin}, "
         r"where $\mathcal L$ is the cross-entropy summed over all inputs. The network classifies the "
         r"whole multiplication table if and only if $q_{\min}>0$."),
    node("lem:L2", "lemma", "Radial monotonicity",
         [O + "radial_mono"],
         r"The smoothed margin is nondecreasing along rays: $r\,\partial_r S\ge0$. In words: scaling a "
         r"parameter up never lowers its smoothed margin, wherever it starts. This is a form of the "
         r"radial inequality of Lyu and Li (2020, Lemmas B.5 and G.2), translated to this setting.",
         r"Expand $e^{\mathcal L}-1$ as a sum, over partial choice functions of wrong answers, of "
         r"products of exponentials of margins. By homogeneity each product $x$ satisfies "
         r"$r\,\partial_rx=3x\log x$, and every product is at most the whole sum; an algebraic "
         r"inequality on this expansion gives the claim."),
    node("def:barrier", "definition", r"Margin barrier $(W_\varepsilon)$",
         [O + "MarginBarrier"],
         r"A \textbf{margin barrier} $(W_\varepsilon)$ for a class $T$ consists of a closed set $N$ of "
         r"parameters, a unit vector $\varphi^*$ such that $N$ contains every unit vector within some "
         r"distance $\delta>0$ of $\varphi^*$, and a value $\gamma_\partial$ with "
         r"$\max(\gamma_\partial,0)<\bar\gamma(\varphi^*)$, such that $\bar\gamma\le\gamma_\partial$ on "
         r"$N\cap\overline{S\setminus N}$ ($S$ the unit sphere) and $b_T<\varepsilon$ at every point of $N$ where "
         r"$\bar\gamma>0$. In words: $N$ is a closed region in which the class $T$ is nearly absent wherever the "
         r"network classifies, and some unit direction inside $N$ has a positive normalized margin strictly "
         r"larger than the margin anywhere on the boundary of $N$ within the sphere."),
    node("def:sgn", "definition", "The sign class",
         L(O, "sgnChar sgnClass sgnClass_mem_RG"),
         r"This node defines the \textbf{sign character} $\mathrm{sgn}$ of $S_3$ and its class "
         r"$\{\mathrm{sgn}\}$, and shows that the class belongs to $\mathcal R(S_3)$. It is the class "
         r"that the pentagon trap keeps out of the key set."),
    node("thm:T", "theorem", "Capture (Theorem T)",
         L(O, "capture capture_selection"),
         r"Assume $(W_\varepsilon)$. Then there are a nonempty open set $U$ and a number "
         r"$\lambda_0>0$ such that, for every $\lambda\in(0,\lambda_0)$, every training trajectory from "
         r"$U$ has $T\notin K_\varepsilon(\theta(t))$ for all $t\ge0$. In words: a margin barrier "
         r"contains a trap, and the trap does not depend on the weight decay. No convergence of the "
         r"flow is needed.",
         r"The plan has two phases. In phase 1, while the norm grows, the smoothed margin $S$ does not "
         r"decrease (Lemma~\ref{lem:L2}). In phase 2, once the norm stops growing, a sublevel set of "
         r"$L_\lambda$ itself is a barrier (\texttt{phase2\_real}). A connectedness argument keeps the "
         r"direction in $N$."),
    node("cor:barrier", "corollary", "Selection-law bound",
         L(O, "selectionLaw_le_of_barrier not_tendsto_liminf_of_barrier not_O56At_of_barrier"),
         r"Suppose that $(W_\varepsilon)$ holds for a class $T\in\mathcal R(S_3)$ for all small "
         r"$\varepsilon$. Then $\texttt{O56At}(m,\tau)$ fails for every $\tau$. The fixed-$\varepsilon$ "
         r"form also holds: a barrier at a single threshold $\varepsilon$ keeps the probability that "
         r"every class is selected below a constant less than $1$, for all $t\ge0$ and all small "
         r"$\lambda$, so the double limit of $\texttt{O56At}$ is not $1$ at that $\varepsilon$.",
         r"The Gaussian initial law gives positive mass to the open set $U$, so "
         r"$\mu^\lambda_t(\{\mathcal R\})\le 1-N_\tau(U)<1$."),
    node("ex:singlemargin", "proposition", "Equality for a single margin",
         L(O, "singleMarginLoss singleMarginZeta singleMarginS singleMarginZeta_eq singleMarginS_smul "
              "singleMargin_radial_eq radial_mono_alg_singleton_eq margin_isCubicHomogeneous"),
         r"For a hypothetical loss $\log(1+e^{-q})$ with a single cubic-homogeneous margin $q$, "
         r"$Z=e^{\mathcal L}-1=e^{-q}$, the smoothed margin $S(r\varphi)=q(\varphi)$ is constant in $r$, "
         r"and the inequality of Lemma~\ref{lem:L2} is an equality. In words: radial monotonicity is "
         r"sharp; with one margin there is nothing for the expansion of $Z$ to gain.",
         r"There is a single product $x_J$ in the expansion of $Z$, and $x_J=Z$."),
    node("def:det", "definition", "Deterministic selection for a general group",
         [O + "DetSelectedAt"],
         r"For a finite group $G$, a width $m$ and a scale $\tau$, $\mathcal R(G)$ is "
         r"\textbf{selected deterministically} at $(m,\tau)$ if, for every family of training "
         r"selections, there is $\varepsilon_0\in(0,1]$ such that for almost every "
         r"$\varepsilon\in(0,\varepsilon_0)$, "
         r"$\lim_{\lambda\to0^+}\liminf_{t\to\infty}\mu^\lambda_t(\{\mathcal R(G)\})=1$. In words: "
         r"the predicate of Conjecture~5.6, for any group in place of $S_3$; for $S_3$ it is the last "
         r"conjunct of $\texttt{O56At}$ (Definition~\ref{def:O56})."),
    node("cor:law-general", "corollary", "Selection-law bound: deterministic selection fails, any group",
         L(O, "detSelectedAt_of_O56At not_detSelectedAt_of_barrier"),
         r"Let $G$ be a nontrivial finite group and $T\in\mathcal R(G)$. If $(W_\varepsilon)$ holds "
         r"for $T$ at width $m$ for every $\varepsilon\in(0,\varepsilon_1)$, then $\mathcal R(G)$ is "
         r"not selected deterministically at $(m,\tau)$, for every $\tau\ne0$. Also, "
         r"$\texttt{O56At}(m,\tau)$ implies deterministic selection of $\mathcal R(S_3)$ at "
         r"$(m,\tau)$. In words: the last clause of the paper's selection-law bound, for every group.",
         r"Choose one selection for each $\lambda>0$ (they exist); the barriers make the double limit "
         r"fail for every $\varepsilon$ in $(0,\varepsilon_1)$, a set of positive measure."),

    # ================================================================== abstract layer
    chapter("Second-order theory and trap families",
            r"Where do margin barriers come from? From a strict local maximum of the normalized margin "
            r"modulo a compact set, and such a maximum comes from a compact family of KKT points that "
            r"satisfies a second-order condition. Padding then gives a barrier at every larger width. "
            r"Nothing here is specific to $S_3$ (paper \S\S6--7), and every result in this chapter is "
            r"proved in Lean. The nodes after the trap-family theorem are not used by the refutation: "
            r"the single-neuron bound, qualitative positivity, the rest of the second variation of "
            r"$F_C$, the compact Morse--Bott lemma in an extrinsic form, and the trap-family theorem for "
            r"every finite group, in a set form without a global parametrization."),
    node("lem:finsler", "lemma", "Uniform Finsler lemma",
         [O + "finsler_uniform"],
         r"Let $Q_G\ge0$, and let $Q_H>0$ wherever $Q_G=0$ on the unit sphere, with both continuous "
         r"over a compact parameter space. Then $Q_H+cQ_G\ge a>0$ on the unit sphere, for one $c\ge0$ "
         r"and one $a>0$. In words: if a quadratic form is positive wherever a nonnegative one "
         r"vanishes, then adding a large enough multiple of the second makes the first uniformly "
         r"positive, with one multiple for the whole compact family.",
         r"The open sets where $Q_H+kQ_G>0$, for $k=0,1,2,\ldots$, increase and cover the compact set "
         r"of parameters and unit vectors, so one of them covers it; take $c=k$ and the minimum of "
         r"$Q_H+kQ_G$ there."),
    node("lem:var", "lemma", "Variance penalty",
         [O + "variance_penalty_bound"],
         r"If $m\le q_k\le m+C$ and $\bar q$ is the $\mu$-weighted mean, then "
         r"$(\sum\mu)\,m\le\sum\mu q-\frac1C\sum\mu(q-\bar q)^2$. In words: if numbers lie in a window "
         r"of width $C$ above $m$, their weighted sum minus $1/C$ times their weighted variance is "
         r"still at least the total weight times $m$.",
         r"Termwise $(q-m)^2\le C(q-m)$, and the weighted variance is at most the weighted second "
         r"moment about $m$."),
    node("def:smm", "definition", "Strict local maximum modulo a compact set",
         [O + "StrictMaxModulo"],
         r"The normalized margin has a \textbf{strict local maximum modulo} a set $M$, with value "
         r"$\gamma_s$, if $M$ is compact and nonempty and lies in the unit sphere, "
         r"$\bar\gamma\equiv\gamma_s>0$ on $M$, and, for some open $V\supseteq M$, $\bar\gamma<\gamma_s$ "
         r"at every point of $V$ on the unit sphere outside $M$. In words: the normalized margin is "
         r"constant and positive on the compact set $M$, and strictly smaller at every nearby direction off $M$."),
    node("thm:smm-barrier", "theorem", "Barrier from a strict local maximum",
         L(O, "marginBarrier_of_strictMaxModulo not_O56At_of_StrictMaxModulo"),
         r"Suppose $M$ satisfies Definition~\ref{def:smm} with $b_T<\varepsilon$ and nonzero centred "
         r"logits on $M$. Then $(W_\varepsilon)$ holds. If moreover $b_{\mathrm{sgn}}\equiv0$ on $M$, "
         r"then $\texttt{O56At}(m,\tau)$ fails. In words: a strict local maximum modulo a set on which "
         r"the class is nearly absent yields a barrier, and if the sign class is absent altogether, "
         r"the conjecture fails at that width.",
         r"Take a closed tube of radius $\delta$ around $M$. Its relative boundary is compact and "
         r"disjoint from $M$, so $\bar\gamma$ attains a maximum on it that is less than $\gamma_s$."),
    node("def:expansion", "definition", "Linear and quadratic parts of the margins",
         L(O, "logitD1 logitD2 marginD1 marginD2"),
         r"For a parameter $\theta$ and a displacement $h$, the \textbf{linear part} $D_1(\theta,h)$ "
         r"and the \textbf{quadratic part} $D_2(\theta,h)$ are the parts of $q(\theta+h)$ that are "
         r"linear and quadratic in $h$ (defined for the logits and for the margins)."),
    node("lem:expansion", "lemma", "Exact cubic expansion of the margins",
         L(O, "logit_add margin_add abs_marginD1_le abs_marginD2_le abs_margin_le"),
         r"Every margin satisfies $q(\theta+h)=q(\theta)+D_1+D_2+q(h)$, with no remainder. Moreover "
         r"$|D_1|\le24m\|\theta\|^2\|h\|$, $|D_2|\le24m\|\theta\|\|h\|^2$ and $|q(h)|\le8m\|h\|^3$. In "
         r"words: margins are cubic polynomials, so their Taylor expansion stops at the cubic term, "
         r"which is the margin of $h$ itself.",
         r"The identity is \texttt{ring} for each neuron, and the bounds hold because coordinates are "
         r"bounded by the norm."),
    node("def:FC", "definition", "Penalized Lagrangian and second variation",
         L(O, "FC Qform"),
         r"The \textbf{penalized Lagrangian} is "
         r"$F_C=\mu_0\sum_Aq-\frac{\mu_0}{C}\sum_A(q-\bar q)^2$, the sum of the active margins minus a "
         r"penalty for their spread. Its \textbf{second variation} is the quadratic form "
         r"$Q(h)=h^\top K_Ch=2\|h\|^2-2\mu_0\sum_AD_2+\frac{2\mu_0}{C}\sum_A(D_1-\bar D_1)^2$."),
    node("lem:FCexp", "lemma", r"Second variation of $F_C$",
         [O + "FC_expansion"],
         r"Let $\theta$ be a KKT point whose active margins equal $1$. Then "
         r"$F_C(\theta+h)\le\mu_0|A|+2\langle\theta,h\rangle+\|h\|^2-Q(h)/2+C_r\|h\|^3$ for "
         r"$\|h\|\le1$, with an explicit constant $C_r$. In words: near the KKT point, $F_C$ lies below "
         r"its second-order expansion, whose quadratic part is governed by $-Q/2$, up to a uniform "
         r"cubic remainder.",
         r"Combine the exact cubic expansion of the margins with its explicit bounds."),
    node("lem:qminFC", "lemma", "Variance penalty for margins",
         [O + "qmin_le_FC"],
         r"Let $V_C$ be the set where the active margins are within $C/2$ of $1$ and the inactive "
         r"margins are above $1+C/2$. On $V_C$, $\mu_0|A|\,q_{\min}\le F_C$. In words: near a KKT "
         r"point, the nonsmooth minimum margin is dominated by the smooth function $F_C/(\mu_0|A|)$.",
         r"On $V_C$ the minimum margin is attained on $A$; apply Lemma~\ref{lem:var}."),
    node("lem:MB", "lemma", "Nearest-point Morse--Bott lemma",
         [O + "morseBott_sphere"],
         r"Let a compact differentiable family lie on a sphere. Suppose "
         r"$F(\Phi_p+h)\le F_0+2\langle\Phi_p,h\rangle+\|h\|^2-Q_p(h)/2+C_r\|h\|^3$ and "
         r"$Q_p(h)\ge m_0\|h\|^2-B\langle\Phi_p,h\rangle^2$ for "
         r"$h\perp\mathrm{range}\,D\Phi_p$. Then $F<F_0$ at points of the sphere near the family but "
         r"off it. In words: a cubic upper expansion whose second-order term is negative across the "
         r"family makes the family a strict local maximum of $F$ on the sphere, modulo itself.",
         r"Compare a point with its nearest point $\Phi_p$ on the family. The first-order condition for "
         r"the nearest point gives $h\perp\mathrm{range}\,D\Phi_p$, and the sphere identity "
         r"$2\langle\Phi_p,h\rangle=-\|h\|^2$ cancels the first-order terms."),
    node("thm:SO", "theorem", r"Strict maximum from the second-order condition",
         [O + "strictMaxModulo_of_secondOrder"],
         r"Take a compact family of KKT points on the sphere of radius $R$, with active margins $1$, "
         r"inactive margins $\ge1+C$ and the second-order condition. Normalized to the unit sphere, "
         r"the family satisfies Definition~\ref{def:smm}. In words: such a family is a strict local "
         r"maximum of the normalized margin modulo itself.",
         r"Combine Lemmas~\ref{lem:MB}, \ref{lem:FCexp} and~\ref{lem:qminFC}: the Morse--Bott lemma "
         r"makes $F_C$ strictly smaller off the family, and the variance penalty passes this on to "
         r"$q_{\min}$."),
    node("def:pad", "definition", "Padding map",
         [O + "padParam"],
         r"The \textbf{padding map} extends a parameter of width $n$ to width $m\ge n$ by adding zero "
         r"neurons. It is a linear isometry that preserves logits."),
    node("thm:pad", "theorem", "Padding",
         L(O, "StrictMaxModulo.pad classWeight_padParam"),
         r"A strict maximum modulo $M$ at width $n$ gives a strict maximum modulo $\mathrm{pad}(M)$ at "
         r"every width $m\ge n$. In words: adding zero neurons preserves a strict local maximum modulo "
         r"a set.",
         r"Split a parameter into its core and the rest. The margins split accordingly, and "
         r"$|q(\text{rest})|\le8mR^3$ where $R$ is the norm of the rest. Hence "
         r"$\bar\gamma\le\gamma_s(1-R^2)+8mR^3<\gamma_s$: the added neurons gain margin cubically but "
         r"cost norm quadratically."),
    node("def:trapfam", "definition", "Trap family",
         [O + "TrapFamily"],
         r"A \textbf{trap family} is a bundle of data: a family $\Phi:\mathbb R^k\to\Theta_n$ with "
         r"derivative, compact range and constant norm; an active set $A$; numbers $\mu_0$ and $C$; "
         r"active margins $1$ and slack $1+C$; the KKT identity; $b_T\equiv0$; nonzero centred logits; "
         r"and the second-order condition. In words: a compact family of networks of fixed norm in "
         r"which the active margins are tied at $1$ and the others have slack, every member is a KKT "
         r"point with one common multiplier, the class $T$ is absent, and the second-order form is "
         r"uniformly positive across the family, up to a radial correction."),
    node("thm:trapfam", "theorem", "Trap-family theorem",
         L(O, "TrapFamily.strictMaxModulo not_O56At_of_trapFamily not_O56_of_trapFamily"),
         r"A trap family at width $n$ (for $S_3$ and the sign class) refutes $\texttt{O56At}(m,\tau)$ "
         r"for every $m\ge n$ and every $\tau$. In words: one trap family at a small width rules out "
         r"deterministic selection at every larger width.",
         r"The plan has three steps: Theorem~\ref{thm:SO} makes the family a strict maximum modulo "
         r"itself, padding carries this to width $m$, and Theorem~\ref{thm:smm-barrier} turns it into a "
         r"barrier that refutes $\texttt{O56At}$."),
    node("lem:single", "lemma", "Single-neuron bound",
         L(O, "singleNeuronConst abs_logit_single_le abs_margin_single_le"),
         r"For a single neuron $\omega=(u,v,w)$ and every margin index $k$, "
         r"$|q_k(\omega)|\le C_s\|\omega\|^3$ with $C_s=8/(3\sqrt3)$, for every finite group. In "
         r"words: a small neuron gains margin only cubically in its norm. (Padding, "
         r"Theorem~\ref{thm:pad}, uses the cruder bound $8m\|\omega\|^3$ instead.)",
         r"For a unit neuron each logit is at most $2X\sqrt{1-X}\le4/(3\sqrt3)$, with "
         r"$X=u(a)^2+v(b)^2$; a margin is a difference of two logits."),
    node("def:HJG", "definition", r"The forms $H$, $J$ and $\Gamma$",
         L(O, "Hform Jrow Gform"),
         r"At a parameter $\theta$, with active set $A$ and multiplier $\mu_0$: \texttt{Hform} is the "
         r"quadratic form of the Hessian of the Lagrangian, "
         r"$H(\theta)[x,x]=2\|x\|^2-2\mu_0\sum_AD_2(\theta,x)$; \texttt{Jrow} gives the rows "
         r"$D_1q_k(\theta,x)-\overline{D_1q}(\theta,x)$ of the centred active Jacobian; and "
         r"\texttt{Gform} is $\Gamma(\theta)[x,x]=\mu_0\sum_A\texttt{Jrow}^2$. In words: the two "
         r"halves of the second-order operator $K_C=H+\frac2C\Gamma$."),
    node("cor:qual", "corollary", "Qualitative positivity suffices",
         L(O, "Qform_eq_Hform_add tangentCurve_of_hasFDerivAt qualitative_positivity"),
         r"Let $P$ be compact, $p\mapsto\theta_p$ continuous, and $p\mapsto\Pi_p$, the orthogonal "
         r"projection onto $\mathrm{span}(\theta_p,T_p)$, continuous, for a family of KKT points with "
         r"uniform multiplier on $A$ and active margins $1$. Here $T_p$ is any set of velocities of "
         r"curves of such points (this covers $\mathrm{range}\,D\Phi(p)$). If $H(\theta_p)[x,x]>0$ for "
         r"every nonzero $x\perp\theta_p,T_p$ with $J(\theta_p)x=0$, then there are $c_0,a>0$ such that "
         r"for every $C\in(0,2/c_0]$, $Q_p(h)\ge a\|h\|^2-(c_0/R^2)\langle\theta_p,h\rangle^2$ for all "
         r"$p$ and all $h\perp T_p$. In words: the qualitative pointwise second-order condition "
         r"already gives the uniform quadratic bound of a trap family.",
         r"Apply Lemma~\ref{lem:finsler} with $Q_\Gamma=\Gamma+\|\Pi_p\cdot\|^2$; all $\theta_p$ have "
         r"the same norm, so $\theta_p\perp T_p$."),
    node("def:sphereHess", "definition", "Riemannian Hessian on a sphere",
         L(O, "greatCircle sphereHess"),
         r"For $\theta\ne0$ and $v\perp\theta$, $\texttt{sphereHess}\,F\,\theta\,v$ is the second "
         r"derivative at $0$ of $F$ along the great circle through $\theta$ with velocity $v$ on the "
         r"sphere of radius $\|\theta\|$. In words: the Riemannian Hessian of $F$ on the sphere, "
         r"defined through geodesics."),
    node("lem:secondvar", "lemma", r"Second variation of $F_C$: value, gradient and Hessian",
         L(O, "sphereHess_eq FC_eq_of_active hasGradientAt_FC sphereHess_FC KCbil KCbil_self_right "
              "KCbil_fderiv_eq_zero secondVariation_FC"),
         r"Let $\theta$ be a KKT point with uniform multiplier $\mu_0$ on $A$ and active margins $1$. "
         r"Then $F_C(\theta)=\mu_0|A|$, $\nabla F_C(\theta)=2\theta$, the Riemannian Hessian of "
         r"$F_C$ on the sphere through $\theta$ is $-K_C$ on $\theta^\perp$, and "
         r"$K_C\theta=-2\theta$. If $\theta=\Phi(p)$ for a differentiable $\Phi$ whose values near $p$ "
         r"are KKT points of the same kind, then $K_C(p)D\Phi(p)=0$. In words: the remaining "
         r"statements of the paper's lemma on the second variation, beyond the expansion of "
         r"Lemma~\ref{lem:FCexp}.",
         r"The linear part $D_1$ is the derivative of each margin; the penalty and its gradient vanish "
         r"where the active margins are equal; differentiate along great circles."),
    node("lem:4U", "lemma", "Compact Morse--Bott lemma (extrinsic form)",
         L(O, "compact_morseBott compact_morseBott_range"),
         r"Let $M$ be a compact subset of a sphere $S$ of radius $R>0$ in a finite-dimensional inner "
         r"product space, with sets $T_x$ ($x\in M$) of velocities $c'(0)$ of curves $c$ in $M$ with "
         r"$c(0)=x$. Let $F$ be $C^2$ on an open set containing $S$, with $F\equiv F_0$ on $M$, "
         r"vanishing derivative along $x^\perp$ at every $x\in M$, and Riemannian Hessian at most "
         r"$-m_0\|\nu\|^2<0$ for $\nu\perp x$, $\nu\perp T_x$. Then $F<F_0$ at every point of $S$ "
         r"at chordal distance in $(0,\delta)$ from $M$, for some $\delta>0$. In words: the paper's "
         r"compact Morse--Bott lemma, with an embedded submanifold replaced by any compact set with "
         r"velocity tangent sets, and $C^3$ weakened to $C^2$.",
         r"Compare a point with its nearest point $x$ in $M$; the great circle from $x$ starts in a "
         r"normal direction, and a uniform second-order bound along great circles follows from "
         r"compactness."),
    node("def:trapset", "definition", "Trap set (set form of a trap family)",
         L(O, "TrapSet TrapFamily.toTrapSet"),
         r"A \textbf{trap set} at width $n$ for a class $T$ is a compact nonempty set $M$ of parameters "
         r"of norm $R>0$, with tangent directions $\texttt{Tan}\,x$ that are velocities of curves in "
         r"$M$, a nonempty active set $A$ and numbers $\mu_0,C>0$, such that (T1)--(T5) of "
         r"Definition~\ref{def:trapfam} hold at every $x\in M$, with $h\perp\texttt{Tan}\,x$ in (T5). "
         r"Every trap family is a trap set, with $M=\mathrm{range}\,\Phi$. In words: a trap family "
         r"without a global parametrization."),
    node("lem:MBset", "lemma", "Nearest-point lemma for compact sets",
         L(O, "morseBott_set strictMaxModulo_of_secondOrder_set"),
         r"If $F$ has the cubic upper expansion (E) at every point of a compact set $M$ on a sphere, and "
         r"the quadratic forms satisfy (S) on $\{h:h\perp\texttt{Tan}\,x\}$ with velocity tangent sets, "
         r"then $F<F_0$ on the sphere near, but off, $M$; for a trap set, $\bar\gamma$ has a strict "
         r"local maximum modulo $R^{-1}M$ with value $R^{-3}$. In words: "
         r"Lemma~\ref{lem:MB} and Theorem~\ref{thm:SO} without a parametrization.",
         r"As for Lemma~\ref{lem:MB}: the displacement to a nearest point of $M$ is orthogonal to every "
         r"velocity of a curve in $M$."),
    node("thm:trapset", "theorem", "Trap-family theorem for every finite group",
         L(O, "TrapSet.strictMaxModulo TrapSet.marginBarrier TrapSet.selectionLaw_le "
              "TrapSet.not_detSelectedAt"),
         r"Let $G$ be a nontrivial finite group, $T\in\mathcal R(G)$, and $M$ a trap set at width $n$. "
         r"Then (a) $\bar\gamma$ has a strict local maximum modulo $R^{-1}M$; (b) for every $m\ge n$ and "
         r"$\varepsilon>0$ there is a margin barrier for $T$; (c) for every $m\ge n$, $\tau\ne0$ and "
         r"$\varepsilon>0$ there are a nonempty open $U$ with $N_\tau(U)>0$ and $\lambda_0>0$ with "
         r"$\mu^\lambda_t(\{S\})\le1-N_\tau(U)$ for all $S\ni T$, $\lambda<\lambda_0$, $t\ge0$; and "
         r"(d) $\mathcal R(G)$ is not selected deterministically at any $(m,\tau)$ with $m\ge n$, "
         r"$\tau\ne0$. In words: the paper's trap-family theorem, all four parts, for every group.",
         r"Lemma~\ref{lem:MBset}, padding, Theorem~\ref{thm:smm-barrier}, the capture theorem and "
         r"Corollary~\ref{cor:law-general}."),

    # ================================================================== S3 family
    chapter("The pentagon network",
            r"Can a network classify the whole multiplication table of $S_3$ while ignoring the sign "
            r"character completely? It can. This chapter defines the \textbf{pentagon network}, a "
            r"seven-parameter family $\Phi:\mathbb R^7\to\Theta_{10}$ of networks for $S_3$, and proves "
            r"its exact logits and margins and the KKT identity (paper \S4). Every result in this "
            r"chapter is proved in Lean. The second-order condition is not proved here: it is a "
            r"hypothesis of the last two nodes."),
    node("def:fam", "definition", r"The pentagon network: the family $\Phi$",
         L(O, "rho κ fam Afam famD"),
         r"Let $\rho$ be the standard representation of $S_3$ in the orthonormal basis "
         r"$e_1=(1,-1,0)/\sqrt2$, $e_2=(1,1,-2)/\sqrt6$, and let $\kappa=5^{-1/3}$. The family "
         r"$\Phi:\mathbb R^7\to\Theta_{10}$, with $p=(\alpha,\beta,t_0,\ldots,t_4)$, has ten neurons "
         r"$(j,s)$, for $j=0,\ldots,4$ and $s=0,1$. Neuron $(j,s)$ "
         r"has $u=\kappa\,p_j^\top\rho(\cdot)q$, $v=\kappa\,q^\top\rho(\cdot)r_j$ and "
         r"$w=\kappa\,p_j^\top\rho(\cdot)r_j$, with $p_j=e(\alpha+j\pi/5)$, $r_j=e(\beta+3j\pi/5)$ and "
         r"$q=e(t_j+s\pi/2)$, where $e(x)=(\cos x,\sin x)$. This node also defines the active set $A$ "
         r"of the 108 margins with $abc^{-1}$ a transposition, and the derivative $D\Phi$. In words: "
         r"pair $j$ reads its inputs along the lines $p_j$ and $r_j$ and writes along the rank-one "
         r"matrix $p_jr_j^\top$, and the two neurons of a pair differ only in a hidden orthonormal "
         r"basis, rotated by $t_j$."),
    node("prop:F", "proposition", "Pentagon family: exact logits and margins (Prop. F)",
         L(O, "κ_cube logit_fam margin_fam' Afam_card norm_fam_eq"),
         r"For every $p$, $f_{\Phi(p)}=\frac52\kappa^3\chi_{\mathrm{std}}(abc^{-1})$, where "
         r"$\kappa^3=1/5$. The margins are $1$ on $A$ ($|A|=108$) and $3/2$ on the remaining $72$, and "
         r"$\|\Phi(p)\|=\sqrt{90}\,\kappa$. In words: every network of the family outputs half the "
         r"standard character, classifies the whole table with margin $1$ or $3/2$, and has the same "
         r"norm.",
         r"The matrices $M_j=p_jr_j^\top$ form a regular simplex: the sums over fifth roots of unity "
         r"vanish. The pair identity, Schur orthogonality over $S_3$, and counting by \texttt{decide} "
         r"finish the proof."),
    node("lem:K", "lemma", "Pentagon family: KKT with one multiplier (Lemma K)",
         [O + "kkt_fam"],
         r"For all $p$ and $h$, $\frac1{9\kappa}\sum_{x\in A}D_1(\Phi(p),h)_x=2\langle\Phi(p),h\rangle$. "
         r"In words: every point of the family is a KKT point of the margin problem, with the same "
         r"multiplier $1/(9\kappa)$ on every active margin.",
         r"The gradient identity is proved block by block, for the $u$, $v$ and $w$ slots, by writing "
         r"the sum over $A$ through a character template."),
    node("prop:sgn", "proposition", r"Pentagon family: no sign content",
         L(O, "classWeight_fam_sgn centeredLogit_fam_ne"),
         r"For every $p$, the sign weight $b_{\mathrm{sgn}}(\Phi(p))$ is $0$, and the centred logits are "
         r"nonzero. In words: the family ignores the sign character completely, while its output is "
         r"not constant.",
         r"This follows from character orthogonality."),
    node("lem:famreg", "lemma", "Pentagon family: smoothness and compactness",
         L(O, "contDiff_fam hasFDerivAt_famD isCompact_range_fam"),
         r"The map $\Phi$ is $C^\infty$, and its range is compact because $\Phi$ is $2\pi$-periodic.",
         r"The map is a composition of smooth maps, and its range is the image of the compact cube "
         r"$[0,2\pi]^7$."),
    node("lem:fam-fibres", "lemma", r"The family is two-to-one on $\mathbb T^7$",
         L(O, "fam_eq_iff fam_injOn_ball"),
         r"$\Phi(p')=\Phi(p)$ if and only if there is one sign $\sigma=\pm1$ with "
         r"$(\cos p'_k,\sin p'_k)=\sigma(\cos p_k,\sin p_k)$ for all seven coordinates, that is, "
         r"$p'-p\in2\pi\mathbb Z^7\cup(\pi(1,\ldots,1)+2\pi\mathbb Z^7)$. Moreover $\Phi$ is injective on "
         r"the ball of radius $\pi/2$. In words: $\Phi$ is two-to-one on the torus "
         r"$\mathbb R^7/2\pi\mathbb Z^7$; the shift by $\pi(1,\ldots,1)$ reverses the signs of $p_j$, $r_j$ "
         r"and $q$ together and changes no neuron, and there are no other coincidences.",
         r"The outer products $p_jq^\top$ and $p_jr_j^\top$ of unit vectors determine their factors up "
         r"to one common sign."),
    node("def:s3trap", "definition", "The pentagon trap family, given the second-order condition",
         L(O, "S3SOSCBound S3SOSC s3TrapFamily"),
         r"The proposition $\texttt{S3SOSC}\,C$ is the second-order condition in the "
         r"\texttt{TrapFamily} form, for the pentagon family with multiplier $1/(9\kappa)$ and penalty "
         r"$C$. Given it with $0<C\le1/2$, the data above form a \texttt{TrapFamily S3 10 7 sgnClass}: "
         r"a trap family at width $10$, with seven parameters, for the sign class."),
    node("thm:S3SOSC", "theorem", r"The second-order condition refutes O56",
         L(O, "not_O56At_of_S3SOSC not_O56_of_S3SOSC"),
         r"Suppose $0<C\le1/2$ and $\texttt{S3SOSC}\,C$ holds. Then $\texttt{O56}$ is false, and "
         r"$\texttt{O56At}(m,\tau)$ fails for every $m\ge10$ and every $\tau$. In words: for the "
         r"pentagon family, the second-order condition is all that remains to be proved.",
         r"Apply Theorem~\ref{thm:trapfam} to \texttt{s3TrapFamily}."),

    # ================================================================== bridge
    chapter("The bridge to normal-space positivity",
            r"Does the second-order condition hold at every point of the seven-dimensional pentagon "
            r"family? A first step makes the question smaller. The condition only needs positivity of "
            r"$K_C(p)$ on the normal spaces $N_p=\mathrm{span}(\Phi_p,D\Phi_p)^\perp$, because "
            r"$K_C\Phi=-2\Phi$ in the radial direction (paper \S\S8.8--8.9). Every result in this "
            r"chapter is proved in Lean."),
    node("lem:radial", "lemma", r"The radial direction: $K_C\Phi=-2\Phi$",
         L(O, "marginD2_add_smul_self Qform_add_smul_self"),
         r"For every $t$, $D_2(\theta,h+t\theta)=D_2+2tD_1+3t^2q$. At a KKT point with active margins "
         r"$1$, the second variation satisfies "
         r"$Q(n+t\theta)=Q(n)-4t\langle\theta,n\rangle-2t^2\|\theta\|^2$. In words: in the radial "
         r"direction the second variation is $-2$ times the squared norm, so that direction must be "
         r"treated separately.",
         r"Use the Euler identities for cubic forms, and the relation $3\mu_0|A|=2\|\theta\|^2$, which "
         r"follows from the KKT identity."),
    node("lem:tangent", "lemma", "A constant-norm family is tangent to its sphere",
         [O + "inner_fderiv_eq_zero_of_norm_const"],
         r"If $\|\Phi\|$ is constant, then $\langle\Phi(p),D\Phi(p)v\rangle=0$ for every $p$ and $v$. "
         r"In words: the tangent directions of the family are orthogonal to the radial direction.",
         r"The function $\|\Phi\|^2$ is constant, so its derivative vanishes; by uniqueness of the "
         r"derivative, that derivative is $2\langle\Phi(p),D\Phi(p)v\rangle$."),
    node("def:SOSCN", "definition", r"Normal-space positivity \texttt{S3SOSCN}",
         L(O, "S3SOSCNBound S3SOSCN"),
         r"The proposition $\texttt{S3SOSCN}\,C$ says that there is $m_0>0$ such that "
         r"$m_0\|n\|^2\le n^\top K_C(p)\,n$ for all $p\in\mathbb R^7$ and all $n\perp\Phi(p)$ with "
         r"$n\perp\mathrm{range}\,D\Phi(p)$, with $\mu_0=1/(9\kappa)=5^{1/3}/9$. Equivalently, "
         r"$\lambda_{\min}(K_C(p)|_{N_p})\ge m_0$ for every $p$. In words: the second-order form is "
         r"uniformly positive on the normal spaces of the family."),
    node("lem:bridge", "lemma", "Bridge: from the normal space to the trap-family condition",
         L(O, "S3SOSCNBound_mono S3SOSCBound_of_S3SOSCNBound S3SOSCBound_of_S3SOSCNBound' "
               "sosc_of_normal S3SOSC_of_S3SOSCN"),
         r"If $Q\ge m_0\|n\|^2$ on $N_p$, then "
         r"$Q(h)\ge m_0\|h\|^2-\frac{m_0+2}{R^2}\langle\Phi_p,h\rangle^2$ for all "
         r"$h\perp\mathrm{range}\,D\Phi_p$, with $R=\|\Phi_p\|=\sqrt{90}\,\kappa$; in Lean this keeps the "
         r"constants explicit ($\texttt{S3SOSCNBound}\,C\,m_0$ gives $\texttt{S3SOSCBound}\,C\,m_0\,B$ with "
         r"$B=(m_0+2)/R^2$). Hence $\texttt{S3SOSCN}\,C$ implies $\texttt{S3SOSC}\,C$. "
         r"In words: positivity on the normal spaces gives the trap-family condition, which also "
         r"allows the radial direction, at the price of a radial correction term.",
         r"Write $h=n+t\Phi_p$ with $n\in N_p$, and use Lemma~\ref{lem:radial}."),
    node("thm:final-SOSCN", "theorem", r"Normal-space positivity refutes O56",
         L(O, "not_O56_of_S3SOSCN not_O56At_of_S3SOSCN not_tendsto_liminf_of_S3SOSCN"),
         r"Let $0<C\le1/2$ and assume $\texttt{S3SOSCN}\,C$. Then $\texttt{O56}$ is false, and "
         r"$\texttt{O56At}(m,\tau)$ fails for every $m\ge10$ and every $\tau$. Moreover, for every "
         r"$\varepsilon>0$, $\tau\ne0$, $m\ge10$ and every family of selections, the equality "
         r"$\lim_{\lambda\to0^+}\liminf_t\mu_t^\lambda(\{\mathcal R(S_3)\})=1$ fails. In words: "
         r"positivity on the normal spaces refutes the conjecture both for almost every threshold and "
         r"at each fixed threshold.",
         r"Lemma~\ref{lem:bridge} gives \texttt{S3SOSC}, hence a \texttt{TrapFamily}; then apply "
         r"Theorem~\ref{thm:trapfam}."),

    # ================================================================== extended model
    chapter("The extended pair model and the two-angle reduction",
            r"The five angles $t_j$ rotate the hidden basis of pair $j$. For the true network this "
            r"rotation is an exact symmetry only where the two neurons of a pair have equal outputs; "
            r"the \textbf{extended pair model} enlarges the model so that it becomes an exact symmetry "
            r"everywhere. This chapter (\texttt{ExtModel.lean}; paper \S\S8.4--8.5) uses it to reduce "
            r"\texttt{S3SOSCN}, a statement about all $p\in\mathbb T^7$, to a statement about a fixed "
            r"extended model that depends only on the two frame angles $(\alpha,\beta)$. In Lean the "
            r"reduction is an exact transport rather than the compression argument of the paper. Every "
            r"result in this chapter is proved in Lean."),
    node("def:ext", "definition", "The extended pair model",
         L(O, "ExtIdx ExtE extEmb logitExt marginExt"),
         r"The space $E=\mathbb R^{210}$ adds to the $180$ coordinates of $\Theta_{10}$ thirty "
         r"coordinates $\varepsilon_j(c)$, one for each pair $j<5$ and each $c\in S_3$. The extended "
         r"logit is $f_{\mathrm{ext}}(\theta)(a,b,c)=\sum_i(u_i(a)+v_i(b))^2w_i(c)"
         r"+\sum_j\sqrt2\,z_{j0}z_{j1}\varepsilon_j(c)=\sum_j z_j^\top W_j(c)z_j$ with "
         r"$W_j=\begin{pmatrix}w_{2j}&\varepsilon_j/\sqrt2\\ \varepsilon_j/\sqrt2&w_{2j+1}\end{pmatrix}$. "
         r"The map $\iota:\Theta_{10}\to E$ is the isometric slice $\varepsilon=0$. In words: each pair "
         r"of neurons gets a symmetric $2\times2$ output matrix $W_j$, and the true model is the slice "
         r"where the off-diagonal entries vanish."),
    node("def:QformExt", "definition", "Extended second variation",
         L(O, "marginD1Ext marginD2Ext D2bil marginD2Bil cD1Ext QformExt QbilExt"),
         r"This node defines the linear and quadratic parts of the extended margins, the symmetric "
         r"bilinear form of the quadratic part, and the \textbf{extended second variation} "
         r"$Q_{\mathrm{ext}}(\theta;h)=2\|h\|^2-2\mu_0\sum_AD_2+\frac{2\mu_0}{C}\sum_A(D_1-\bar D_1)^2$, "
         r"with its bilinear form $Q_{\mathrm{ext}}(\theta;h,k)$. The formula is that of the true "
         r"model, applied to the extended margins."),
    node("lem:ext-expansion", "lemma", "Exact cubic expansion of the extended margins",
         L(O, "logitExt_eq logitExt_add marginExt_add D2bil_self D2bil_comm QformExt_eq_QbilExt "
              "QbilExt_comm"),
         r"The extended margins satisfy "
         r"$q_{\mathrm{ext}}(\theta+h)=q_{\mathrm{ext}}(\theta)+D_1+D_2+q_{\mathrm{ext}}(h)$, with no "
         r"remainder. The quadratic part $D_2$ is the diagonal of a symmetric bilinear form, and "
         r"$Q_{\mathrm{ext}}(\theta;h)=Q_{\mathrm{ext}}(\theta;h,h)$ with a symmetric bilinear form. In "
         r"words: like the true model, the extended model has terminating cubic expansions, and its "
         r"second variation is a quadratic form.",
         r"Each identity is \texttt{ring} on the pair form $z_j^\top W_j z_j$."),
    node("def:pairRot", "definition", "Pair rotations",
         L(O, "rotM pairRot"),
         r"For $s\in\mathbb R^5$, the \textbf{pair rotation} $\hat M(s)$ acts on pair $j$ through the "
         r"rotation $R=R(s_j)$: it maps $(u_{2j},u_{2j+1})\mapsto R(u_{2j},u_{2j+1})$ and "
         r"$(v_{2j},v_{2j+1})\mapsto R(v_{2j},v_{2j+1})$ pointwise, and $W_j\mapsto RW_jR^\top$. It is "
         r"a linear isometry of $E$. In words: a pair rotation turns the hidden basis of each pair, "
         r"with one angle per pair."),
    node("thm:pairRot", "theorem", "Pair rotations are symmetries of the extended model",
         L(O, "pairRot_pairRot pairRot_zero logitExt_pairRot QformExt_pairRot QbilExt_pairRot"),
         r"Pair rotations compose additively, $\hat M(s)\hat M(s')=\hat M(s+s')$, and they leave "
         r"$f_{\mathrm{ext}}$, $Q_{\mathrm{ext}}$ and its bilinear form invariant: "
         r"$Q_{\mathrm{ext}}(\hat M\theta;\hat Mh)=Q_{\mathrm{ext}}(\theta;h)$. In words: in the "
         r"extended model, rotating the hidden bases changes nothing.",
         r"The pair form $z_j^\top W_jz_j$ is invariant under $z\mapsto Rz$, $W\mapsto RWR^\top$."),
    node("def:frameMap", "definition", r"The frame map $L(\alpha,\beta)$",
         L(O, "stdMat frameMap"),
         r"The \textbf{frame map} $L(\alpha,\beta)$ acts on each slot function $g:S_3\to\mathbb R$ "
         r"through its std matrix $A(g)=\frac13\sum_xg(x)\rho(x)$, fixing the trivial and sign parts. "
         r"It maps $A\mapsto R_\alpha A$ on $u$-slots, $A\mapsto AR_\beta^\top$ on $v$-slots, and "
         r"$A\mapsto R_\alpha AR_\beta^\top$ on $w$-slots and every $\varepsilon_j$. It is a linear "
         r"isometry. In words: the frame map rotates the frame of the first input by $\alpha$ and "
         r"the frame of the second input by $\beta$, in every neuron at once."),
    node("thm:frameMap", "theorem", "Frame maps compose and commute with pair rotations",
         L(O, "frameMap_frameMap frameMap_zero frameMap_pairRot"),
         r"Frame maps satisfy $L(\alpha,\beta)L(\alpha',\beta')=L(\alpha+\alpha',\beta+\beta')$ and "
         r"$L(0,0)=1$, and they commute with pair rotations: "
         r"$L(\alpha,\beta)\hat M(s)=\hat M(s)L(\alpha,\beta)$. In words: the frame maps form a "
         r"two-parameter group that commutes with the pair rotations.",
         r"The rotation matrices act on different sides of the std matrix."),
    node("lem:slice", "lemma", r"The slice $\varepsilon=0$ is the true model",
         L(O, "logitExt_extEmb D1ext_extEmb D2ext_extEmb QformExt_extEmb"),
         r"On the slice, the extended model agrees with the true one: $f_{\mathrm{ext}}(\iota\theta)="
         r"f_\theta$, and $Q_{\mathrm{ext}}(\iota\theta;\iota h)=Q(\theta;h)$, the second variation of "
         r"Definition~\ref{def:FC}.",
         r"The $\varepsilon$ terms vanish on the slice."),
    node("def:NE", "definition", "Base point, tangent vectors and the fixed normal space",
         L(O, "x₀E Tvec NE"),
         r"In $E$, the \textbf{base point} is $x_0=\iota(\Phi(0))$, the seven tangent vectors are "
         r"$T_k=\iota(D\Phi(0)e_k)$, and the \textbf{fixed normal space} is "
         r"$\tilde N=\mathrm{span}(x_0,T_0,\ldots,T_6)^\perp\subset E$. In words: the normal space of "
         r"the family at its base point, seen inside the extended model."),
    node("lem:conv", "lemma", "The pentagon family inside the extended model",
         L(O, "extEmb_fam extEmb_famD famD_eq_famDir"),
         r"For $p=(\alpha,\beta,t_0,\ldots,t_4)$, $\iota(\Phi(p))=\hat M(-t)L(\alpha,\beta)x_0$ and "
         r"$\iota(D\Phi(p)v)=\hat M(-t)L(\alpha,\beta)\iota(D\Phi(0)v)$, and $D\Phi$ is given by an "
         r"explicit formula. In words: every point of the family, with its tangent vectors, comes from "
         r"the base point by a frame map followed by a pair rotation.",
         r"The hidden vectors satisfy $q_{j,s}(t)=R(t_j)e_s$, so the pairs of $\Phi(\alpha,\beta,t)$ "
         r"are rotated by $R(-t_j)$; likewise $p_j=R_\alpha p_j(0)$ and $r_j=R_\beta r_j(0)$. The chain "
         r"rule transports the derivative."),
    node("thm:transport", "theorem", "Transport of the normal space",
         [O + "normal_transport"],
         r"If $h\perp\Phi(p)$ and $h\perp\mathrm{range}\,D\Phi(p)$, then "
         r"$y=L(\alpha,\beta)^{-1}\hat M(-t)^{-1}\iota(h)$ lies in $\tilde N$ and $\|y\|=\|h\|$. In "
         r"words: undoing the pair rotation and the frame map sends the normal space at any point of "
         r"the family isometrically into the fixed normal space.",
         r"Both $\hat M$ and $L$ are isometries, and Lemma~\ref{lem:conv} transports $\Phi(p)$ and "
         r"$D\Phi(p)$ to $x_0$ and $T$."),
    node("def:ExtPos", "definition", r"The extended-model statement \texttt{ExtPos}",
         [O + "ExtPos"],
         r"The proposition $\texttt{ExtPos}\,C\,m_0$ says that "
         r"$m_0\|y\|^2\le Q_{\mathrm{ext}}(L(\alpha,\beta)x_0;\,L(\alpha,\beta)y)$ for all "
         r"$\alpha,\beta\in\mathbb R$ and all $y\in\tilde N$. In words: at every pair of frame angles, "
         r"the extended second variation is uniformly positive on the transported fixed normal space."),
    node("thm:R", "theorem", r"Two-angle reduction $\mathbb T^7\to\mathbb T^2$ (Prop. R)",
         L(O, "S3SOSCNBound_of_ExtPos S3SOSCN_of_ExtPos"),
         r"If $\texttt{ExtPos}\,C\,m_0$ holds, then $\texttt{S3SOSCNBound}\,C\,m_0$ holds (the same constant); "
         r"hence, if $m_0>0$, $\texttt{S3SOSCN}\,C$ holds. In words: "
         r"to bound the second-order form at all seven angles, it suffices to bound the extended form "
         r"at the two frame angles.",
         r"Given $p$ and $n\in N_p$, transport $n$ to $y\in\tilde N$ (Theorem~\ref{thm:transport}). "
         r"The slice identity and the invariance under $\hat M$ give "
         r"$Q(\Phi(p);n)=Q_{\mathrm{ext}}(L x_0;Ly)\ge m_0\|y\|^2=m_0\|n\|^2$."),
    node("lem:frame-fourier", "lemma", "Trigonometric structure of the frame map",
         L(O, "frameMono frameCoef frameMap_fourier frameMap_apply_fourier"),
         r"The frame map is a combination of nine trigonometric monomials with fixed coefficients: "
         r"$L(\alpha,\beta)=\sum_{m<9}\mathrm{mono}_m(\alpha,\beta)\,C_m$ with the monomials "
         r"$1,\cos\alpha,\sin\alpha,\cos\beta,\sin\beta,\cos\alpha\cos\beta,\cos\alpha\sin\beta,"
         r"\sin\alpha\cos\beta,\sin\alpha\sin\beta$ and fixed linear maps $C_m$. In words: every entry "
         r"of $L(\alpha,\beta)$ has degree at most one in $\alpha$ and at most one in $\beta$.",
         r"Expand $R_\alpha AR_\beta^\top$ entrywise."),

    # ================================================================== trig polys, DFT, SOS
    chapter("Trigonometric polynomials and sums of squares",
            r"Two facts turn a bound at infinitely many frame angles into a finite computation. A "
            r"matrix family whose entries have degree at most $6$ in each angle is determined by its "
            r"$13\times13$ samples, and a sum-of-Hermitian-squares identity with a small residual gives "
            r"a uniform lower bound (\texttt{TrigPoly.lean}, \texttt{SOSLemma.lean} and "
            r"\texttt{FourierSOS.lean}; paper \S\S8.5--8.6 and its certificate appendix). Every result in this "
            r"chapter is proved in Lean."),
    node("def:trigpoly", "definition", "Two-variable trigonometric polynomials",
         L(O, "trigIdx trigBasis TrigPoly2 TrigPoly2R"),
         r"A function $f:\mathbb R^2\to\mathbb C$ is a \textbf{trigonometric polynomial} of degree at "
         r"most $N$ in each variable, $\texttt{TrigPoly2}\,N$, if "
         r"$f(\alpha,\beta)=\sum_{|k|,|l|\le N}c_{kl}\,e^{i(k\alpha+l\beta)}$. The predicate "
         r"\texttt{TrigPoly2R} is the same for real-valued $f$."),
    node("lem:trig-closure", "lemma", "Closure properties",
         L(O, "TrigPoly2.const TrigPoly2.add TrigPoly2.sum TrigPoly2.mul TrigPoly2.mono "
              "TrigPoly2R.const TrigPoly2R.add TrigPoly2R.sub TrigPoly2R.sum TrigPoly2R.mul "
              "TrigPoly2R.const_mul TrigPoly2R.mono TrigPoly2R.cos_fst TrigPoly2R.sin_fst "
              "TrigPoly2R.cos_snd TrigPoly2R.sin_snd"),
         r"Constants are trigonometric polynomials, and so are $\cos$ and $\sin$ of $\alpha$ or "
         r"$\beta$, with degree $1$. Trigonometric polynomials are closed under sums, differences, "
         r"scalar multiples and finite sums, and under products, with degrees adding. A polynomial of "
         r"degree at most $N$ also has degree at most $N'$ for every $N'\ge N$.",
         r"Products of basis characters are basis characters."),
    node("def:dft", "definition", "Sample points and the 2-D DFT",
         L(O, "samplePt dft2 dft2Mat"),
         r"The \textbf{two-dimensional DFT} of $f$ on the $M\times M$ grid of sample points is "
         r"$\mathrm{dft2}_M f(k,l)=\frac1{M^2}\sum_{a,b<M}f(2\pi a/M,2\pi b/M)\,"
         r"e^{-i(k2\pi a/M+l2\pi b/M)}$, and it acts entrywise on matrices."),
    node("lem:roots", "lemma", "Orthogonality of roots of unity",
         [O + "sum_range_exp_samplePt"],
         r"For every integer $j$, the sum $\sum_{a<M}e^{ij2\pi a/M}$ equals $M$ if $M$ divides $j$, "
         r"and $0$ otherwise.",
         r"This is a geometric sum."),
    node("thm:sampling", "theorem", "Exact DFT",
         L(O, "dft2_eq_coeff TrigPoly2.eq_sum_dft2 eq_sum_dft2Mat map_ofReal_eq_sum_dft2Mat"),
         r"If $2N<M$, the DFT of the samples of a $\texttt{TrigPoly2}\,N$ returns its coefficients "
         r"without error, and $f(\alpha,\beta)=\sum_{|k|,|l|\le N}\mathrm{dft2}_Mf(k,l)\,"
         r"e^{i(k\alpha+l\beta)}$ everywhere; the same holds for matrix-valued and real matrix-valued "
         r"families. In words: a trigonometric polynomial of low degree is determined by finitely many "
         r"samples, and the DFT recovers it.",
         r"Apply Lemma~\ref{lem:roots}: for $|k|,|k'|\le N$ we have $|k-k'|<M$, so distinct "
         r"frequencies do not alias."),
    node("def:sos-data", "definition", "Sum-of-squares data",
         L(SOS, "box OnTorus Kz Wz resid frob vnormSq"),
         r"This node defines $K(z)=\sum_{e\in\{-1,0,1\}^2}z^e\hat K_e$ and "
         r"$W(z)=\sum_{q\in\{0,1\}^2}z^qY_q$, the \textbf{residuals} "
         r"$R_e=\hat K_e-\varepsilon_0[e=0]I-\sum_{q-p=e}Y_p^*Y_q$, the Frobenius norm "
         r"$\|A\|_F=(\sum|A_{ij}|^2)^{1/2}$, written out explicitly, and the torus "
         r"$|z_1|=|z_2|=1$. In words: the residual $R_e$ measures, coefficient by coefficient, how far "
         r"$K(z)-\varepsilon_0I$ is from the sum of Hermitian squares $W(z)^*W(z)$."),
    node("lem:sos-identity", "lemma", "Algebraic sum-of-squares identity",
         [SOS + "Kz_sub_eq"],
         r"On the torus, $K(z)-\varepsilon_0I=W(z)^*W(z)+\sum_ez^eR_e$. In words: on the torus, "
         r"$K(z)-\varepsilon_0I$ is a sum of Hermitian squares plus the residuals.",
         r"On the torus, $\overline{z^p}z^q=z^{q-p}$."),
    node("thm:sos-bound", "theorem", "Sum-of-squares bound",
         L(SOS, "norm_qform_le sos_bound sos_bound_real"),
         r"If $\sum_e\|R_e\|_F\le\eta$, then $(\varepsilon_0-\eta)\|v\|^2\le\mathrm{Re}\,v^*K(z)v$ for "
         r"every $z$ on the torus and every $v$. No eigenvalue computation is needed. In words: a sum "
         r"of Hermitian squares is positive semidefinite at every point, so residuals of total size "
         r"$\eta$ lower the bound by at most $\eta$.",
         r"The sum of squares contributes $v^*W^*Wv=\|Wv\|^2\ge0$, and each residual contributes at "
         r"most $\|R_e\|_F\|v\|^2$ in absolute value, because $|v^*Av|\le\|A\|_F\|v\|^2$ "
         r"(Cauchy--Schwarz)."),
    node("def:fourier-split", "definition", "Affine and off-affine Fourier coefficients",
         L(O, "cfMat khatOf affIdx offIdx epsE"),
         r"For a real family $K(\alpha,\beta)$, \texttt{cfMat} holds the $13\times13$ DFT coefficients "
         r"of its samples. The \textbf{affine coefficients} are $\hat K_e=\texttt{cfMat}(3e_1,3e_2)$ for "
         r"$e\in\{-1,0,1\}^2$, and the \textbf{off-affine mass} is "
         r"$\varepsilon_E(K)=\sum\|\texttt{cfMat}(k,l)\|_F$ over the other $(k,l)\in[-6,6]^2$."),
    node("lem:fourier-split", "lemma", "Fourier decomposition",
         [O + "map_eq_Kz_add_rest"],
         r"If every entry of $K$ is $\texttt{TrigPoly2R}\,6$, then "
         r"$K(\alpha,\beta)=K(e^{3i\alpha},e^{3i\beta})+\sum_{\mathrm{off}}e^{i(k\alpha+l\beta)}"
         r"\texttt{cfMat}(k,l)$. In words: the family splits into its affine part, evaluated at "
         r"$z=(e^{3i\alpha},e^{3i\beta})$, and the off-affine frequencies.",
         r"Apply exact sampling (here $2\cdot6<13$) and split the sum by frequency."),
    node("thm:fourier-sos", "theorem", "Sum-of-squares lemma",
         [O + "fourier_sos_bound"],
         r"If every entry of $K$ is $\texttt{TrigPoly2R}\,6$ and the SOS residual of $\hat K$ is at most "
         r"$\eta$, then $(\varepsilon_0-\eta-\varepsilon_E(K))\|v\|^2\le v^\top K(\alpha,\beta)v$ for "
         r"all $\alpha,\beta$ and all real $v$. In words: if the affine Fourier part of $K$, minus "
         r"$\varepsilon_0$, is a sum of Hermitian squares up to residuals of total size $\eta$, then "
         r"every $K(\alpha,\beta)$ has all eigenvalues at least $\varepsilon_0-\eta-\varepsilon_E(K)$.",
         r"Combine Lemma~\ref{lem:fourier-split}, the sum-of-squares bound on the affine part, and "
         r"$|v^\top Av|\le\|A\|_F\|v\|^2$ on the rest."),

    # ================================================================== certificate
    chapter("The certified matrix family and the finite certificate",
            r"The sum-of-squares lemma reduces the second-order condition to a statement about finitely "
            r"many numbers. This chapter (\texttt{Certificate.lean}; paper \S\S8.5--8.8 and its certificate appendix) "
            r"defines the explicit matrix family \texttt{Kfam}, proves its Fourier degree, and states "
            r"the finite hypothesis \texttt{SOSCert}. It then records the one computation outside Lean, "
            r"which establishes \texttt{SOSCert}, and three independent cross-checks that the proof "
            r"does not use. Every result in this chapter is proved in Lean except these four: the "
            r"statement of the certified computation is a Lean proposition, and the cross-checks are "
            r"not in Lean."),
    node("lem:frame-degree", "lemma", "The frame map has degree one",
         L(O, "trigBasis_sep TrigPoly2.mul_sep TrigPoly2R.mul_sep frameMono_trigPoly coord_trigPoly"),
         r"Every coordinate of $L(\alpha,\beta)v$ is $\texttt{TrigPoly2R}\,1$. Also, a product "
         r"$f(\alpha)g(\beta)$ of one-variable polynomials of degree at most $N$ has degree at most $N$ "
         r"in each variable.",
         r"This follows from Lemma~\ref{lem:frame-fourier}."),
    node("lem:Qbil-degree", "lemma", "Degrees of the margin terms",
         L(O, "zE_trigPoly pairTri_trigPoly marginD2Bil_trigPoly marginD1Ext_trigPoly "
              "cD1Ext_trigPoly QbilExt_trigPoly"),
         r"In the rotated frame, the margin terms are trilinear in the coordinates, so they have "
         r"degree at most $3$, and $Q_{\mathrm{ext}}(Lx_0;Lh,Lk)$ has degree at most $6$ in each of "
         r"$\alpha$ and $\beta$.",
         r"Use closure under products; the penalty is a product of two terms of degree $3$."),
    node("def:Kfam", "definition", r"The certified matrix family \texttt{Kfam}",
         L(O, "μ₀ augE Qmat Kfam"),
         r"Let $\mu_0=1/(9\kappa)$. The \textbf{certified matrix family} is the $210\times210$ matrix "
         r"$\texttt{Kfam}(\alpha,\beta)=Q(\alpha,\beta)+\texttt{augE}$, where "
         r"$Q(\alpha,\beta)_{ij}=Q_{\mathrm{ext}}(L x_0;Le_i,Le_j)$ with $C=\mu_0$ (penalty "
         r"$2\mu_0/C=2$), and the \textbf{augmentation} "
         r"$\texttt{augE}=\sum_kT_kT_k^\top+3x_0x_0^\top/\|x_0\|^2$ vanishes on $\tilde N$. In words: "
         r"the matrix \texttt{Kfam} is the extended second-order form at the frame angles $(\alpha,\beta)$, pulled "
         r"back to fixed coordinates, plus a positive term on the radial and tangent directions."),
    node("thm:Fprime", "theorem", r"Fourier degree (Prop. F$'$)",
         [O + "Kfam_trigPoly"],
         r"Every entry of \texttt{Kfam} is a trigonometric polynomial of degree at most $6$ in each of "
         r"$\alpha$ and $\beta$. In words: by exact sampling, the $13\times13$ samples of \texttt{Kfam} "
         r"determine the whole family.",
         r"Apply Lemma~\ref{lem:Qbil-degree} to $Q$; the augmentation is constant."),
    node("lem:Kfam-qform", "lemma", r"\texttt{Kfam} on the normal space",
         L(O, "augE_mulVec QformExt_frame Kfam_qform"),
         r"For $y\in\tilde N$, $y^\top\texttt{Kfam}(\alpha,\beta)y=Q_{\mathrm{ext}}(Lx_0;Ly)$. In words: "
         r"on the fixed normal space, the matrix computes the extended second variation.",
         r"The augmentation vanishes on $\tilde N$, and $Q_{\mathrm{ext}}$ expands bilinearly in "
         r"coordinates."),
    node("thm:extPos-of-sos", "theorem", r"From the sum-of-squares data to \texttt{ExtPos}",
         [O + "extPos_of_sos"],
         r"If the SOS residual of $\hat K=\texttt{khatOf Kfam}$ is at most $\eta$ and "
         r"$\varepsilon_E(\texttt{Kfam})\le\delta$, then "
         r"$\texttt{ExtPos}\,\mu_0\,(\varepsilon_0-\eta-\delta)$. In words: a sum-of-squares "
         r"certificate for the samples of \texttt{Kfam} gives the extended-model bound with constant "
         r"$\varepsilon_0-\eta-\delta$.",
         r"Apply Theorem~\ref{thm:fourier-sos}, whose degree hypothesis is Prop.~F$'$, and "
         r"Lemma~\ref{lem:Kfam-qform}."),
    node("def:SOSCert", "definition", r"The finite certificate \texttt{SOSCert}",
         [O + "SOSCert"],
         r"Take a factor $Y$, made of complex matrices $Y_q$, $q\in\{0,1\}^2$, with $210$ columns and a "
         r"common finite number of rows, and reals $\varepsilon_0,\eta,\delta$. The \textbf{finite "
         r"certificate} $\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$ is the conjunction of three "
         r"conditions: (1) $\sum_{e\in\{-1,0,1\}^2}\|R_e\|_F\le\eta$, where "
         r"$R_e=\hat K_e-\varepsilon_0[e=0]I-\sum_{q-p=e}Y_p^*Y_q$ and $\hat K_e$ is the $(3e_1,3e_2)$ "
         r"DFT coefficient of the $13\times13$ samples of \texttt{Kfam}; (2) "
         r"$\sum\|\hat K_{(k,l)}\|_F\le\delta$ over the other $(k,l)\in[-6,6]^2$; (3) "
         r"$0<\varepsilon_0-\eta-\delta$. Every quantity is a finite expression in the $169$ samples "
         r"$\texttt{Kfam}(2\pi a/13,2\pi b/13)$. In words: up to residuals of total size $\eta$, the "
         r"affine Fourier part of \texttt{Kfam} minus $\varepsilon_0$ is a sum of Hermitian squares; "
         r"the other Fourier coefficients have total size at most $\delta$; and $\varepsilon_0$ exceeds "
         r"$\eta+\delta$."),
    node("lem:mu0", "lemma", r"Bounds on $\mu_0$",
         L(O, "two_ninths_le_κ μ₀_pos μ₀_le_half"),
         r"The constant $\kappa$ is at least $2/9$, hence $0<\mu_0=1/(9\kappa)\le1/2$. In words: the "
         r"penalty $C=\mu_0$ satisfies the hypothesis $0<C\le1/2$ of the refutation from "
         r"normal-space positivity.",
         r"We have $\kappa^3=1/5>(2/9)^3$."),
    node("thm:S3SOSCN-of-SOSCert", "theorem", "Uniform second-order bound",
         L(O, "S3SOSCNBound_of_SOSCert uniform_bound_of_SOSCert "
               "S3SOSCBound_of_SOSCert bridge_bound_of_SOSCert S3SOSCN_of_SOSCert"),
         r"If $\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$ holds, then $\texttt{S3SOSCN}\,\mu_0$ "
         r"holds, with the explicit constant $m_0=\varepsilon_0-\eta-\delta$ "
         r"($\texttt{S3SOSCNBound}\,\mu_0\,(\varepsilon_0-\eta-\delta)$). At the certified witnesses "
         r"($\varepsilon_0$ the binary double $0.2305$, $\eta=5.142\times10^{-12}$, "
         r"$\delta=1.897\times10^{-30}$) this gives $m_0=0.2304$, and the bridge with "
         r"$B=(m_0+2)/R^2$. In words: the finite certificate gives a uniform lower bound $0.2304$ for "
         r"the second-order form on the normal spaces, at every point of the pentagon family.",
         r"Apply Theorem~\ref{thm:extPos-of-sos}, then Prop.~R (Theorem~\ref{thm:R})."),
    node("thm:SOSCert-holds", "theorem", r"Finite certificate: \texttt{SOSCert} holds",
         [],
         r"There are a factor $Y$ ($4$ blocks of size $516\times210$) and reals $\varepsilon_0$ (the "
         r"binary double nearest $0.2305$), $\eta$, $\delta$ such that "
         r"$\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$ holds, with " + bound(r"\eta", r"\le", "eta") + ", " +
         bound(r"\delta", r"\le", "delta") + " and " +
         bound(r"m_0=\varepsilon_0-\eta-\delta", r"\ge", "m0") + r". The statement is a Lean "
         r"proposition; its proof is a computation outside Lean. In words: a computer, using interval "
         r"arithmetic that encloses every exact real number it touches, has checked the three "
         r"inequalities of \texttt{SOSCert} for explicit data.",
         r"Run \texttt{python3 -I certificates/theorem-U/certify\_lean\_hyp.py}. Its data file "
         r"\texttt{sos\_factors\_eps0.2305.npz} holds $F\in\mathbb C^{4\times516\times210}$, read as "
         r"exact dyadic rationals, and $Y_q=F_qP$ with the coordinate permutation $P$, here the "
         r"identity. In Arb ball arithmetic at 128 bits, the script rebuilds the $169$ samples of "
         r"\texttt{Kfam} from the Lean definitions (\texttt{leanmodel.py}), takes the DFT, and bounds "
         r"the two Frobenius sums of \texttt{SOSCert}. It checks conjunct (3) for outward-rounded "
         r"decimal values in exact rational arithmetic. If every check passes, it prints "
         r"\texttt{CERTIFIED} and exits with status $0$; on any failed check it prints "
         r"\texttt{NOT CERTIFIED} and exits with status $2$. Reference run: " +
         cert("time") + r". Output: \texttt{certificates/theorem-U/out\_certify\_lean\_hyp.txt}. The "
         r"script also cross-checks \texttt{Kfam}, entry by entry at four sample points, against an "
         r"independent implementation of the paper's construction, and the Lean formulas against each "
         r"other; these checks are not used in the bound. The factor was found by an untrusted "
         r"semidefinite program (\texttt{find\_sos/}). A floating-point computation, which is "
         r"numerical evidence only, puts the minimum of the affine part at about $0.230946$.",
         uses=["def:SOSCert"], refs=[O + "SOSCert"]),
    node("comp:ut-sos", "computation", "Sum-of-squares certificate, paper form (cross-check, not used)",
         [],
         r"The script \texttt{certificates/theorem-U/certify\_ut\_sos.py} certifies, with the same "
         r"factor data, the paper's statement "
         r"$\lambda_{\min}(K_{\mathrm{ext}}|_{\tilde N})\ge0.230499999994858$ on the whole torus "
         r"(residual at most $5.1417\times10^{-12}$; remainder $\varepsilon_E\le9.01\times10^{-31}$, so "
         r"$c\,\varepsilon_E\le1.81\times10^{-30}$ with $c=2$; about 110\,s). It builds its matrices with the paper's construction (\texttt{ucoeffs.py}, "
         r"\texttt{extarb.py}), not from the Lean definitions, so it certifies a different finite "
         r"statement from \texttt{SOSCert}. It is an independent cross-check, and the proof does not "
         r"use it.",
         uses=["def:ExtPos"], stated=False),
    node("comp:ut-gersh", "computation", "Vertex-grid certificate (cross-check, not used)",
         [],
         r"The script \texttt{certificates/theorem-U/certify\_ut.py} combines concavity on the "
         r"bidisk, the $32\times32$ vertex pairs of two polygons, and Gershgorin's theorem after "
         r"near-diagonalization. It obtains $\lambda_{\min}(K_{\mathrm{ext}}|_{\tilde N})\ge"
         r"0.1355012894697$ on the whole torus (about 6\,min). It is an independent method for the "
         r"same statement of the paper, and the proof does not use it.",
         uses=["def:ExtPos"], stated=False),
    node("comp:A", "computation", r"Local certificate at $p=0$ (cross-check, not used)",
         [],
         r"The script \texttt{certificates/theorem-A/certify\_std.py} works at the base point $p=0$ "
         r"with $C=1/100$, in Arb at 200 bits, and applies Gershgorin's theorem after "
         r"near-diagonalization. It shows $\lambda_{\min}(K_C+TT^\top+3dd^\top/\|d\|^2)\ge0.371371$ and "
         r"$\mathrm{rank}\,D\Phi(0)=7$, where $d=\Phi(0)$ and $T=D\Phi(0)$. This corroborates the main "
         r"computation at one point, at a different $C$ and by a different method; the proof does not "
         r"use it. The rank statement is also proved in Lean, at every point of the family "
         r"(Lemma~\ref{lem:torus}).",
         uses=["def:FC", "def:fam"], stated=False),

    # ================================================================== main theorem
    chapter("The main theorem",
            r"Everything is now in place. This chapter gives the Lean theorem that derives "
            r"$\neg\texttt{O56}$ from \texttt{SOSCert}, and the main theorem, which combines it with "
            r"the one certified computation (paper \S8.10). Its last node, the local trap at the base "
            r"point (paper \S8.11), is proved in Lean from the same hypothesis \texttt{SOSCert}, so in "
            r"Lean it is not an independent check."),
    node("thm:not-O56-of-SOSCert", "theorem", r"Pentagon trap from \texttt{SOSCert} (Lean)",
         L(O, "not_O56_of_SOSCert not_O56At_of_SOSCert"),
         r"Let $Y$ be any factor and $\varepsilon_0,\eta,\delta$ any reals. If "
         r"$\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$ holds, then $\texttt{O56}$ is false, and "
         r"$\texttt{O56At}(m,\tau)$ fails for every $m\ge10$ and every $\tau$ (for $m<100$ immediately, "
         r"since $\texttt{O56At}$ requires $m\ge100$; the substantive form there is "
         r"$\neg\texttt{DetSelectedAt}$, Theorem~\ref{thm:condtrap-S3}). In words: Lean derives "
         r"the refutation from the finite hypothesis alone.",
         r"Combine Theorem~\ref{thm:S3SOSCN-of-SOSCert}, Lemma~\ref{lem:mu0} and "
         r"Theorem~\ref{thm:final-SOSCN}. The command \texttt{\#print axioms} reports only "
         r"\texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}."),
    node("thm:main", "theorem", "Pentagon trap: Conjecture 5.6 is false",
         [],
         r"Conjecture~5.6 is false: $\texttt{O56}$ does not hold. More precisely, "
         r"$\texttt{O56At}(m,\tau)$ fails for every $m\ge10$ and every $\tau$ (for $m<100$ this is "
         r"immediate from the definition, since $\texttt{O56At}$ requires $m\ge100$; at those widths "
         r"the substantive Lean statement is $\neg\texttt{DetSelectedAt}$, "
         r"Theorem~\ref{thm:condtrap-S3}); and for every $m\ge10$, "
         r"$\tau>0$ and $\varepsilon\in(0,1)$ there are a nonempty open set $U$ and $\lambda_0>0$ such "
         r"that every training trajectory from $U$ with $\lambda<\lambda_0$ has "
         r"$b_{\mathrm{sgn}}<\varepsilon$ for all time. In words: at every width $m\ge10$ and for every "
         r"threshold $\varepsilon$, an open set of initializations keeps the sign weight below "
         r"$\varepsilon$ forever, for every small weight decay; so training does not select both "
         r"classes with probability tending to $1$.",
         r"Apply Theorem~\ref{thm:not-O56-of-SOSCert} (Lean) to the data of "
         r"Theorem~\ref{thm:SOSCert-holds} (Arb). The proof is therefore \textbf{computer-assisted}: "
         r"Lean checks every step except the computation of Theorem~\ref{thm:SOSCert-holds}, which "
         r"Arb checks. A Lean proof of that computation, by a verified interval checker, would make "
         r"the refutation fully formal.",
         puses=["thm:SOSCert-holds", "thm:not-O56-of-SOSCert"], refs=[M + "O56", M + "O56At"]),
    node("thm:localtrap", "theorem", r"Local trap at the base point, from \texttt{SOSCert}",
         L(O, "StrictMaxModulo.localTrap gammaBar_fam localTrap_of_SOSCert localTrap_pad_of_SOSCert "
              "isLocalMax_gammaBar_of_SOSCert isLocalMax_gammaBar_pad_of_SOSCert"),
         r"Assume $\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$. For every $\varepsilon>0$ there "
         r"is an open cone $U\subseteq\Theta_{10}$ containing the ray $\mathbb R_{>0}\Phi(0)$ with "
         r"$\bar\gamma\le\gamma^*=1/(54\sqrt{10})$ on $U$, and equality on $U$ exactly on "
         r"$\mathbb R_{>0}\Phi(B(0,\varepsilon))$; the same holds for $\Phi(0)\oplus0$ at every width "
         r"$m\ge10$, and $\Phi(0)$ is a local maximum of $\bar\gamma$. In words: the paper's local "
         r"trap. The paper proves it from the local certificate at $p=0$ "
         r"(Computation~\ref{comp:A}); Lean proves it from \texttt{SOSCert}, "
         r"through the strict maximum of Theorem~\ref{thm:SO} for the pentagon family, so the Lean "
         r"version is not independent of the main theorem's hypothesis.",
         r"A strict local maximum modulo a compact family gives an open cone around each of its rays; "
         r"Lemma~\ref{lem:fam-fibres} identifies the points of the family near $\Phi(0)$ as "
         r"$\Phi(p)$ with $p$ small."),

    # ================================================================== beyond S3
    chapter("Beyond $S_3$",
            r"Is the pentagon network an accident of $S_3$? No: it is one instance of a construction "
            r"for every finite group with a faithful irreducible representation of real type, and the "
            r"obstruction that forced a two-angle certificate for $S_3$ can be named. This chapter "
            r"formalizes paper \S9 and its appendix of proofs, together with the exact symmetry argument "
            r"inside the paper's numerical observation on strata. None of it is used by the refutation. "
            r"Every result here is proved in Lean, under explicit hypotheses that each node states: "
            r"``irreducible of real type'' is the hypothesis \texttt{SchurOrthogonal} (equivalent to it "
            r"by Lemma~\ref{lem:schur-real-type}), the completeness "
            r"of characters is a hypothesis of the isotypic splitting, the symmetry orbit is not shown "
            r"to be an embedded submanifold, and the second-order hypothesis of the conditional trap is "
            r"read in a set form, which for $S_3$ is proved from \texttt{SOSCert}."),
    node("def:orthrep", "definition", "Orthogonal representations and Schur orthogonality",
         L(GN, "OrthRep chi SchurOrthogonal"),
         r"An \textbf{orthogonal representation} $\rho:G\to O(d)$ is a group homomorphism into the "
         r"orthogonal $d\times d$ matrices, with character $\chi=\mathrm{tr}\,\rho$. It satisfies "
         r"\textbf{Schur orthogonality}, \texttt{SchurOrthogonal}, if "
         r"$\sum_g\rho(g)_{ij}\rho(g)_{kl}=\frac{|G|}d\delta_{ik}\delta_{jl}$. In words: the orthogonality "
         r"relations of matrix coefficients; for an orthogonal representation with $d\ge1$ they hold if "
         r"and only if $\rho$ is irreducible of real type, that is, its complexification is simple "
         r"(Lemma~\ref{lem:schur-real-type}), and every node of this chapter uses them in place of "
         r"that hypothesis."),
    node("lem:split", "lemma", "Isotypic splitting",
         L(GN, "nuS activeSet trilin sum_activeSet_margin sum_activeSet_margin_eq_trilin nuS_coeff "
               "nuS_coeff_one sum_activeSet_margin_expand"),
         r"Let $\nu_S=|S|\delta_e-\mathbf 1_S$ and $A_S=\{(a,b,c):abc^{-1}\in S\}$. For every $\theta$, "
         r"$\sum_{k\in A_S}q_k(\theta)=\sum_{a,b,c}\nu_S(abc^{-1})f_\theta(a,b)(c)"
         r"=2\sum_i\Lambda_{\nu_S}(u_i,v_i,w_i)$, and the coefficients of $\nu_S$ against the "
         r"characters are $c_\chi=\frac1n(|S|\chi(e)-\sum_{g\in S}\overline{\chi(g)})$, with $c_1=0$. If "
         r"$\nu_S=\sum_\chi c_\chi\chi$ (an \textbf{explicit hypothesis}: the completeness of "
         r"characters is not in Mathlib), then "
         r"$\sum_{k\in A_S}q_k=2\sum_\chi c_\chi\sum_i\Lambda_{\bar\chi}(u_i,v_i,w_i)$. In words: summing "
         r"the margins over an active set defined by conjugacy classes produces character templates.",
         r"For fixed $(a,b)$, sum the margins over the wrong answers $c$ with $abc^{-1}\in S$; then apply "
         r"Lemma~\ref{lem:templates}(b)."),
    node("lem:split-particular", "lemma", "Isotypic splitting: trivial components and one real-type class",
         L(GN, "trilin_add_const lem_split_trivial lem_split_rho trilin_chi_eq"),
         r"For every $S$, $\sum_{k\in A_S}q_k$ does not change when constants are added to the "
         r"components $u_i,v_i,w_i$. For a conjugation-closed $S$ and one $\rho$ satisfying "
         r"\texttt{SchurOrthogonal}, the $V_{[\rho]}$-components of each neuron enter "
         r"$\sum_{k\in A_S}q_k$ only through the trilinear $[\rho]$-term and do not interact with the "
         r"other components. In words: the paper's ``in particular'' clause, for the trivial "
         r"components and for one real-type class at a time; complex and quaternionic classes, and "
         r"the statement that nothing else remains, are not covered.",
         r"Templates are blind to constants; Schur orthogonality kills the mixed terms."),
    node("ex:nuS3", "proposition", r"The splitting for $S_3$",
         L(O, "nuS3_eq_nuS nuS3_values nuS3_eq_sgn_add_std nuS3_coef nuS3_splitting"),
         r"For $G=S_3$ and $S$ the transpositions, $\nu_S=\chi_{\mathrm{sgn}}+\chi_{\mathrm{std}}$, "
         r"$c_{\mathrm{sgn}}=c_{\mathrm{std}}=1$, and "
         r"$\sum_{k\in A_S}q_k=2\sum_i(u_i\cdot\mathrm{sgn})(v_i\cdot\mathrm{sgn})(w_i\cdot\mathrm{sgn})"
         r"+54\sum_i\mathrm{tr}(A(u_i)A(v_i)A(w_i)^\top)$. In words: for $S_3$ the splitting is "
         r"unconditional, since the expansion of $\nu_S$ is checked directly.",
         r"Compare the values $3,-1,0$ of $\nu_S$ with the character table."),
    node("cor:2I", "corollary", r"$H=2I$ off the chosen representation",
         L(GN, "lagHess lagHess_offdiag cor_2I cor_2I_hess cor_2I_grad"),
         r"Let $\rho$ satisfy \texttt{SchurOrthogonal}, $S$ be conjugation-closed, and every "
         r"component of $\theta$ lie in $V_{[\rho]}$. Then the Hessian $H=2I-\nabla^2F$ is block "
         r"diagonal over neurons, equals $2I$ on all coordinates outside $V_{[\rho]}^3$, and does not "
         r"couple $V_{[\rho]}^3$ to its complement; and for every real class function orthogonal to "
         r"$\chi_\rho$, the gradient of its template term vanishes at $\theta$. In words: a network that "
         r"uses only $\rho$ sees the other classes only at third order.",
         r"A trilinear form whose three arguments vanish has zero gradient and Hessian there."),
    node("lem:faithful", "lemma", "Faithfulness",
         L(GN, "outputSpace lem_faithful injective_of_qmin_pos"),
         r"Let $(\sigma_i)$ be any family of matrix representations (irreducible or not) and "
         r"$k\ne e$ an element of the kernel of every $\sigma_i$. If every output function $w_i$ lies "
         r"in $V_{\mathrm{triv}}\oplus\bigoplus_iV_{[\sigma_i]}$, then $f_\theta(a,b)(\cdot)$ is constant "
         r"on the cosets of $k$, $q_{(a,b,abk)}(\theta)=0$, $q_{\min}\le0$ and $\bar\gamma\le0$. In "
         r"words: a network whose outputs use a single representation can classify only if that "
         r"representation is faithful.",
         r"Matrix coefficients of $\sigma_i$ do not see right multiplication by $k$."),
    node("def:brf", "definition", "Balanced rank-one frame",
         L(GN, "rankOne BalancedRankOneFrame"),
         r"A \textbf{balanced rank-one frame} is a family $M_j=p_jr_j^\top$, $j\in\iota$, with unit "
         r"vectors $p_j,r_j\in\mathbb R^d$, $\sum_jM_j=0$ and $\sum_j\langle M_j,X\rangle_FM_j="
         r"\frac{\ell}{d^2}X$ for all $X$, where $\ell=|\iota|$. In words: rank-one matrices that sum "
         r"to zero and look the same in every direction of $M_d(\mathbb R)$."),
    node("lem:brf", "lemma", "Frames exist",
         L(GN, "BalancedRankOneFrame.card_ge RegularSimplex productFrame productFrame' "
               "pentagon_inner pentagonFrame") + L(O, "ev_add_nat_mul_pi pvec_rvec_pentagon"),
         r"(a) A nonempty balanced rank-one frame in $M_d(\mathbb R)$, $d\ge1$, has $\ell\ge d^2+1$. "
         r"(b) If each $\{p^{(b)}_a\}_a$ is a regular simplex of $d+1$ unit vectors and $(r_b)$ is an "
         r"orthonormal basis, then $\{p^{(b)}_ar_b^\top\}$ is a balanced rank-one frame of size "
         r"$d(d+1)$. (c) For $d=2$, $e(\alpha+j\pi/5)e(\beta+3j\pi/5)^\top$, $j=0,\ldots,4$, is one of "
         r"size $5$. Reversing the signs of both factors for odd $j$ changes no matrix and makes the "
         r"$j$-th matrix $e(\alpha+6j\pi/5)e(\beta+8j\pi/5)^\top$: with $w_k=e(2\pi k/5)$ the vertices of a "
         r"regular pentagon, the frame is $w_{3j}w_{-j}^\top$ rotated, a pentagram times a pentagon. "
         r"In words: frames exist in every dimension, and the pentagon frame has the minimal size "
         r"in dimension $2$. (The empty family satisfies the definition vacuously, hence ``nonempty'' "
         r"in (a).)",
         r"(a) A tight frame spans, and a unit-norm tight frame with $\ell=d^2$ is orthonormal. "
         r"(c) Five unit vectors in $\mathbb R^4$ with pairwise inner products $-\frac14$."),
    node("def:config", "definition", r"The configuration $\theta(\mathcal F)$",
         L(GN, "chiMax Smax cchi mu0 C0 IsUniformKKT config"),
         r"Given $\rho$, a balanced rank-one frame $\{p_jr_j^\top\}$ and orthonormal bases "
         r"$q_{j,\cdot}$, and an enumeration of the $\ell d$ neurons by the pairs $(j,s)$, the "
         r"configuration $\theta(\mathcal F)$ has neuron $(j,s)$ with "
         r"$(X,Y,Z)=\kappa(p_jq_{j,s}^\top,q_{j,s}r_j^\top,p_jr_j^\top)$ in the coordinates "
         r"$u_X(g)=\langle X,\rho(g)\rangle_F$. Here $\chi_{\max}=\max_{g\ne e}\chi(g)$, "
         r"$S=\{g\ne e:\chi(g)=\chi_{\max}\}$, $c_\chi=|S|(d-\chi_{\max})/n$, "
         r"$\mu_0=1/(c_\chi(n/d)^2\kappa)$, and $C_0$ is the relative slack of the other classes "
         r"($C_0:=1$ when $S=G\setminus\{e\}$, where the paper puts $+\infty$). \texttt{IsUniformKKT} "
         r"is the KKT condition with a uniform multiplier on an active set."),
    node("thm:config", "theorem", "Single-irrep configurations, items (1)--(5)",
         L(GN, "thm_config_1 thm_config_2_eq thm_config_2_active thm_config_2_slack thm_config_3 "
               "thm_config_4_centered thm_config_4_rho thm_config_4_other chiC_mem_irrChar "
               "thm_config_4_other' centeredLogit_config_ne thm_config_5 ConfigItems "
               "configItems_config"),
         r"Let $\rho$ be faithful and satisfy \texttt{SchurOrthogonal}, $d\ge2$, and "
         r"$\kappa^3=d^2/(2\ell(d-\chi_{\max}))$. Then $\theta=\theta(\mathcal F)$ has (1) "
         r"$f_\theta(a,b)(c)=\chi(abc^{-1})/(d-\chi_{\max})$; (2) margins $1$ on $A_S$ and at least "
         r"$1+C_0$ elsewhere; (3) $\|\theta\|^2=3n\ell\kappa^2$; (4) $b_{[\rho]}=1$ and $b_T=0$ for every "
         r"other class $T$; (5) the KKT identity with the uniform multiplier $\mu_0$ on $A_S$. In words: "
         r"the configuration outputs a multiple of the character template of $\rho$, so it uses "
         r"$\rho$ alone, and it is a KKT point with one multiplier. For (4), Lean derives from "
         r"\texttt{SchurOrthogonal} that $\chi$ is an irreducible character. (\texttt{SchurOrthogonal} "
         r"is equivalent to ``irreducible of real type'', i.e.\ to simplicity of the complexification, "
         r"by Lemma~\ref{lem:schur-real-type}.)",
         r"Expand the activation block by block: balance cancels the squared terms, and tightness "
         r"turns the cross terms into the character."),
    node("lem:schur-real-type", "lemma", "Schur orthogonality is irreducibility of real type",
         L(GN, "schurOrthogonal_of_simple schurOrthogonal_iff_simple schurOrthogonal_iff_mem_irrChar"),
         r"Let $\rho:G\to O(d)$ be an orthogonal representation with $d\ge1$. Then "
         r"\texttt{SchurOrthogonal}~$\rho$ holds if and only if the complexification of $\rho$ (the "
         r"representation of $G$ on $\mathbb C^d$ by the same matrices) is a simple object of "
         r"$\mathrm{FDRep}_{\mathbb C}G$, and if and only if its character is an irreducible "
         r"character. In words: the hypothesis \texttt{SchurOrthogonal} used throughout this chapter is "
         r"exactly ``irreducible of real type''. (For $d=0$ the relations hold vacuously, so $d\ge1$ is "
         r"needed.)",
         r"If the relations hold, then $\frac1n\sum_g|\chi(g)|^2=1$, so the complexification is "
         r"irreducible. Conversely, $\sum_g\rho(g)A\rho(g)^\top$ intertwines the complexification, so by "
         r"Schur's lemma it is $\frac nd\,\mathrm{tr}(A)\,I$; take $A=E_{jl}$."),
    node("thm:config6", "theorem", "Single-irrep configurations, item (6): the symmetry orbit",
         L(GN, "rotAct inner_rotAct sum_activeSet_margin_rotAct rotAct_config Hform_rotAct orbitMap "
               "orbit isCompact_orbit contDiff_orbitMap exists_config_of_mem_orbit "
               "configItems_of_mem_orbit thm_config_6 finrank_orbit_tangent"),
         r"Let $O(d)^2\times O(d)^\ell$ act by $X\mapsto R_1XR_{3,j}^\top$, $Y\mapsto R_{3,j}YR_2^\top$, "
         r"$Z\mapsto R_1ZR_2^\top$ on the $V_{[\rho]}$-coordinates of block $j$, and trivially on the "
         r"rest. The action is orthogonal, preserves $\sum_{A_S}q_k$, maps $\theta(\mathcal F)$ to "
         r"$\theta(R_1\mathcal FR_2^\top)$ with rotated bases, and satisfies "
         r"$H(L\theta)[Lx,Lx]=H(\theta)[x,x]$; items (1)--(5) hold on the whole orbit, which is "
         r"compact, the image of the group under a $C^\infty$ map, with differential of constant rank "
         r"along the group. In words: a compact group of symmetries moves the configuration through a "
         r"family of such points. The paper's statement that the orbit is an embedded submanifold is "
         r"not formalized.",
         r"The trace $\mathrm{tr}(XYZ^\top)$ is invariant, and the other terms are untouched."),
    node("ex:S3config", "proposition", r"The $S_3$ instance",
         L(GN, "rhoS3 schur_rhoS3 injective_rhoS3 chiMax_rhoS3 mu0_rhoS3 C0_rhoS3 config_eq_fam "
               "isUniformKKT_fam") +
         L(O, "S3config_chiMax S3config_kappa S3config_logit S3config_margins S3config_norm_gammaBar "
              "S3config_kkt"),
         r"For $G=S_3$ and $\rho=\mathrm{std}$: $\rho$ is faithful and satisfies "
         r"\texttt{SchurOrthogonal}, $\chi_{\max}=0$, $c_\chi=1$, $\kappa^3=1/5$, $C_0=\frac12$, "
         r"$\mu_0=1/(9\kappa)$, and $\theta(\mathcal F)$ for the pentagon frame is the pentagon family "
         r"$\Phi(p)$ (by definition). In words: the pentagon network is the single-irrep configuration "
         r"of the standard representation.",
         r"Evaluate the general formulas on the character table of $S_3$."),
    node("lem:torus", "lemma", r"The pentagon family is a torus orbit; $\mathrm{rank}\,D\Phi(p)=7$",
         L(GN, "rot torusAct torusAct_fam famD_eq_torusAct famD_injective torusTan torusTan_fam "
               "finrank_torusTan_fam continuousOn_starProjection_torusTan") +
         L(O, "famD_zero_injective finrank_range_famD_zero"),
         r"Let $L(w)$, $w\in\mathbb R^7$, be the action of item (6) restricted to the maximal torus "
         r"$SO(2)^2\times SO(2)^5$ (the identity component of $O(2)^2\times O(2)^5$), through "
         r"$w\mapsto(R(w_k))_k$. Then $L(w)\Phi(p)=\Phi(w+p)$, $D\Phi(p)=L(p)D\Phi(0)$, and $D\Phi(p)$ "
         r"is injective, of rank $7$, at every $p$. The tangent space of the torus orbit at "
         r"$\theta$, defined from $\theta$ alone, equals $\mathrm{range}\,D\Phi(p)$ at every $p$ with "
         r"$\Phi(p)=\theta$, and the orthogonal projection onto $\mathrm{span}(\theta,T_\theta)$ depends "
         r"continuously on $\theta\in\Phi(\mathbb R^7)$. In words: the pentagon family is the orbit "
         r"of one point under a seven-dimensional torus of symmetries, and its parametrization is an "
         r"immersion everywhere.",
         r"Equivariance reduces everything to $p=0$, where $D\Phi(0)$ is injective by an explicit "
         r"computation."),
    node("prop:Hgen", "proposition", "Hessian spectrum",
         L(GN, "hessOp_spectrum hessVec lagHess_eq_inner_hessVec prop_Hgen_block "
               "eigenspace_hessVec_block finrank_eigenspace_hessVec_block dangerSpace "
               "finrank_dangerSpace_config lagHess_ge_two_of_perp_danger massSpace finrank_massSpace "
               "eigenspace_neg_two_hessVec lagHess_nonneg_of_perp_neurons neg_eigvec_mem_massSpace "
               "prop_Hgen_negative neuronBlock blockRest prop_Hgen_fullBlock HgenAt hgenAt_config "
               "prop_Hgen_orbit"),
         r"Let $\rho$ be faithful and satisfy \texttt{SchurOrthogonal}, and $d\ge1$. At every point "
         r"$\theta$ of the orbit of item (6) (which is again a configuration $\theta(\mathcal F')$), "
         r"$H$ is block diagonal over the neurons and $2I$ outside $V_{[\rho]}^3$; on the block "
         r"$V_{[\rho]}^3\cong M_d(\mathbb R)^3$ of each neuron, the operator representing $H$ has "
         r"exactly the eigenvalues $-2$ (multiplicity $1$, the neuron itself), $0$ ($3(d-1)$, the "
         r"gauge directions), $4$ ($3d-1$) and $2$ ($3(d-1)^2$), and on the full $3n$-dimensional block "
         r"of each neuron the same with $2$ of multiplicity $3(d-1)^2+3(n-d^2)$. The danger space $D$ "
         r"has dimension $\ell d(3d-2)$ and $H\ge2$ on $D^\perp$. On $\theta^\perp$: the mass transfers "
         r"$\sum_i\xi_i\theta_i$, $\sum_i\xi_i=0$, form a space $M$ of dimension $\ell d-1$ on which "
         r"$H=-2$; every $h\perp\theta$ splits orthogonally as $h=x+h'$ with $x\in M$, "
         r"$h'\perp\theta_i$ for all $i$, and $h^\top Hh=-2\|x\|^2+h'^\top Hh'$, $h'^\top Hh'\ge0$; "
         r"$H\ge0$ on $\theta^\perp\cap M^\perp$; every subspace of $\theta^\perp$ on which $H$ is "
         r"negative definite has dimension at most $\ell d-1$; and every eigenvector in $\theta^\perp$ "
         r"with a negative eigenvalue has eigenvalue $-2$ and lies in $M$. In words: neuron by neuron, "
         r"one negative direction, a kernel of rotations, and at least $2$ elsewhere; on $\theta^\perp$ "
         r"the only negative eigenvalue is $-2$, with the mass transfers as eigenspace. (A vector "
         r"$h\perp\theta$ with $h^\top Hh<0$ need not be a mass transfer, but its mass-transfer "
         r"component is nonzero.)",
         r"The Hessian of $\mathrm{tr}(XYZ^\top)$ at a rank-one triple is $h$ times the adjacency "
         r"matrix of a triangle, $3(d-1)$ edges and isolated vertices."),
    node("prop:Hgen-S3", "proposition", r"Hessian spectrum for $S_3$",
         L(GN, "prop_Hgen_S3"),
         r"At every point $\Phi(p)$ of the pentagon family ($\mu_0=1/(9\kappa)$, the $108$ active "
         r"triples), on each of the ten $18$-dimensional neuron blocks the operator representing $H$ "
         r"has eigenvalues $-2$ ($\times1$), $0$ ($\times3$), $2$ ($\times9$) and $4$ ($\times5$) and no "
         r"others; the $6$-dimensional part of the block outside $V_{\mathrm{std}}^3$ (the trivial and "
         r"sign coordinates) lies in the $2$-eigenspace; and the danger space has dimension $40$. In "
         r"words: Proposition~\ref{prop:Hgen} for $d=2$, $n=6$, $\ell=5$. The split of the normal "
         r"space $N_{\theta_\star}$ into $E_{-2}$ (dimension $9$), $E_0$ (dimension $23$) and the rest "
         r"($140$, paper \S8.2) is not stated in Lean.",
         r"Instantiate Proposition~\ref{prop:Hgen} at the $S_3$ data (Proposition~\ref{ex:S3config})."),
    node("prop:nuclear", "proposition", "Nuclear decompositions",
         L(NUC, "prop_nuclear prop_nuclear_lagrangian nuclearNorm_matMul isDualCertificate_matMul "
                "frame_isNuclearDecomp") +
         L(GN, "dangerAt_eq_sup prop_nuclear_lagrangian_orthRep prop_nuclear_pentagon "
               "prop_nuclear_lagrangian_S3"),
         r"For a balanced rank-one frame of size $\ell>0$ and orthonormal bases, "
         r"$\sum_{j,s}(p_jq_{j,s}^\top)\otimes(q_{j,s}r_j^\top)\otimes(p_jr_j^\top)="
         r"\frac{\ell}{d^2}\mathsf M_d$, a nuclear decomposition of the matrix-multiplication tensor, "
         r"with $\|\mathsf M_d\|_*=d^3$ (proved, not cited); $\langle\mathsf M_d,\cdot\rangle$ is a dual "
         r"certificate, and the danger space of each neuron is the scaling plus the tangent space of "
         r"the norming set. For $\rho$ satisfying \texttt{SchurOrthogonal}, the per-neuron Lagrangian "
         r"is a multiple of $\langle\mathsf M_d,\cdot\rangle$. In words: the single-irrep "
         r"configurations are optimal ways of writing matrix multiplication as a sum of rank-one "
         r"tensors, and the Lagrangian is the dual certificate.",
         r"Pair with $X\otimes Y\otimes Z$ and use tightness; a unit triple attains "
         r"$\mathrm{tr}(XYZ^\top)=1$ only for aligned rank-one factors."),
    node("def:soschyp", "definition", "The second-order hypothesis, set form",
         L(GN, "OrthonormalBases rotOrbit SOSCHyp SOSCHypOrbit"),
         r"\texttt{SOSCHyp} for $(\rho,\kappa,e,\mathcal M,T)$ says: $\mathcal M$ is compact and "
         r"nonempty; every point of $\mathcal M$ is a configuration $\theta(\mathcal F)$ with the "
         r"common $\kappa$ and the fixed neuron enumeration $e$; every $v\in T_\theta$ is the velocity "
         r"of a curve in $\mathcal M$ through $\theta$; the orthogonal projection onto "
         r"$\mathrm{span}(\theta,T_\theta)$ is continuous on $\mathcal M$; and the pointwise "
         r"second-order condition holds with $T_\theta$. In words: the paper's Hypothesis 9.6 without "
         r"the embedded-submanifold property, with tangent vectors as velocities of curves, continuous "
         r"projections and one neuron enumeration. \texttt{SOSCHypOrbit} replaces ``nonempty'' by "
         r"``contains the orbit of item (6) through one of its points''."),
    node("cor:condtrap", "corollary", "Conditional trap",
         L(GN, "SOSCHypOrbit.toSOSCHyp configNorm width_eq exists_trapSet_of_weight exists_trapSet "
               "cor_condtrap"),
         r"Let $\rho$ be faithful and satisfy \texttt{SchurOrthogonal}, $d\ge2$, "
         r"$\kappa^3=d^2/(2\ell(d-\chi_{\max}))$, and assume \texttt{SOSCHyp}. Then, with "
         r"$R=\sqrt{3n\ell\kappa^2}$ and $n_0=\ell d$: $\bar\gamma$ has a strict local maximum modulo "
         r"$R^{-1}\mathcal M$; for every $T\in\mathcal R(G)\setminus\{[\rho]\}$, margin barriers and the "
         r"selection-law bound hold at every width $m\ge n_0$, $\tau\ne0$ and $\varepsilon>0$; and if "
         r"$\mathcal R(G)\ne\{[\rho]\}$, $\mathcal R(G)$ is not selected deterministically at any "
         r"$(m,\tau)$ with $m\ge n_0$, $\tau\ne0$. The orbit form \texttt{SOSCHypOrbit} implies "
         r"\texttt{SOSCHyp}. In words: one second-order condition on a compact set of single-irrep "
         r"configurations gives a trap for every other class.",
         r"Theorem~\ref{thm:config} gives (T1)--(T4), Corollary~\ref{cor:qual} gives (T5), and "
         r"Theorem~\ref{thm:trapset} does the rest."),
    node("thm:condtrap-S3", "theorem", r"The second-order hypothesis holds for $S_3$",
         L(GN, "soscHyp_S3_of_S3SOSCN soscHyp_S3_of_SOSCert cor_condtrap_S3_of_SOSCert"),
         r"If $\texttt{SOSCert}\,Y\,\varepsilon_0\,\eta\,\delta$ holds, then \texttt{SOSCHyp} holds for "
         r"$S_3$, $\rho=\mathrm{std}$, $\mathcal M=\Phi(\mathbb R^7)$ and $T_\theta$ the tangent space "
         r"of the torus orbit, and the conditional trap holds for $S_3$ at every width $m\ge10$, with "
         r"the sign class as the class other than $[\mathrm{std}]$. In words: for $S_3$ the hypothesis "
         r"of the conditional trap follows from the main theorem's single hypothesis.",
         r"The pointwise condition is the normal-space bound \texttt{S3SOSCN}: if $Jx=0$ then "
         r"$\Gamma x=0$, so $H(x,x)=Q(x)>0$; the other clauses are Lemma~\ref{lem:torus}."),
    node("prop:orbit-fails", "proposition", r"The orbit form of the hypothesis fails for $S_3$",
         L(GN, "reflInv reflInv_config reflInv_fam reflArr oneArr reflInv_refl not_orbit_sub_S3 "
               "not_soscHypOrbit_S3"),
         r"No point of $\Phi(\mathbb R^7)$ has its full $O(2)^2\times O(2)^5$-orbit inside "
         r"$\Phi(\mathbb R^7)$, so \texttt{SOSCHypOrbit} fails for $\mathcal M=\Phi(\mathbb R^7)$, for "
         r"every choice of tangent spaces. In words: the torus orbit certified by \texttt{SOSCert} is "
         r"not a whole orbit of the group of item (6), which is why the hypothesis asks only for a "
         r"nonempty set.",
         r"The invariant $I=(Z_0Z_1^\top)_{01}-(Z_0Z_1^\top)_{10}$ equals "
         r"$\kappa^2\cos(3\pi/5)\sin(\pi/5)\ne0$ on all of $\Phi(\mathbb R^7)$, and the reflection "
         r"$\mathrm{diag}(1,-1)$ in the first factor reverses its sign."),
    node("prop:alias", "proposition", "Aliasing, for every group (basic model)",
         L(GN, "relabelG twistG relT_mem_activeSet relabelG_eq_rotAct_twistG inner_twistG "
               "twistG_of_isRhoParam transportedK transportedGram prop_alias prop_alias_gram "
               "familyTangent familyTangent_subset isRhoParam_fderiv twistG_fix_span_familyTangent "
               "twistG_fix_span_fderiv"),
         r"Let $\rho$ satisfy \texttt{SchurOrthogonal} (in place of the paper's ``faithful of real "
         r"type''), $S$ be a union of conjugacy classes, and $\theta_0$ any parameter with all "
         r"components in $V_{[\rho]}$, with family $\Phi(R)=L(R)\theta_0$. For $g,h\in G$, the "
         r"relabelling $a\mapsto g^{-1}a$, $b\mapsto bh$, $c\mapsto g^{-1}ch$ permutes $A_S$, agrees with "
         r"$L(\rho(g),\rho(h))$ on the $V_{[\rho]}$-coordinates, and the transported forms satisfy "
         r"$\tilde K_C(\rho(g)R_1,\rho(h)R_2)[Pv,Pw]=\tilde K_C(R_1,R_2)[v,w]$ for an orthogonal $P$ "
         r"that fixes $V_{[\rho]}^3$; likewise for $\tilde\Gamma$. The tangent vectors of the family "
         r"lie in $V_{[\rho]}^3$, so $P$ fixes $\mathrm{span}(x,T_x)$ at every point $x$ of the family, "
         r"with $T_x$ the velocities of curves in the family through $x$, or the range of the "
         r"derivative of any differentiable parametrization; at the base point this is the paper's "
         r"clause ``fixing $\mathrm{span}(x_0,T_0)$''. In words: relabelling the data by a "
         r"group element rotates the frame and conjugates the transported operator.",
         r"Relabelling permutes the active set, and acts on each isotypic component by the "
         r"corresponding representation."),
    node("prop:alias-S3", "proposition", r"Aliasing for $S_3$: periodicity and Fourier support",
         L(GN, "twistG_rhoS3_of_sgn prop_alias_S3_basic twistG_fix_span_famD transportedK_S3_periodic_left "
               "transportedK_S3_periodic_right transportedGram_S3_periodic_left "
               "transportedGram_S3_periodic_right") +
         L(AL, "Kfam_add_left Kfam_add_right GamMat_add_left GamMat_add_right cfMat_GamMat_eq_zero "
               "cfMat_Kfam_eq_zero Kfam_eq_sum_freq36 GamMat_eq_sum_freq36"),
         r"For $S_3$, the twist fixes $\mathrm{span}(\Phi(p),\mathrm{range}\,D\Phi(p))$ at every $p$. "
         r"For a $3$-cycle $r$, $P_r=I$, so the transported operator and Gram matrix are "
         r"$2\pi/3$-periodic in $\alpha$ and in $\beta$, in the basic model and in the extended pair "
         r"model; in the extended model the Fourier coefficients of $\tilde\Gamma$ and of "
         r"\texttt{Kfam} vanish outside $(3\mathbb Z)^2$, so only frequencies in "
         r"$\{0,\pm3,\pm6\}^2$ occur. In words: the $3$-cycles rotate the frame by $2\pi/3$ and act "
         r"trivially elsewhere. (The Fourier statement is formalized in the extended model only.)",
         r"Periodicity of a trigonometric polynomial of degree at most $6$ forces the vanishing of the "
         r"other coefficients."),
    node("obs:strata-symmetry", "proposition", r"The shift $t_j\mapsto t_j+\pi/2$ is a symmetry",
         L(O, "nsym nsymL inner_nsym logit_nsym margin_nsym Hform_nsym Gform_nsym Qform_nsym pairSym "
              "shiftT fam_add_pi_div_two famD_add_pi_div_two obs_strata_symmetry"),
         r"For each pair $j$ of the pentagon family, let $S_j$ swap the two neurons of the pair and "
         r"apply $(u,v,w)\mapsto(-u,-v,w)$ to one of them. Then $\Phi(p+\frac\pi2e_{t_j})=S_j\Phi(p)$ and "
         r"$D\Phi(p+\frac\pi2e_{t_j})=S_j\,D\Phi(p)$ for every $p$; $S_j$ is orthogonal; and it leaves "
         r"the network, every margin, and the forms $H$, $\Gamma$ and $K_C$ unchanged, at every "
         r"parameter and for every active set. In words: the exact argument inside the paper's "
         r"numerical observation on strata (appendix of numerical observations): shifting one hidden "
         r"angle by $\pi/2$ moves along the family by a symmetry of the whole problem. The observation "
         r"itself (ranks and second-order constants on the strata) is numerical evidence and is not "
         r"in Lean.",
         r"The hidden basis $\{e(t_j),e(t_j+\pi/2)\}$ becomes $\{e(t_j+\pi/2),-e(t_j)\}$; a sign change "
         r"of $(u,v)$ does not change $(u(a)+v(b))^2w(c)$."),
    node("prop:nogo", "proposition", "No-go for invariant penalties",
         L(NG, "Var InvariantPenalty Wsub nogo nogo_certificate"),
         r"Let $P\ge0$ be $C^2$ on an open neighbourhood $U$ of $\Phi(\mathbb T^7)$, with $P=0$ on the "
         r"family, $P\circ L_p=P$ wherever $\theta$ and $L_p\theta$ lie in $U$, and "
         r"$P\le c\,\mathrm{Var}$. Then $\ker\nabla^2P(\theta_\star)\supseteq\sum_pL_p^{-1}\ker\Gamma(p)$, so "
         r"a certificate of the form $H+\nabla^2P(\theta_\star)\succ0$ on $N$ needs $H\succ0$ on that "
         r"subspace. In words: an invariant penalty cannot replace the $p$-dependent constraints.",
         r"Comparing second-order expansions, $0\preceq\nabla^2P\preceq2c\,\Gamma$ on the family; then "
         r"transport by invariance."),
    node("prop:Dn", "proposition", r"No aliasing for $D_n$, $n\ge7$",
         L(GE, "gramBlock_const noAliasing_Dn noAliasing_Dn_pentagon injective_rhoD_one "
               "noAliasing_D7 noAliasing_Dn_one"),
         r"Let $G=D_n$, $n\ge7$, $\rho=\rho_k$ faithful, and $S$ any union of conjugacy classes. In "
         r"the extended pair model, the $V_{[\rho]}$-block of the transported Gram matrix does not "
         r"depend on the frame angles, for every base point in $V_{[\rho]}$. The representation "
         r"$\rho_1$ is faithful for every $n$, so the statement holds unconditionally for $\rho_1$. In "
         r"words: for dihedral groups of order at least $14$ the aliasing that forced the two-angle "
         r"certificate for $S_3$ disappears from the block of the chosen representation.",
         r"A rotation by $2\pi/n$ in $\rho(G)$ makes the block $2\pi/n$-periodic, and its degree is at "
         r"most $6<n$."),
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
