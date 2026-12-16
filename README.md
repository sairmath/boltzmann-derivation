# Long time derivation of the Boltzmann equation from hard sphere dynamics

**[Paper](https://arxiv.org/abs/2408.07818v4)** ·
**[GitHub](https://github.com/sairmath/boltzmann-derivation)** ·
**[Blueprint](https://sairmath.github.io/boltzmann-derivation/blueprint/)** ·
**[Dependency graph](https://sairmath.github.io/boltzmann-derivation/blueprint/dep_graph_document.html)**

25 blueprint nodes · 34 cited declarations · 7,474 Lean modules · 1,695,384 lines of Lean

A Lean 4 and Mathlib formalization of Theorem 1 of Yu Deng, Zaher Hani and
Xiao Ma, *Long time derivation of the Boltzmann equation from hard sphere
dynamics* ([arXiv:2408.07818](https://arxiv.org/abs/2408.07818)). The theorem
derives the Boltzmann equation from the hard-sphere system in
$\mathbb{R}^d$, $d \ge 2$, on every time interval on which a solution of the
Boltzmann equation with a Maxwellian bound exists. It extends Lanford's
short-time theorem to arbitrarily long times and is a central result of
kinetic theory and mathematical physics, part of the program of Hilbert's
sixth problem.

The repository is laid out for [Palomar](https://palomar-registry.org/):

| File | Content |
|---|---|
| [`Challenge.lean`](Challenge.lean) | the statement: every definition it uses, copied verbatim from the development, and the two compared theorems with `sorry` |
| [`Solution.lean`](Solution.lean) | imports the proofs |
| [`comparator.json`](comparator.json) | the two compared theorems and the permitted axioms |
| [`formalization.yaml`](formalization.yaml) | sources, scope, divergences, authorship, automation and review |
| [`Boltzmann/`](Boltzmann) | the proof development (7,474 modules, about 1.7 million lines) |
| [`LICENSE`](LICENSE) | Apache License 2.0 |

References to sections and equations, here, in `formalization.yaml` and in
`Challenge.lean`, are to
[arXiv:2408.07818v4](https://arxiv.org/abs/2408.07818v4) (14 December 2026),
the authors' revised version. Comments in the development under `Boltzmann/`
cite arXiv:2408.07818v3, the version current when they were written; Theorem 1
and equations (1.1)–(1.18) and (1.34) have the same numbers there, but page
numbers differ.

## The result

Fix $d \ge 2$, $T \ge 0$, $\beta > 0$, $A \ge 0$ and $B_0 \ge 0$, and set
$\theta = 3^{-(d+8)}/2$, the exponent $\theta_0/2$ of (1.34). There is
$\varepsilon_0 > 0$, depending only on $(d, T, \beta, A, B_0)$, with the
following property.

Let $f_0 \ge 0$ be a probability density on $\mathbb{R}^d \times \mathbb{R}^d$,
finite and differentiable in $x$, with
$\lVert f_0\rVert_{\mathrm{Bol}_{2\beta}} + \lVert \nabla_x f_0\rVert_{\mathrm{Bol}_{2\beta}} \le B_0$
(1.17), where $\mathrm{Bol}_\beta$ is the norm (1.15). Let $f$ solve the
Boltzmann equation (1.13) on $[0, T]$ with $f(0) = f_0$, classically along
characteristics, with each $f(t)$ measurable and finite and
$\lVert e^{2\beta\lvert v\rvert^2} f(t)\rVert_{L^\infty} \le A$ for
$t \in [0, T]$ (1.16). Start hard spheres of diameter $\varepsilon$, with
$0 < \varepsilon \le \varepsilon_0$, from the grand-canonical ensemble
(1.6)–(1.8) built from $f_0$ in the Boltzmann–Grad scaling, and let them evolve
by the hard-sphere flow (Definition 1.1, Proposition 1.2). Then for every
$t \in [0, T]$ and every $s \in \mathbb{N}$ with $1 \le s \le \lvert\log\varepsilon\rvert$,
the rescaled $s$-particle correlation function $f_s(t)$ of (1.11) satisfies

$$
\Bigl\lVert f_s(t) - \prod_{j=1}^s f(t, z_j)\, \mathbf{1}_{D_s}\Bigr\rVert_{L^1(\mathbb{R}^{2ds})} \le \varepsilon^{\theta},
$$

where $D_s$ is the set of non-overlapping configurations; moreover both
$f_s(t)$ and $f(t)^{\otimes s}\mathbf{1}_{D_s}$ are finite almost everywhere.

## The compared theorems

[`comparator.json`](comparator.json) selects two theorems.

- `Boltzmann.Main.theoremOneClassicalExplicitRate d : TheoremOneClassicalExplicitRateStatement d`
  is the statement above, for every dimension $d \ge 2$. The hard-sphere flow
  enters as an argument `R : OriginalHardSphereRegularityInput`, a structure
  recording a strengthened form of Proposition 1.2 for all $d$, $N$ and
  $\varepsilon$: a closed Lebesgue-null exceptional set $Z \subseteq D_N$
  (the proposition asks for a Borel null set) and a family of
  measure-preserving measurable bijections of $D_N \setminus Z$ with the
  semigroup property, whose trajectories are the unique hard-sphere
  trajectories of Definition 1.1 from each starting point, without
  simultaneous collisions and with at most $B(d, N)$ collisions, for some bound
  $B(d, N)$ that does not depend on $\varepsilon$. The theorem holds for every
  such `R`, with the same $\varepsilon_0$, and the evolved densities do not
  depend on `R` up to null sets
  (`Boltzmann.Statistical.originalEvolvedSectorDensity_certificate_independent`).
- `Boltzmann.Main.theoremOneClassicalWithGlobalRegularity d` states that such
  an `R` exists and that, for $d \ge 2$, the conclusion holds for some
  $\theta > 0$, which is Theorem 1 as printed. The existence part is the strengthened
  Proposition 1.2, proved in the library from Alexander's argument and the
  Burago–Ferleger–Kononenko collision bound
  $B(d, N) = (32 N^{3/2})^{N^2}$
  (`Boltzmann.HardSphere.alexanderOriginalHardSphereRegularityInput`). It shows
  that the first theorem is not vacuous.

[`Challenge.lean`](Challenge.lean) reproduces every definition these
statements use, each with a docstring giving its meaning and, where there is
one, the definition or equation of the paper it encodes; its module
documentation lists the conventions.

## Differences from the paper

[`formalization.yaml`](formalization.yaml) lists them in full in
`fidelity.divergences`, and what is not formalized in `status.scope`.

- The solution class is that of the revised Theorem 1 (classical along
  characteristics, one-sided at the end points), and the Lean statement also
  asks that each $f(t)$ be measurable and finite. It does not assume the
  continuity $(f, \nabla_x f) \in C^0_{t,x,v}$ of the revised Theorem 1, only
  that $f_0$ be finite and differentiable in $x$ and satisfy (1.17). Every
  solution admitted by the paper satisfies the Lean hypotheses, so the formal
  theorem implies the paper's.
- Densities take values in $[0, \infty]$; the $L^1$ distance uses truncated
  subtraction, which agrees with $\lvert a - b\rvert$ where both values are
  finite, and the conclusion adds that both densities are finite almost
  everywhere.
- The flow is an argument `R` satisfying the strengthened Proposition 1.2
  above.
- "$\varepsilon$ small enough" is stated as the existence of
  $\varepsilon_0 > 0$ for every $T \ge 0$, and "$s \le \lvert\log\varepsilon\rvert$"
  as $1 \le s \le \lvert\log\varepsilon\rvert$. For $T = 0$ the derivative
  condition on the interval $\{0\}$ is empty and the conclusion concerns
  $t = 0$ only. The case $s = 0$, if $\mathbb{N}$ is read to contain $0$, is
  trivial: both densities equal $1$ because the ensemble is normalized, so the
  $L^1$ error is $0$.
- The Boltzmann–Grad scaling enters through the activity
  $\varepsilon^{-(d-1)}$ of (1.7)–(1.8), as in the paper; the consequence
  (1.12) for the expected number of particles is not a separate formal
  statement.
- Three arguments of arXiv:2408.07818v3 are completed in the proof: the count
  in the proof of Proposition 12.17, the function condition of Remark 8.15,
  and the short times $t \le t_{\mathrm{loc}}$ of footnote 5. They were
  reported to the authors; version 4 adds the count and, for
  $t < t_{\mathrm{fin}}$, layers of length $t/L$, and refers the function
  condition to Section 9. They change the proof, not the statement.

The theorem uses no hypothesis beyond its statement, no `sorry`, and only
Lean's axioms `propext`, `Quot.sound` and `Classical.choice`.

## Proof outline

The proof follows the paper. The correlation functions are expanded by the
cumulant formula of Proposition 3.26 (Sections 3–5), and Theorem 1 follows,
as in Section 6, from Proposition 6.1 (the approximation of $f^A$ by the
Boltzmann solution, Section 14), Proposition 6.2 (the estimates (6.3) of the
$E^H$ terms and (6.4) of the first error $\mathrm{Err}_1$, Sections 7–13,
including the cutting algorithm) and Proposition 6.3 (the error term,
Section 15). The development proves these propositions in the form the proof
of Theorem 1 uses; the final assembly is
[`Boltzmann/Main/TheoremOneClassicalHolds.lean`](Boltzmann/Main/TheoremOneClassicalHolds.lean)
and the modules it imports. Two steps differ in form from the paper:

- The Lean statement does not assume that $f$ is continuous, so the proof
  replaces the given solution by a representative $q$ that solves the same
  problem with the same initial datum, satisfies the bounds the estimates
  need, and agrees with $f(t)$ almost everywhere; the estimate is proved for
  $q$ and transferred to $f$
  ([`Boltzmann/Main/BlueprintActualCoveredTheoremOneFromNamedProducers.lean`](Boltzmann/Main/BlueprintActualCoveredTheoremOneFromNamedProducers.lean)).
- The time $t = 0$ is treated separately. For $0 < t \le T$ the number $L$
  of time layers is fixed, so the layers have length $t/L$, and the estimates
  of Propositions 6.2 and 6.3 are proved with a fixed width
  $\tau_{\max} \ge T/L$ in place of the layer length, chosen before $L$; the
  thresholds then do not depend on $t$ (compare footnote 5 of the paper).

## Sources and earlier work

The formalization also proves the two results the paper cites for the
hard-sphere flow: Proposition 1.2 (R. K. Alexander, *The infinite hard sphere
system*, Ph.D. thesis, Berkeley 1975), by the collision-by-collision argument
of Appendix A of the paper, and the uniform bound on the number of collisions
(D. Burago, S. Ferleger, A. Kononenko, *Ann. of Math.* 147 (1998)), in the
form the proof needs. These proofs follow two LaTeX notes by Yu Deng, one on
the existence of the dynamics and one proving the BFK bound, cited in the
development's comments as `latex/Alexander.tex` and `latex/BFK.tex`. The notes
are not part of this package; they are in the
[`latex/`](https://github.com/sairmath/boltzmann-derivation/tree/dfad297aad9fe5967039ff2c01661302a7910cd7/latex)
directory of the project's main repository. The strict form of Lemma 2 of the
BFK note is false as stated; the development proves a counterexample
(`Boltzmann/HardSphere/BFKBoundaryStrictnessCounterexample.lean`) and uses a
corrected form.

We know of no earlier formalization of a derivation of the Boltzmann equation
from particle dynamics, but we have not searched systematically, so its
novelty is not established.

## How it was made

The Lean code was written by AI agents working in parallel on separate parts
of the dependency graph between August and November 2026: Claude models
(Anthropic) through Claude Code, OpenAI models through the Codex CLI, and
Kimi K3 as a coordinating agent. A human set the goal (Theorem 1 as printed,
with the source's objects, quantifiers and constants), the rules (no
assumption in place of a result, only the standard axioms, statement audits
before acceptance) and the priorities, and decided disputed points. Several AI
models, including Gemini 4 Neon, audited the statement declarations against
the paper. No human mathematician has reviewed the proofs; the guarantee is
Lean's kernel, through Comparator. Corrections of the source found during the
formalization were sent to the authors, who took them into account in
version 4 of the paper.

The development was written for Lean v4.32.1 and ported to Lean v4.35.0, the
module system and Mathlib v4.35.0 for Palomar. The port sets a few
package-wide compatibility options in [`lakefile.toml`](lakefile.toml), each
explained in [`tools/palomar/COMPAT_OPTIONS.md`](tools/palomar/COMPAT_OPTIONS.md);
they affect elaboration, linting and name visibility, not what the kernel
checks.

## Verifying

You need [`elan`](https://lean-lang.org/install/) (it installs Lean
v4.35.0 from [`lean-toolchain`](lean-toolchain)) and Git. The Comparator
script also needs Python 3 and Linux with
[`bwrap`](https://github.com/containers/bubblewrap).

```sh
lake exe cache get              # prebuilt Mathlib v4.35.0
lake build                      # the development, Challenge and Solution
./scripts/verify-comparator.sh  # Palomar's template Comparator check
```

`lake build` compiles the 7,474 modules of the development, the umbrella
module `Boltzmann`, `Challenge` and `Solution`. A clean build with 5 parallel
jobs on an Apple M5 is estimated at about 4 hours, from the per-module build
times measured during the port, whose incremental build passes used about 20
CPU-hours in total, failed attempts included. Compiling `Challenge.lean` alone
needs only Mathlib.

[`scripts/verify-comparator.sh`](scripts/verify-comparator.sh) is Palomar's
template script. It runs the toolchain's `lake comparator`, which checks that
`Solution` proves the statements of `Challenge` with only the permitted
axioms, and replays the proofs in Lean's kernel and in the independent kernels
NanoDa and con-ron. Palomar's own verification compiles the Challenge
separately, makes the exports itself, runs con-ron (or con-leche) from a
separately pinned checker release as the mandatory second kernel, and treats
NanoDa as advisory. The local runs on this commit are recorded in
[`tools/palomar/VERIFICATION.md`](tools/palomar/VERIFICATION.md).

## License

Apache License 2.0, see [`LICENSE`](LICENSE). The paper and the cited sources
keep their own licences.
