# Theorem 1 of Deng–Hani–Ma in Lean

A Lean 4 and Mathlib formalization of Theorem 1 of Yu Deng, Zaher Hani and
Xiao Ma, *Long time derivation of the Boltzmann equation from hard sphere
dynamics* ([arXiv:2408.07818](https://arxiv.org/abs/2408.07818)). The theorem
derives Boltzmann's kinetic equation from the hard-sphere system in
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

All references to sections, equations and pages are to the authors' revised
version of December 2026, which they are posting as the next arXiv version of
arXiv:2408.07818. Theorem 1 and equations (1.1)–(1.18) and (1.34) carry the
same numbers in arXiv:2408.07818v3.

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
  enters through an argument `R : OriginalHardSphereRegularityInput`, a
  structure recording Proposition 1.2 for all $d$, $N$ and $\varepsilon$: a
  closed Lebesgue-null exceptional set $Z \subseteq D_N$ and a family of
  measure-preserving measurable bijections of $D_N \setminus Z$ with the
  semigroup property, whose trajectories are the unique hard-sphere
  trajectories of Definition 1.1 from each starting point, without
  simultaneous collisions and with boundedly many collisions. The theorem holds
  for every such `R`, with the same $\varepsilon_0$.
- `Boltzmann.Main.theoremOneClassicalWithGlobalRegularity d` states that such
  an `R` exists and that, for $d \ge 2$, the conclusion holds for some
  $\theta > 0$, which is Theorem 1 as printed. The existence part is
  Proposition 1.2 itself, proved in the library from Alexander's argument and
  the Burago–Ferleger–Kononenko collision bound
  (`Boltzmann.HardSphere.alexanderOriginalHardSphereRegularityInput`). It shows
  that the first theorem is not vacuous.

Every definition used by these statements is reproduced in
[`Challenge.lean`](Challenge.lean), with a docstring giving its meaning and
the equation of the paper it encodes; the module documentation there lists
the conventions.

## Differences from the paper

[`formalization.yaml`](formalization.yaml) (`fidelity.divergences`) lists them
in full. In short:

- The solution class is the one stated in the revised Theorem 1 (classical
  along characteristics, one-sided at the end points); the Lean statement
  also asks that each $f(t)$ be measurable and finite. It does not assume the
  continuity $(f, \nabla_x f) \in C^0_{t,x,v}$ of the revised Theorem 1, only
  that $f_0$ be finite and differentiable in $x$ and satisfy (1.17). Every
  solution admitted by the paper satisfies the Lean hypotheses, so the formal
  theorem implies the paper's.
- Densities take values in $[0, \infty]$; the $L^1$ distance is computed with
  truncated subtraction, which agrees with $\lvert a - b\rvert$ where both
  values are finite, and the conclusion adds that both densities are finite
  almost everywhere.
- The flow is an argument `R` as described above, and the threshold
  $\varepsilon_0$ is stated explicitly, for every $T \ge 0$ (including
  $T = 0$) and $1 \le s \le \lvert\log\varepsilon\rvert$.
- Three arguments of the source are completed differently in the proof (the
  count in the proof of Proposition 12.17, the function condition of
  Remark 8.15, and the short times $t \le t_{\mathrm{loc}}$ of footnote 5).
  They were reported to the authors, whose revision incorporates the
  corrections. They change the proof, not the statement.

No other assumption is made: the theorem uses no hypothesis beyond its
statement, no `sorry`, and only Lean's axioms `propext`, `Quot.sound` and
`Classical.choice`.

## Sources and earlier work

The formalization follows the paper's proof. It also proves the two results
the paper cites for the hard-sphere flow: Proposition 1.2 (R. K. Alexander,
*The infinite hard sphere system*, Ph.D. thesis, Berkeley 1975), by the
collision-by-collision argument of Appendix A of the paper, and the uniform
bound on the number of collisions (D. Burago, S. Ferleger, A. Kononenko,
*Ann. of Math.* 147 (1998)), in the form the proof needs.

We know of no earlier formalization of a derivation of the Boltzmann equation
from particle dynamics, but we have not made a systematic search, so the
novelty of the formalization is not established.

## How it was made

The Lean code was written by AI agents: Claude models (Anthropic) through
Claude Code, OpenAI models through the Codex CLI, and Kimi K3 as a
coordinating agent, working in parallel on separate parts of the dependency
graph between August and November 2026. A human set the goal (Theorem 1 as
printed, with the source's objects, quantifiers and constants), the rules (no
assumption in place of a result, only the standard axioms, statement audits
before acceptance) and the priorities, and decided disputed points. The
statement declarations were audited against the paper by several AI models,
including Gemini 4 Neon. No human mathematician has reviewed the proofs; the
guarantee is Lean's kernel, through Comparator. Corrections of the source
found during the formalization were sent to the authors, who incorporated
them into their revision.

The development was written for Lean v4.32.1 and ported to Lean v4.35.0, the
module system and Mathlib v4.35.0 for Palomar. The port sets a few
compatibility options for the whole package in [`lakefile.toml`](lakefile.toml);
[`tools/palomar/COMPAT_OPTIONS.md`](tools/palomar/COMPAT_OPTIONS.md) explains
each one. They affect elaboration only; every proof is still checked by the
kernel.

## Verifying

Requirements: [`elan`](https://lean-lang.org/install/) (it installs Lean
v4.35.0 from [`lean-toolchain`](lean-toolchain)) and Git. Comparator also
needs Linux with [`bwrap`](https://github.com/containers/bubblewrap).

```sh
lake exe cache get              # prebuilt Mathlib v4.35.0
lake build                      # the development, Challenge and Solution
./scripts/verify-comparator.sh  # Comparator, as Palomar runs it
```

`lake build` compiles the 7,474 modules of the development; this took about
NN hours on 5 parallel jobs (about NN CPU-hours). Compiling `Challenge.lean`
alone needs only Mathlib. [`scripts/verify-comparator.sh`](scripts/verify-comparator.sh)
is Palomar's template script: it runs the toolchain's `lake comparator`, which
checks that `Solution` proves the statements of `Challenge` with only the
permitted axioms, and replays the proofs in Lean's kernel and in the
independent kernels NanoDa and con-ron. The run recorded for this commit is
described in [`tools/palomar/VERIFICATION.md`](tools/palomar/VERIFICATION.md).

## License

Apache License 2.0, see [`LICENSE`](LICENSE). The paper and the cited sources
keep their own licences.
