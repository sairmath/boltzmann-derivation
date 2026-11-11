# Design: scope, architecture and trust policy

## 1. Scope

**Target.** Theorem 1 of Deng–Hani–Ma, *Long time derivation of the Boltzmann
equation from hard sphere dynamics*, arXiv:2408.07818v3 (192 pp.), in
$\mathbb{R}^d$ for every $d \ge 2$, at the explicit rate
$\theta = 3^{-(d+8)}/2$ of (1.34), with the constants
$t_{\mathrm{fin}}, \beta, A, B_0$ fixed and the grand canonical ensemble in the
Boltzmann–Grad scaling. [PAPER_VERSION](PAPER_VERSION.md) records the locked
version of the paper.

**Also proved.** The two results the paper cites for Proposition 1.2: the
existence of the hard-sphere flow outside a closed null set (Alexander), for
every $d \ge 2$, and the collision bound of Burago, Ferleger and Kononenko
with the explicit constant $(32 N^{3/2})^{N^2}$.

**Not claimed.**

- The extensions of Remark 1.5(2)–(4): a final time or a collision rate that
  grows as $\varepsilon \to 0$, the range $s \le \varepsilon^{-\kappa}$, the
  canonical ensemble.
- An equivalence between the solution class of the statement (below) and
  other notions of solution of the Boltzmann equation.
- Results the proof of Theorem 1 does not use: the smoothness of the flow in
  Proposition 1.2(3), the bound on $f^{A,\mathrm{err}}$ in (3.16), equality in
  (5.88) and (5.92), the general Proposition A.1, the printed coefficient of
  (3.20) and of (15.2), and the general form of Proposition 13.13.
  [PAPER_REVISIONS](PAPER_REVISIONS.md) says which weaker form the proof uses in each
  case.
- Section 11 of the paper is a heuristic discussion of simplified models; the
  library has proofs for the toy models, but they are not part of the proof
  of Theorem 1.

## 2. The statement

The statement is
[`Boltzmann/Main/TheoremOneClassicalStatement.lean`](../Boltzmann/Main/TheoremOneClassicalStatement.lean);
[`Verify.lean`](../Verify.lean) restates it with every quantifier unfolded.
Its ingredients:

- **Initial datum.** A measurable $[0,\infty]$-valued density $f_0$ on
  $\mathbb{R}^{2d}$ of integral one
  (`Boltzmann.Statistical.OneParticleProbabilityDensity`), finite everywhere
  and differentiable in $x$ at every point, with
  $\lVert f_0\rVert_{\mathrm{Bol}^{2\beta}} + \lVert\nabla_x f_0\rVert_{\mathrm{Bol}^{2\beta}} \le B_0$
  (`Boltzmann.Statistical.TheoremOneClassicalInitialRegularity`). The norm
  (1.15) is the lattice sum of suprema over balls of radius $\sqrt{d}$
  (`Boltzmann.Kinetic.bolNorm`).
- **Solution.** A solution on $[0, T]$ that is classical along
  characteristics (`Boltzmann.Kinetic.FiniteIntervalClassicalBoltzmannSolution`):
  $f(0) = f_0$; each $f(t)$ is measurable and finite; the gain and loss
  integrals are finite at every point; and for every $(x, v)$ the map
  $t \mapsto f(t, x + tv, v)$ has on $[0, T]$ the derivative given by the
  collision operator (one-sided at the endpoints). The paper does not fix a
  notion of solution; this one is used throughout.
- **Bound.** (1.16) as an essential supremum:
  $\operatorname{ess\,sup} e^{2\beta\lvert v\rvert^2} f(t) \le A$ for
  $t \in [0, T]$ (`Boltzmann.Main.maxwellianEssSupBound`).
- **Flow.** Any flow with the properties of Proposition 1.2
  (`Boltzmann.HardSphere.OriginalHardSphereRegularityInput`): for each number
  of particles and each diameter, a closed null exceptional set inside the
  non-overlap domain, and a flow of measure-preserving bijections of the rest
  of that domain, whose trajectories satisfy the collision rule of Definition 1.1,
  are unique, have no simultaneous collisions and have a number of collisions
  bounded uniformly in the initial configuration. Theorem 1 is stated for
  every such flow, and the library constructs one
  (`Boltzmann.HardSphere.alexanderOriginalHardSphereRegularityInput`), so the
  statement is not vacuous.
- **Ensemble and correlation functions.** The sector densities $W_N(t)$ of
  the evolved grand canonical ensemble
  (`Boltzmann.Statistical.originalGrandCanonicalEvolution`) and the rescaled
  correlation functions (1.11) (`Boltzmann.Statistical.rescaledCorrelation`),
  with the factorials and the powers of $\varepsilon$ of the paper.
- **Conclusion.** (1.18) for every $t \in [0, T]$ and every natural number
  $1 \le s \le \lvert\log\varepsilon\rvert$
  (`Boltzmann.Statistical.FiniteCorrelationErrorBound`): both densities are
  finite almost everywhere and the $L^1$ distance is at most
  $\varepsilon^\theta$. For the objects of the theorem this is equivalent to
  integrability of the real difference and the bound on the integral of its
  absolute value
  (`Boltzmann.Main.finiteCorrelationErrorBound_original_iff_integrable_integral_abs_le`).

The order of quantifiers is that of the paper: $\varepsilon_0$ depends only on
$(d, T, \beta, A, B_0)$ and comes before the initial datum, the solution, the
diameter, the flow, the particle numbers and the time.

## 3. Architecture

**Layers.** The import graph is acyclic and layered;
[`scripts/check_layers.py`](../scripts/check_layers.py) enforces the order.

| Directory | Modules | Content |
|---|---:|---|
| `Boltzmann/Basic`, `ForMathlib` | 4 | phase space, measures |
| `Boltzmann/Combinatorics` | 75 | finite multigraphs, forests, counting |
| `Boltzmann/Kinetic` | 20 | the Boltzmann equation, solutions, the norm (1.15) |
| `Boltzmann/Statistical` | 22 | the grand canonical ensemble and correlation functions |
| `Boltzmann/HardSphere` | 2,816 | the flow (Alexander, BFK), the truncated dynamics and the cumulant expansion of Sections 3–5 |
| `Boltzmann/Molecule` | 4,781 | molecules, their integrals and operations (Sections 7–8), the cutting algorithm (Sections 10–13, 15) |
| `Boltzmann/Estimates` | 2,492 | the integral estimates of Sections 9, 12, 14 and 15 |
| `Boltzmann/Main` | 204 | statements, Propositions 6.1–6.3 and the assembly of Theorem 1 |
| `Boltzmann/Spikes` | 5 | early representation experiments, not used by proofs |

**The proof.** [BLUEPRINT](../BLUEPRINT.md) gives the dependency graph at the
level of the paper's propositions, and [BLUEPRINT_STATUS](BLUEPRINT_STATUS.md)
the declarations of each node. In outline:

- *Sections 3–5.* The truncated dynamics and the cumulant expansion are built
  on the actual objects: the correlation functions of the constructed flow,
  with identities holding almost everywhere. The functions $f^A$ of (3.16)
  are obtained by a recursion on the layers, identified almost everywhere
  with the objects of the expansion.
- *Sections 7–9.* The integral of a molecule is written in the form (7.9);
  the operations of Section 8 are proved for every nonnegative input; and
  Section 9.2 gives the rate (9.53) for each molecule from the elementary
  integrals and the output of the cutting algorithm.
- *Sections 10–13.* The cutting algorithm (Proposition 9.7), with the initial
  gains carried through every step. Reduction 1 of Section 12 is replaced by
  an argument on each leaf of the cutting tree.
- *Sections 14–15 and 6.* Proposition 6.1 by induction on the layers,
  Proposition 6.2 from the rate of Section 9.2, Proposition 6.3 from the
  class rate of Section 15; then Theorem 1 as on page 62, with one threshold
  for every $t \in [0, T]$.

**Modules outside the proof.** The import closure of
`Boltzmann.Main.TheoremOneClassicalHolds` has 7,474 modules. The other 2,945
are earlier routes, results proved in more generality than needed, the toy
models of Section 11 and standalone statements such as
[Proposition 6.2](../Boltzmann/Main/Proposition62Holds.lean#L178) and
[(3.20)](../Boltzmann/Estimates/Section6ActualEquation320ProofForm.lean#L294). They are
kept, and compile with the rest of the library.

## 4. Trust policy

- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial` or
  `implemented_by` anywhere in the library
  ([`scripts/check_trust.py`](../scripts/check_trust.py)).
- The main theorems use exactly `propext`, `Classical.choice` and
  `Quot.sound`.
- No external mathematical input: Theorem 1 has no hypothesis beyond its
  statement. The results of Alexander and of Burago, Ferleger and Kononenko
  are proved in the library.
- Every module is compiled with warnings as errors and without
  `autoImplicit`.
- The paper is the authority for the statements. Where the formal proof reads
  the paper differently, the difference is recorded in
  [PAPER_REVISIONS](PAPER_REVISIONS.md).

[VERIFICATION](VERIFICATION.md) records the evidence, and the
[documentation map](README.md) lists the development record.
