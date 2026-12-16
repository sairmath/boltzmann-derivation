# boltzmann-derivation

**[Website](https://sairmath.github.io/boltzmann-derivation/)** ·
**[Blueprint and dependency graph](BLUEPRINT.md)** ·
**[Paper revisions](docs/PAPER_REVISIONS.md)** ·
**[Verification](docs/VERIFICATION.md)** ·
**[Documentation map](docs/README.md)** ·
**[Citation](CITATION.cff)** ·
**[Apache-2.0 license](LICENSE)**

A Lean 4 + mathlib formalization of Theorem 1 of Yu Deng, Zaher Hani and
Xiao Ma, *Long time derivation of the Boltzmann equation from hard sphere
dynamics* ([arXiv:2408.07818v3](https://arxiv.org/abs/2408.07818v3)): the
derivation of the Boltzmann equation from the hard-sphere system in
$\mathbb{R}^d$, $d \ge 2$, on every time interval on which the Boltzmann
solution exists with a Maxwellian bound.

The theorem is proved at the paper's explicit rate, for every dimension
$d \ge 2$. It has no hypotheses beyond its statement and uses only Lean's
standard axioms `propext`, `Classical.choice` and `Quot.sound`. The two
results that the paper cites for the hard-sphere flow, Alexander's theorem and
the collision bound of Burago, Ferleger and Kononenko, are proved in the
library as well, so no external mathematical input remains.

## Start here: build and verify

Open the **repository root** in a Lean-aware editor, such as VS Code with the
Lean 4 extension, after the library has been built.

| Requirement | Version / purpose |
|---|---|
| Git | clone the repository |
| [`elan`](https://lean-lang.org/lean4/doc/quickstart.html) | installs and selects the pinned Lean toolchain |
| Lean | **v4.32.1**, fixed by [`lean-toolchain`](lean-toolchain) |
| mathlib | **v4.32.1**, fixed by [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json) |
| Python 3 | the repository gate and documentation checks |

The proof of Theorem 1 uses 7,474 modules (about 1.67 million lines); the
whole library has 10,419 modules (about 2.2 million lines). A cold build is a
long computation:

```sh
git clone https://github.com/sairmath/boltzmann-derivation.git
cd boltzmann-derivation
lake exe cache get                                   # precompiled mathlib
lake build Boltzmann.Main.TheoremOneClassicalHolds   # Theorem 1 and what it uses
lake env lean Verify.lean                            # statement and axioms
```

`lake build` without a target builds every module, and
`bash scripts/verify.sh` then runs the complete gate. Open
[`Verify.lean`](Verify.lean) for the shortest reader-facing view of what is
proved. [docs/BUILDING.md](docs/BUILDING.md) describes the build, and
[docs/VERIFICATION.md](docs/VERIFICATION.md) records what was checked.

## The main theorem

Let $d \ge 2$ and $\beta > 0$. Start the hard-sphere system of diameter
$\varepsilon$ in $\mathbb{R}^d$ from the grand canonical ensemble with
one-particle density $f_0$ in the Boltzmann–Grad scaling, where
$\lVert f_0\rVert_{\mathrm{Bol}^{2\beta}} + \lVert \nabla_x f_0\rVert_{\mathrm{Bol}^{2\beta}} \le B_0$,
and let $f$ solve the Boltzmann equation on $[0, T]$ with
$\lVert e^{2\beta\lvert v\rvert^2} f(t)\rVert_{L^\infty} \le A$. Write
$\theta = 3^{-(d+8)}/2$. Then there is $\varepsilon_0 > 0$, depending only on
$(d, T, \beta, A, B_0)$, such that for $\varepsilon \le \varepsilon_0$, every
$t \in [0, T]$ and every $1 \le s \le \lvert \log \varepsilon \rvert$,

$$
\bigl\lVert f_s(t) - f(t)^{\otimes s}\,\mathbf{1}_{D_s} \bigr\rVert_{L^1(\mathbb{R}^{2ds})} \le \varepsilon^{\theta},
$$

where $f_s$ is the rescaled $s$-particle correlation function and $D_s$ is the
non-overlap set. The formal statement and its proof:

- [Boltzmann.Main.TheoremOneClassicalExplicitRateStatement](Boltzmann/Main/TheoremOneClassicalStatement.lean#L76) — the
  statement for $d \ge 2$ at the rate `paperTheta d` of (1.34), through
  [Boltzmann.Main.TheoremOneClassicalConclusionAtRate](Boltzmann/Main/TheoremOneClassicalStatement.lean#L58);
- [Boltzmann.Main.theoremOneClassicalExplicitRate](Boltzmann/Main/TheoremOneClassicalHolds.lean#L47) — its proof;
- [Boltzmann.Main.theoremOneClassicalRelative](Boltzmann/Main/TheoremOneClassicalHolds.lean#L52) — the printed
  form, with some positive rate depending only on the dimension;
- [Boltzmann.Main.theoremOneClassicalWithGlobalRegularity](Boltzmann/Main/TheoremOneClassicalHolds.lean#L57) — the
  printed form together with the existence of the hard-sphere flow.

The threshold $\varepsilon_0$ comes before the initial datum, the solution,
the diameter, the flow, the particle numbers and the time. The statement
quantifies over every flow that satisfies Proposition 1.2 of the paper;
[Boltzmann.HardSphere.alexanderOriginalHardSphereRegularityInput](Boltzmann/HardSphere/AlexanderOriginalRegularityInput.lean#L87)
constructs one.

## Read the blueprint

[BLUEPRINT.md](BLUEPRINT.md) has the dependency graph of the proof at the
level of the paper's propositions, and
[docs/BLUEPRINT_STATUS.md](docs/BLUEPRINT_STATUS.md) lists, node by node, the
Lean declarations that prove it.

```mermaid
flowchart LR
  FLOW["hard-sphere flow (Prop 1.2)<br/>Alexander, BFK"]
  CUM["cumulant expansion (Sec. 3-5)"]
  MOL["molecules and integrals (Sec. 7-9)"]
  ALG["cutting algorithm (Sec. 10-13)"]
  S14["Section 14"]
  S15["Section 15"]
  P6["Props 6.1-6.3"]
  T1["Theorem 1"]

  FLOW --> CUM --> P6
  MOL --> ALG --> P6
  MOL --> S14 --> P6
  ALG --> S15 --> P6
  P6 --> T1
  CUM --> T1
```

The proof follows the paper. The cumulant expansion (Proposition 3.25)
reduces Theorem 1 to Propositions 6.1–6.3 (page 62). Proposition 6.2 rests on
the estimate of Section 9.2 for each molecule, which combines the elementary
integrals of Sections 8–9 with the cutting algorithm of Sections 10–13
(Proposition 9.7); Proposition 6.1 adds the comparison with the Boltzmann
iterates of Section 14, and Proposition 6.3 the truncation error of
Section 15.

## Key formalized results

| Paper result | Checked Lean endpoint |
|---|---|
| Theorem 1, (1.18) at the rate (1.34) | [theoremOneClassicalExplicitRate](Boltzmann/Main/TheoremOneClassicalHolds.lean#L47) |
| Proposition 1.2, the flow (Alexander) | [alexanderOriginalHardSphereRegularityInput](Boltzmann/HardSphere/AlexanderOriginalRegularityInput.lean#L87) |
| The collision bound of Burago–Ferleger–Kononenko | [PhysicalFiniteTrajectory.collisionCount_le_bFKCollisionBound](Boltzmann/HardSphere/BFKCollisionBound.lean#L42) |
| (1.29), the regular version of the solution | [theoremOneClassical_exists_fullHorizon_genuine_gradient_bolRepresentative](Boltzmann/Main/FullHorizonGenuineRepresentative.lean#L44) |
| (3.14), the truncated part and the truncation error | [ae_actual_equation314](Boltzmann/HardSphere/Section4ActualGrandCanonical.lean#L195) |
| Proposition 3.25, the cumulant formulas (3.15)–(3.19) | [exists_pos_actualChapter5Family_fixedScales](Boltzmann/HardSphere/Section5InitialGainActualFamily.lean#L116) |
| (3.20), with the factor 2 of its proof | [exists_pos_actualErrorCorrelation_le_equation320_proofForm](Boltzmann/Estimates/Section6ActualEquation320ProofForm.lean#L294) |
| Proposition 6.1 | [namedActualCoveredThroughProducerRestrictedGamma_holds](Boltzmann/Main/Proposition61ThroughHolds.lean#L45) |
| Proposition 6.2 | [blueprintActualCoveredProposition62_holds](Boltzmann/Main/Proposition62Holds.lean#L178) |
| Proposition 6.3 | [coveredP63ContextualProducerSmallWidth_of_suppliedClassRate](Boltzmann/Main/Proposition63ProducerSuppliedClassRate.lean#L205), applied to the class rate of Section 15 below |
| Proposition 7.5 | [proposition75_initialGainGeometricUnsignedIntegral_lintegral_le_fullPLUS](Boltzmann/HardSphere/Proposition75InitialGainGeometricPlusIntegral.lean#L343) |
| Proposition 8.18, for every nonnegative input | [indicator_le_sum_sameOriginal](Boltzmann/Molecule/ActualOperationSameObservablePlus.lean#L373) |
| Section 9.2, the rate (9.53) | [uniformActualImageCandidateRateProducerScaledPositive_holds](Boltzmann/Estimates/Section92ActualNinePointTwoClosure.lean#L67) |
| Proposition 9.7 | [c12_prop97_export](Boltzmann/Estimates/Prop97C12ErrorFinaleExport.lean#L117) |
| Proposition 10.1, normalization | [exists_normalization](Boltzmann/Molecule/Section10/InitialGainNormalization.lean#L164) |
| Proposition 12.3, large roots | [largeRoot_actualLargeRootProducer](Boltzmann/Estimates/Prop97LargeRootProducer.lean#L454) |
| Proposition 12.11, Case B | [c12_recLarge_caseB_producer](Boltzmann/Estimates/Prop97C12RecLargeCaseBOutput.lean#L898) |
| Reduction 1 (p. 135) | [c12_reduction_one_complementary](Boltzmann/Estimates/Prop97C12ReductionOne.lean#L46) |
| Proposition 13.2 | [p132_original_exists_complete_gain](Boltzmann/Molecule/Cutting/Prop132OriginalGain.lean#L23) |
| Section 14, the bound (14.28) for each piece | [section14PieceBound_of_spine](Boltzmann/Estimates/Section14ChoiceTwoClassBolRatePiece.lean#L259) |
| Proposition 15.2, the collision count of a molecule | [prescribed_atom_card_le_moleculeCollisionBound](Boltzmann/HardSphere/Section15MolecularCollisionBound.lean#L282) |
| Section 15, the rate of a truncation class | [section15SuppliedClassRate_holds](Boltzmann/Estimates/Section15SuppliedClassRateProof.lean#L198) |

[docs/BLUEPRINT_STATUS.md](docs/BLUEPRINT_STATUS.md) has the full list.

## Formalization notes

The formal statements follow the paper, with its conventions made explicit and
a number of corrections. The widest ones: the initial forest of
Proposition 5.18 needs isolated vertices (the *initial gains*), a correction
that runs through Sections 3–15; the norm (1.15) uses cells of radius
$\sqrt{d}$; all time costs are paid at the fixed width
$\Delta = t_{\mathrm{fin}}/L$, which gives one threshold for every
$t \in [0, t_{\mathrm{fin}}]$; Reduction 1 of Section 12 is replaced by an
argument leaf by leaf; and (3.20) carries the factor 2 that its proof
produces. The solution of the Boltzmann equation is classical along
characteristics, a notion the paper leaves open.
[docs/PAPER_REVISIONS.md](docs/PAPER_REVISIONS.md) lists every item, and
[docs/DESIGN.md](docs/DESIGN.md) records the scope, the architecture and the
trust policy.

## Important files

| Path | Purpose |
|---|---|
| [Verify.lean](Verify.lean) | reader-facing `#check` and `#print axioms` of the main theorems |
| [BLUEPRINT.md](BLUEPRINT.md) | dependency graph of the proof and the closure order |
| [docs/BLUEPRINT_STATUS.md](docs/BLUEPRINT_STATUS.md) | node-by-node evidence: the Lean declarations of every node |
| [docs/PAPER_REVISIONS.md](docs/PAPER_REVISIONS.md) | corrections and readings of the paper used by the formal proof |
| [docs/DESIGN.md](docs/DESIGN.md) | scope, architecture, and trust policy |
| [docs/VERIFICATION.md](docs/VERIFICATION.md) | what was checked, and how to reproduce it |
| [docs/BUILDING.md](docs/BUILDING.md) | building with Lake |
| [docs/README.md](docs/README.md) | map of the documentation, including the development record |
| [Boltzmann/Main/](Boltzmann/Main/) | the statement of Theorem 1 and the final assembly |
| [umbrella `Boltzmann.lean`](Boltzmann.lean) | import of every module |
| [scripts/verify.sh](scripts/verify.sh) | repository gate |

The library is organized by layers, checked by
[`scripts/check_layers.py`](scripts/check_layers.py): `Basic`,
`Combinatorics` and `Kinetic` (phase space, finite graphs, the Boltzmann
equation); `HardSphere`, `Molecule` and `Statistical` (the flow, molecules
and the cutting algorithm, the ensemble); `Estimates` (the integral
estimates); and `Main` (statements and assembly). Of the 10,419 modules,
2,945 are not used by the final proof of Theorem 1: earlier routes, the toy
models of Section 11, and results proved in more generality than the proof
needs.

## Build and trust checks

```sh
bash scripts/verify.sh                 # full build, then every check
bash scripts/verify.sh --source-only   # the checks that need no build
```

The gate checks:

1. the build of every module, with warnings as errors;
2. that the umbrella `Boltzmann.lean` imports exactly the tracked modules;
3. no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial` or
   `implemented_by` in the library;
4. the import layers;
5. the axioms of every audited theorem (only the three standard ones);
6. the documentation: English only, links and exact declaration lines;
7. that every registered declaration exists;
8. that [`Verify.lean`](Verify.lean) elaborates.

Continuous integration runs the checks that need no build on every push; a
cold build of the library does not fit in a hosted runner.

## References

- Y. Deng, Z. Hani and X. Ma, *Long time derivation of the Boltzmann equation
  from hard sphere dynamics*, [arXiv:2408.07818](https://arxiv.org/abs/2408.07818).
- R. K. Alexander, *The infinite hard sphere system*, Ph.D. thesis,
  University of California, Berkeley, 1975.
- D. Burago, S. Ferleger and A. Kononenko, *Uniform estimates on the number
  of collisions in semi-dispersing billiards*, Annals of Mathematics 147
  (1998), 695–708.

## Authors and citation

This formalization is credited to Yu Deng, Zaher Hani, Xiao Ma, and
`sairmath`. Citation metadata is in [`CITATION.cff`](CITATION.cff).

## License

This project is licensed under the [Apache License 2.0](LICENSE).
