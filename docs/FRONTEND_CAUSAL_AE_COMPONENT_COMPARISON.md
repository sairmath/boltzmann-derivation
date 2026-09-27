# Almost-everywhere causal comparison with component trajectories

> **Completion audit update (2026-09-27).** This actual common-conull comparison is already proved and published. Actual partial trajectories and the supported cluster-to-geometric-history bridge also exist; see [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md). The broad original molecule-event partition and complete Lemma 5.6/operator consumers remain separate.

The module is
`Boltzmann/HardSphere/Section5CausalAEComponentComparison.lean`. Its one public
theorem compares the selected causal trajectory of each component with the
corresponding coordinates of the selected full-system trajectory, assuming
actual pair noninteraction in the selected pair-union trajectories.

The comparison holds on **one set of full initial configurations of full volume,
chosen before every query time and every complete component family**. The proof
constructs the required source, pair and component certificates on that set and
obtains their finite collision histories from the existing Alexander/BFK results.
The caller supplies the complete geometric family and actual pair noninteraction;
no certificate, finite-history or ambient-isolation premise remains in the type.

## Public contract

The only new public declaration is
`Boltzmann.HardSphere.section5Causal_ae_component_prefixEquivalent_of_pairNoCross`.
The local `trajectory` definition in its type selects the existing Alexander
regular realization for the concrete causal governing rule at each particle count.
It introduces no new public flow definition or realization structure.

The full declaration below is in namespace `Boltzmann.HardSphere`, with
`MeasureTheory` open and scoped `NNReal` notation available. It is the exact
implemented type; the proof is omitted from this documentation excerpt.

```lean
theorem section5Causal_ae_component_prefixEquivalent_of_pairNoCross
    {d N : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) :
    let trajectory : (M : ℕ) → Configuration d M → RawTrajectory d M :=
      fun M =>
        (alexanderModifiedDynamicsRegularRealization hd hepsilon
          (section4CausalHistoryGoverning reading Lambda Gamma :
            ModifiedGoverningProperty d M epsilon)).trajectory
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      let initial : (lambda : Definition51ParticleSubset N) →
          Configuration d (Fintype.card (Definition51SubsetLabel lambda)) :=
        fun lambda => definition51SubsetConfigurationEquiv d lambda
          (definition51RestrictConfiguration lambda z0)
      let label := fun (lambda : Definition51ParticleSubset N)
        (particle : Fin (Fintype.card (Definition51SubsetLabel lambda))) =>
          ((Fintype.equivFin (Definition51SubsetLabel lambda)).symm particle).1
      let embed := fun (lambda : Definition51ParticleSubset N)
        (particle : Fin (Fintype.card (Definition51SubsetLabel lambda))) =>
          definition46ParticleLabelEquivFin N (label lambda particle)
      ∀ (query : ℝ≥0) (ell k : ℕ)
        (IsComponent : Definition55ComponentRealizationPredicate N ell)
        (ambient : Definition55FullOneLayerCMolecule N ell)
        (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient),
        let subset : Fin k → Definition51ParticleSubset N :=
          fun index => (family.componentAtFin index).particleSet
        (∀ (first second : Fin k) (_different : first ≠ second)
          (time : ℝ≥0), time ∈ Set.Icc 0 query →
          ∀ (left right : Fin (Fintype.card
            (Definition51SubsetLabel (subset first ∪ subset second))))
            (normal : Velocity d),
            label (subset first ∪ subset second) left ∈ subset first →
            label (subset first ∪ subset second) right ∈ subset second →
            ¬ CollisionAtPair epsilon
              (trajectory
                (Fintype.card (Definition51SubsetLabel
                  (subset first ∪ subset second)))
                (initial (subset first ∪ subset second)))
              time left right normal) →
        ∀ index : Fin k,
          TrajectoryPrefixEquivalent query
            (trajectory (Fintype.card (Definition51SubsetLabel (subset index)))
              (initial (subset index)))
            (fun time particle =>
              trajectory N (definition51FullConfigurationEquiv d N z0)
                time (embed (subset index) particle))
```

The `∀ᵐ z0` quantifier precedes `query`, `ell`, `k`, the component predicate,
ambient molecule and complete family. The same good initial state therefore
works for all of these choices. The parameters `reading`, `Lambda` and `Gamma`
are fixed before AE; uniformity over them is not asserted.

The pair antecedent excludes actual `CollisionAtPair` events between opposite
components in the selected trajectory of their union, throughout `Set.Icc 0 query`.
The conclusion is `TrajectoryPrefixEquivalent` on that closed horizon, rather
than only equality at the final time. Dimension at least two and positive diameter
are explicit assumptions. There is no positive-query, positive-particle-count,
extra nonoverlap, measurable-flow or covariance assumption.

## A common physical good domain

`alexanderModifiedDynamicsRegularRealization` already constructs a regular-domain
realization for arbitrary modified governing properties. Its exceptional set is
the proved-null `alexanderDynamicalExceptionalSet`. At a good initial state it
selects a genuine certificate; `regularTrajectoryOn_of_notMem_exceptional`
supplies finite collision histories for every finite query. These are existing
existence and regularity results, not new caller assumptions.

For each original particle subset, the proof first splits the original full
configuration into selected and complementary coordinates, then projects to the
selected block and applies the canonical subset chart. The split and chart are
measure-preserving; projection is used only as quasi-measure-preserving. No claim
is made that projection preserves volume when the discarded factor has infinite
volume. Pullback therefore carries the Alexander conull set to a conull set of
original full configurations.

There are finitely many literal subsets of `[N]`. Applying `ae_all_iff` yields
one good set for every such subset, including the empty and full subsets.
Every component and pair union belongs to this finite collection, so subsequent
choices of time or geometric family require no further exceptional sets.
Separately, the full N-particle chart pulls back its own Alexander good set;
intersecting these two facts gives the domain used by the public theorem.
No dynamical time-map measurability, nonsingularity or AE restriction to a random
time graph is used.

The selected `.trajectory` is a total **raw** representative. Its exceptional
fallback is stationary raw data and carries no asserted hard-sphere certificate.
The proof uses `extendTrajectory_eq_certificate` only on the established good
domain. All source, component and pair-union uses refer to those same selections;
none replaces a canonical trajectory by an independently chosen flow.

## Literal coordinates and the dynamics argument

The full source starts from `definition51FullConfigurationEquiv d N z0`.
A subset starts from its literal restriction followed by
`definition51SubsetConfigurationEquiv`. The explicit `label` and `embed` in the
public type identify the latter initial configuration with the corresponding
coordinates of the former. The proof transports certificates across this initial
configuration equality while preserving their actual trajectories.

The full-system chart remains distinct from the canonical enumeration of the
full subset. The argument does not silently equate their selected dynamics or
assume a particle-permutation covariance theorem.

The complete family already supplies pairwise disjoint particle sets and full
coverage. Coverage chooses an owner for each existing ambient particle;
`Definition51DisjointParticleSubsets.index_unique` makes ownership unique.
This identifies the range of each canonical pair-union embedding with exactly
the two relevant owner fibers, without dropping any complementary particles.

At a good initial configuration, the proof proceeds as follows:

1. Select the genuine source and subset certificates underlying the raw trajectories,
   and obtain all required finite histories from their Alexander regularity.
2. Convert the stated pair noninteraction into the owner-preserving collision
   condition for those same pair certificates. For the opposite orientation,
   `CollisionAtPair.swap` acts on the same union trajectory.
3. Apply `section5Causal_noCross_of_pairSubsystems` to rule out actual ambient
   collisions between distinct owners. Ownership and the exact embedding range
   then prove closed isolation of each component.
4. Apply `section4Causal_subsystem_prefixEquivalent` to the genuine source and
   component certificates. Rewrite their trajectories back to the canonical raw
   representatives to obtain the exact public conclusion.

Thus the proof consumes the existing first-crossing and subsystem-comparison
results with internally supplied certificates, finite histories and isolation.
It does not add an equivalent flow-comparison premise.

Query zero and terminal collisions are included. Endpoint collision restoration
uses the existing genuine-certificate argument; incoming prefix equality alone
is not treated as evidence of an actual terminal collision. A cutoff continuation
is never promoted to a global certificate for the causal rule.

Empty original carriers and zero/one-component cases need no extra positivity
assumptions. Ownership is selected only for an existing ambient particle, using
coverage. Distinct-component pair noninteraction can be vacuous, and the canonical
subset construction also covers the empty subset.

## Relation to Lemma 5.6 and remaining interfaces

This theorem addresses the component-comparison step in the proof of Lemma 5.6,
part 3: pair noninteraction prevents ambient cross collisions, after which each
component evolution agrees with the corresponding full-system restriction.
It supplies the certificates and finite histories on a common original-volume
good domain. The component family here is geometric data; the theorem does not
assert that these selected trajectories topologically reduce to its molecules.

The antecedent concerns actual collisions in the explicitly selected causal
pair-union trajectories. It has not been identified with the old Definition53
noninteraction indicators or Definition56 molecule events. No equality with an
independently supplied legacy truncated realization is assumed.

In particular, this result does not fill the old
`Lemma56SourceClaim.full_to_component_partial` or
`Lemma56FullToComponentPartialFlowClaimAE`. Their supplied realization and
all-history context remain distinct interfaces. The old total-certificate
Definition51 product-map API also remains distinct: fixed-time prefix readers
allow coordinatewise assembly on the proved good domain, but do not construct
its required all-point certificate family.

Component-to-prescribed-molecule dynamics, `partial_to_molecule`, reduction gluing,
legacy source/event identification, signed weights and fiber-sum operator equality
remain outside this result. Full Lemma 5.6, equation (5.15), Proposition 3.25 and
chapter closure are not claimed. No AE identity is transported through an arbitrary
operator or strengthened to equality on exceptional initial states.

## Scope and verification status

The module uses exactly four direct imports:

- `Boltzmann.HardSphere.Section5CausalPairSubsystemNoCross`.
- `Boltzmann.HardSphere.AlexanderWellDefinedness`.
- `Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure`.
- `Boltzmann.HardSphere.ClusterExpansion`.

There is one public theorem and no public definitions, structures, records,
aliases, instances or axioms. The implementation has three private theorems,
within the registered maximum of eight. It uses default proof budgets,
`autoImplicit false` and `warningAsError true`.

The source passed strict compilation in `strict-02` with `--trust=0`,
`warningAsError=true` and `autoImplicit=false`; its successful log is empty.
The initial `strict-01` failure and source snapshot are retained. The repairs
adjusted the null-set conversion, equivalence simplification and the unused
binder spelling `_different`; they did not change the mathematical contract.
The successful `audit-01` printed the complete public `@` type and reported only
`propext`, `Classical.choice` and `Quot.sound`. These are source and public-audit
results; later static checks, commit and delivery are recorded separately.
