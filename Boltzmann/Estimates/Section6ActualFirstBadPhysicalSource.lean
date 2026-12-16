module

public import Boltzmann.HardSphere.Section15FirstLayerTruncation
public import Boltzmann.Estimates.Section6ActualFullTruncationHistorySource
public import Boltzmann.HardSphere.Section15PhysicalBadWordIdentity
public import Boltzmann.HardSphere.Section15PhysicalSectorAgreement
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion

/-!
# The first actual bad component is an exact truncation physical source

This is the first-layer source construction used in (5.96)--(5.98) for
Proposition 6.3. The published first-bad theorem selects the genuine event
and proves the complete exact truncation class. At that SAME event's
after-event horizon, the actual root-padding source theorem reads the
literal original initial coordinates, including the missing root phases.

The conclusion retains the same original index, representative, labels
and initial restriction. The source is the original associated physical
labeled reduction time set. No geometric Definition-3.17 reduction,
multi-layer splice, source partition or quantitative majorant is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical MeasureTheory Boltzmann.Molecule MoleculeData
open scoped NNReal

/-- Actual first-layer badness jointly produces the SAME exact truncation
representative and its literal original restricted initial physical source.
The ambient-root and pointwise noncollision hypotheses concern the actual
configuration; neither final qualification nor source membership is assumed. -/
theorem section6ExtendedHistory_firstLayer_bad_physicalSource
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
    (parameters : Definition320Parameters) (first : parameters.ell = 1)
    (lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
    (gammaPositive : 1 ≤ parameters.recollisionCap)
    (s : ℕ) (rootBound : s ≤ parameters.clusterCap parameters.ell)
    (ambientRoots : s ≤ N) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (noZero : ¬ CollisionAt epsilon certificate.trajectory 0)
    (bad : ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      (parameters.clusterCap parameters.ell) parameters.recollisionCap) :
    ∃ index : Fin regular.strictPastCollisionCount,
      let early := regular.section15AfterEventRegular index
      let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
        simpa only [Nat.cast_one, one_mul] using
          (regular.section15AfterEventQuery_lt_query index).le.trans localBound
      let particle := (regular.strictPastCollisionOrderedPair index).1.1
      let padded := early.section15ActualRootPadding 1 le_rfl tau earlyBound
        particle parameters.ell s
      (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps
          (parameters.clusterCap parameters.ell) parameters.recollisionCap) ∧
      ExactIsFTruncationErrorRepresentative parameters padded ∧
      padded.labels.rootLabelSet padded.data.layers = paperParticleLabelSet s ∧
      ∀ labels : NormalizedLineLabeling padded.data.incidence,
        (fun internal => initial (certificate.section15ActualRootPaddingParticle early 1
          le_rfl tau earlyBound particle parameters.ell s ambientRoots (labels.symm internal))) ∈
          definition73PhysicalLabeledReductionTimeSet padded.data epsilon tau labels
            (definition73RealAssociatedTimeDomain padded.data.layers tau) := by
  obtain ⟨index, prior, exactClass, rootLabels⟩ :=
    section15ExtendedHistory_firstLayer_bad_exactTruncation certificate regular tau localBound
      parameters first lambdaPositive gammaPositive s rootBound bad
  refine ⟨index, prior, exactClass, rootLabels, ?_⟩
  intro labels
  exact certificate.section6ActualRootPaddingInitial_mem_physicalLabeledSource
    (regular.section15AfterEventRegular index) 1 le_rfl tau
    (by simpa only [Nat.cast_one, one_mul] using
      (regular.section15AfterEventQuery_lt_query index).le.trans localBound)
    (regular.strictPastCollisionOrderedPair index).1.1 parameters.ell s ambientRoots
    dimension positive (by omega)
    ((regular.section15AfterEventQuery_lt_query index).le.trans localBound) noZero labels

/-- On ONE original initial full-volume set, literal physical bad-source
membership produces the same exact first-layer representative and associated
physical source, uniformly over all E certificates and finite query histories.
The zero-time collision exclusion is derived on that set before selecting any
certificate; it is not a premise of the source-partition consumer. -/
theorem section6_ae_firstLayer_physicalBadSource
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
        (parameters : Definition320Parameters) (_first : parameters.ell = 1)
        (_lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
        (_gammaPositive : 1 ≤ parameters.recollisionCap)
        (s : ℕ) (_rootBound : s ≤ parameters.clusterCap parameters.ell)
        (ambientRoots : s ≤ N),
        initial ∈ Section15.section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
          (parameters.clusterCap parameters.ell) parameters.recollisionCap (query : ℝ) →
        ∃ index : Fin regular.strictPastCollisionCount,
          let early := regular.section15AfterEventRegular index
          let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
            simpa only [Nat.cast_one, one_mul] using
              (regular.section15AfterEventQuery_lt_query index).le.trans localBound
          let particle := (regular.strictPastCollisionOrderedPair index).1.1
          let padded := early.section15ActualRootPadding 1 le_rfl tau earlyBound
            particle parameters.ell s
          (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
            (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps
              (parameters.clusterCap parameters.ell) parameters.recollisionCap) ∧
          ExactIsFTruncationErrorRepresentative parameters padded ∧
          padded.labels.rootLabelSet padded.data.layers = paperParticleLabelSet s ∧
          ∀ labels : NormalizedLineLabeling padded.data.incidence,
            (fun internal => initial (certificate.section15ActualRootPaddingParticle early 1
              le_rfl tau earlyBound particle parameters.ell s ambientRoots (labels.symm internal))) ∈
              definition73PhysicalLabeledReductionTimeSet padded.data epsilon tau labels
                (definition73RealAssociatedTimeDomain padded.data.layers tau) := by
  filter_upwards [Section15.section15_ae_physicalBadWordSource_iff_actual_bad
      (M := section15PhysicalSectorCarrier N) (by omega : 0 < d) positive,
    ae_allTrajectories_noInitialCollision (d := d) (N := N) positive]
    with initial actual noZero
  intro certificate query regular tau localBound parameters first lambdaPositive gammaPositive
    s rootBound ambientRoots member
  have bad := (actual certificate query regular (section15PhysicalSectorLabels N)
    (parameters.clusterCap parameters.ell) parameters.recollisionCap).mp member
  exact section6ExtendedHistory_firstLayer_bad_physicalSource certificate regular tau localBound
    parameters first lambdaPositive gammaPositive s rootBound ambientRoots dimension positive
    (noZero certificate.trajectory certificate.initial) bad

end
end Boltzmann.HardSphere
