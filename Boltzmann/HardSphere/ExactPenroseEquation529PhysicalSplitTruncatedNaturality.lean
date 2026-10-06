module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalBoundedOrientedDocking
public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedSupportRelativeNaturality
public import Boltzmann.HardSphere.ExactPenroseEquation510BoundaryChoiceIndependence

/-!
# Truncated-factor naturality on the regular physical split image

An explicit regular equation-(5.26) split constructs a canonical
equation-(5.10) boundary and endpoint-local canonical docking.  A linked
equation-(5.29) retained boundary, however, still stores an independently
chosen complete equation-(5.10) boundary and truncated dynamics.  Equality
of ambient realizations alone does not identify its cluster reconstructions
or joined-pair presentations.

The original alignment structure below retains equality with the complete
canonical split boundary, equality of the modified rule, and equality of
the dependent truncated realization after transport along that rule
equality.  The weaker common-dynamics consumer instead uses certified
boundary-choice independence and the automatic ambient equality.  It
requires only the rule and dependent truncated-realization equalities at
each endpoint.  Partial-dynamics covariance and local governing-event
equivariance still supply covariance of the complete normalized
equation-(5.10) multiplier.  This is precisely the truncated component
required by
`Definition510Equation529BoundedRetainedDatumPairNaturality`.

No associated-flow covariance, `AL'(F)` covariance, static exact-`F`
coverage, or stability of the physical split image under arbitrary retained
relabelings is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

private def canonicalEquation510FactorIndexEquiv
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) :
    Definition57ExactEquation510FactorIndex source ≃
      Definition57ExactEquation510FactorIndex target :=
  Equiv.sumCongr
    (definition57ExactEquation510UniformClusterEquiv relabeling)
    (Equiv.sumCongr
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso)
      (Equiv.refl Unit))

private theorem canonicalEquation510TruncatedIndicator_covariant
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) truncated hcovariant)
    {source target : Definition57OneLayerMolecule ell}
    {sourceDeletion : AllODeletedCMolecule source.molecule.data}
    {targetDeletion : AllODeletedCMolecule target.molecule.data}
    (sourceLabelBounds : ∀ line : source.molecule.data.incidence.Line,
      source.molecule.labels line ∈ Finset.Icc 1 N)
    (targetLabelBounds : ∀ line : target.molecule.data.incidence.Line,
      target.molecule.labels line ∈ Finset.Icc 1 N)
    (sourceLabelInjective : Function.Injective source.molecule.labels)
    (targetLabelInjective : Function.Injective target.molecule.labels)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (witness : Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    definition57ExactEquation510NormalizeAmbientFactor
        (definition57ExactCanonicalCarrierBoundary_of_labels target
          targetDeletion targetLabelBounds targetLabelInjective)
        (definition57ExactTruncatedMoleculeIndicator truncated target
          (definition57ExactCanonicalCarrierBoundary_of_labels target
            targetDeletion targetLabelBounds targetLabelInjective)) targetZ =
      definition57ExactEquation510NormalizeAmbientFactor
        (definition57ExactCanonicalCarrierBoundary_of_labels source
          sourceDeletion sourceLabelBounds sourceLabelInjective)
        (definition57ExactTruncatedMoleculeIndicator truncated source
          (definition57ExactCanonicalCarrierBoundary_of_labels source
            sourceDeletion sourceLabelBounds sourceLabelInjective))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  classical
  let sourceBoundary :=
    definition57ExactCanonicalCarrierBoundary_of_labels source
      sourceDeletion sourceLabelBounds sourceLabelInjective
  let targetBoundary :=
    definition57ExactCanonicalCarrierBoundary_of_labels target
      targetDeletion targetLabelBounds targetLabelInjective
  let targetAmbientZ :=
    definition51MergeConfiguration targetBoundary.ambient.particleSet
      ((definition57ExactEquation510CarrierChart (d := d)
        targetBoundary).symm targetZ) 0
  let sourceAmbientZ :=
    definition51MergeConfiguration sourceBoundary.ambient.particleSet
      ((definition57ExactEquation510CarrierChart (d := d)
        sourceBoundary).symm
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)) 0
  change definition57ExactTruncatedMoleculeIndicator truncated target
      targetBoundary targetAmbientZ =
    definition57ExactTruncatedMoleculeIndicator truncated source
      sourceBoundary sourceAmbientZ
  rw [← definition57ExactEquation510AmbientFactor_product_eq_truncatedIndicator
      truncated target targetBoundary targetAmbientZ,
    ← definition57ExactEquation510AmbientFactor_product_eq_truncatedIndicator
      truncated source sourceBoundary sourceAmbientZ]
  let indexEquiv := canonicalEquation510FactorIndexEquiv relabeling
  refine (Fintype.prod_equiv indexEquiv
    (fun sourceIndex =>
      definition57ExactEquation510AmbientFactor truncated source
        sourceBoundary sourceIndex sourceAmbientZ)
    (fun targetIndex =>
      definition57ExactEquation510AmbientFactor truncated target
        targetBoundary targetIndex targetAmbientZ) ?_).symm
  intro sourceIndex
  cases sourceIndex with
  | inl cluster =>
      change definition53TruncatedMoleculeIndicator truncated
          (sourceBoundary.clusters.molecule cluster) sourceAmbientZ =
        definition53TruncatedMoleculeIndicator truncated
          (targetBoundary.clusters.molecule
            (definition57ExactEquation510UniformClusterEquiv
              relabeling cluster)) targetAmbientZ
      rw [show sourceAmbientZ =
          definition51RelabelFullConfiguration
            (definition57ExactEquation510InducedAmbientPermutation
              relabeling sourceBoundary.ambient targetBoundary.ambient)
            targetAmbientZ by
        exact definition57ExactEquation510_permuted_merged_eq
          sourceBoundary targetBoundary relabeling targetZ]
      unfold definition53TruncatedMoleculeIndicator
      exact (if_congr
        ((witness.clusterMoleculeDockingAt sourceLabelBounds
          targetLabelBounds sourceLabelInjective targetLabelInjective cluster)
          |>.cluster_event_iff hcovariant targetAmbientZ) rfl rfl).symm
  | inr remaining =>
      cases remaining with
      | inl pair =>
          change definition57ExactJoinedPairInteractionIndicator truncated
              source sourceBoundary sourceAmbientZ pair =
            definition57ExactJoinedPairInteractionIndicator truncated
              target targetBoundary targetAmbientZ
              (definition57ExactJoinedClusterEdgePairEquiv
                relabeling.dataIso.incidenceIso pair)
          rw [show sourceAmbientZ =
              definition51RelabelFullConfiguration
                (definition57ExactEquation510InducedAmbientPermutation
                  relabeling sourceBoundary.ambient targetBoundary.ambient)
                targetAmbientZ by
            exact definition57ExactEquation510_permuted_merged_eq
              sourceBoundary targetBoundary relabeling targetZ]
          apply congrArg definition57PropositionIndicator
          apply propext
          exact (definition57ExactJoinedPairInteractionEvent_orientedDocking_iff_at
            (definition57ExactCanonicalOrientedJoinedPairDockingAt
              sourceLabelBounds targetLabelBounds sourceLabelInjective
              targetLabelInjective witness pair)
            hcovariant localGoverning targetAmbientZ).symm
      | inr unitValue =>
          cases unitValue
          change definition57PropositionIndicator
              (Definition57ExactCertifiedOverlapOrderEvent truncated source
                sourceBoundary.ambient sourceAmbientZ) =
            definition57PropositionIndicator
              (Definition57ExactCertifiedOverlapOrderEvent truncated target
                targetBoundary.ambient targetAmbientZ)
          rw [show sourceAmbientZ =
              definition51RelabelFullConfiguration
                (definition57ExactEquation510InducedAmbientPermutation
                  relabeling sourceBoundary.ambient targetBoundary.ambient)
                targetAmbientZ by
            exact definition57ExactEquation510_permuted_merged_eq
              sourceBoundary targetBoundary relabeling targetZ]
          apply congrArg definition57PropositionIndicator
          apply propext
          exact (definition57ExactCertifiedOverlapOrderEvent_relabel_iff
            hcovariant relabeling sourceBoundary.ambient
              targetBoundary.ambient targetAmbientZ).symm

/-- The original complete-boundary alignment making a linked regular
physical split boundary's truncated multiplier subject to canonical docking.

The first field is equality of the complete equation-(5.10) carrier
boundary.  The automatic equality of ambient realizations supplied by the
link does not identify that complete boundary.  The common-dynamics consumer
below instead uses proved independence of the certified indicator. -/
structure Definition510Equation529PhysicalRegularSplitRetainedTruncatedAlignment
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N}
    {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (outerRule : Definition51ModifiedEvolutionRule d N epsilon)
    (outerTruncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma outerRule) :
    Prop where
  carrierBoundary_eq :
    (link.toDatum (d := d)).carrierBoundary =
      definition510Equation526PhysicalRegularSplitRetainedCanonicalBoundary
        split regular
  rule_eq : link.realization.rule = outerRule
  truncated_eq :
    (link.toDatum (d := d)).truncatedAtRule outerRule rule_eq =
      outerTruncated

private theorem retainedDatumTruncatedIndicator_eq_outer
    {d N ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {M : Definition57BoundedOneLayerMolecule N ell}
    {datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M}
    {outerRule : Definition51ModifiedEvolutionRule d N epsilon}
    {outerTruncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 Lambda Gamma outerRule}
    {outerBoundary : Definition57ExactEquation510CarrierBoundary N ell M.1}
    (boundary_eq : datum.carrierBoundary = outerBoundary)
    (rule_eq : datum.realization.rule = outerRule)
    (truncated_eq : datum.truncatedAtRule outerRule rule_eq = outerTruncated)
    (z : Boltzmann.Configuration d
      M.1.molecule.data.incidence.lineCount) :
    datum.toCarrierExactPresentationAt.truncatedIndicator z =
      definition57ExactEquation510NormalizeAmbientFactor outerBoundary
        (definition57ExactTruncatedMoleculeIndicator outerTruncated M.1
          outerBoundary) z := by
  rcases datum with ⟨s, s_le_N, base, F, realization, bounded_eq, locality⟩
  subst M
  change realization.retainedTruncatedFactorFamily.multiplier z = _
  rw [realization.retainedTruncatedFactorFamily_multiplier_eq]
  cases rule_eq
  change realization.truncated = outerTruncated at truncated_eq
  cases truncated_eq
  change realization.equation510Boundary = outerBoundary at boundary_eq
  cases boundary_eq
  rfl

private theorem retainedDatumTruncatedIndicator_eq_outer_of_ambient
    {d N ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    {M : Definition57BoundedOneLayerMolecule N ell}
    {datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M}
    {outerRule : Definition51ModifiedEvolutionRule d N epsilon}
    {outerTruncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 Lambda Gamma outerRule}
    {outerBoundary : Definition57ExactEquation510CarrierBoundary N ell M.1}
    (ambient_eq : datum.carrierBoundary.ambient = outerBoundary.ambient)
    (rule_eq : datum.realization.rule = outerRule)
    (truncated_eq : datum.truncatedAtRule outerRule rule_eq = outerTruncated)
    (z : Boltzmann.Configuration d
      M.1.molecule.data.incidence.lineCount) :
    datum.toCarrierExactPresentationAt.truncatedIndicator z =
      definition57ExactEquation510NormalizeAmbientFactor outerBoundary
        (definition57ExactTruncatedMoleculeIndicator outerTruncated M.1
          outerBoundary) z := by
  have own := retainedDatumTruncatedIndicator_eq_outer
    (datum := datum) (outerBoundary := datum.carrierBoundary)
    rfl rule_eq truncated_eq z
  refine own.trans ?_
  calc
    definition57ExactEquation510NormalizeAmbientFactor datum.carrierBoundary
        (definition57ExactTruncatedMoleculeIndicator outerTruncated M.1
          datum.carrierBoundary) z =
        definition57ExactEquation510NormalizeAmbientFactor datum.carrierBoundary
          (definition57ExactTruncatedMoleculeIndicator outerTruncated M.1
            outerBoundary) z := by
      unfold definition57ExactEquation510NormalizeAmbientFactor
      exact definition57ExactTruncatedMoleculeIndicator_boundary_eq
        outerTruncated M.1 datum.carrierBoundary outerBoundary _
    _ = definition57ExactEquation510NormalizeAmbientFactor outerBoundary
          (definition57ExactTruncatedMoleculeIndicator outerTruncated M.1
            outerBoundary) z := by
      simp only [definition57ExactEquation510NormalizeAmbientFactor,
        definition57ExactEquation510CarrierChart]
      rw [ambient_eq]

/-- Complete canonical-boundary alignment at two regular physical split
outputs, together with covariance of their common truncated dynamics,
implies target-to-source covariance of the complete normalized
equation-(5.10) multiplier.

The conclusion is the `truncatedIndicator_covariant` field required by
`Definition510Equation529BoundedRetainedDatumPairNaturality` for these two
linked split data. -/
theorem
    definition510Equation529PhysicalRegularSplitRetained_truncatedIndicator_covariant
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceSplit targetSplit :
      Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N)
    (sourceRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s
      sourceSplit.realization.retainedWithExternalRoots)
    (targetRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s
      targetSplit.realization.retainedWithExternalRoots)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceLink :
      Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
        (d := d) sourceSplit sourceRegular epsilon tau)
    (targetLink :
      Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
        (d := d) targetSplit targetRegular epsilon tau)
    (outerRule : Definition51ModifiedEvolutionRule d N epsilon)
    (outerTruncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma outerRule)
    (sourceAlignment :
      Definition510Equation529PhysicalRegularSplitRetainedTruncatedAlignment
        sourceLink outerRule outerTruncated)
    (targetAlignment :
      Definition510Equation529PhysicalRegularSplitRetainedTruncatedAlignment
        targetLink outerRule outerTruncated)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      (definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
        sourceSplit sourceRegular)
      (definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
        targetSplit targetRegular))
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      outerTruncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) outerTruncated hcovariant)
    (targetZ : Boltzmann.Configuration d
      (definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
        targetSplit targetRegular).1.molecule.data.incidence.lineCount) :
    ((targetLink.toDatum (d := d)).toCarrierExactPresentationAt).truncatedIndicator
        targetZ =
      ((sourceLink.toDatum (d := d)).toCarrierExactPresentationAt).truncatedIndicator
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ) := by
  let sourceM :=
    definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
      sourceSplit sourceRegular
  let targetM :=
    definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
      targetSplit targetRegular
  let sourceBoundary :=
    definition510Equation526PhysicalRegularSplitRetainedCanonicalBoundary
      sourceSplit sourceRegular
  let targetBoundary :=
    definition510Equation526PhysicalRegularSplitRetainedCanonicalBoundary
      targetSplit targetRegular
  calc
    ((targetLink.toDatum (d := d)).toCarrierExactPresentationAt).truncatedIndicator
          targetZ =
        definition57ExactEquation510NormalizeAmbientFactor targetBoundary
          (definition57ExactTruncatedMoleculeIndicator outerTruncated
            targetM.1 targetBoundary) targetZ :=
      retainedDatumTruncatedIndicator_eq_outer
        targetAlignment.carrierBoundary_eq targetAlignment.rule_eq
          targetAlignment.truncated_eq targetZ
    _ = definition57ExactEquation510NormalizeAmbientFactor sourceBoundary
          (definition57ExactTruncatedMoleculeIndicator outerTruncated
            sourceM.1 sourceBoundary)
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ) := by
      exact canonicalEquation510TruncatedIndicator_covariant
        outerTruncated hcovariant localGoverning
        (definition57BoundedOneLayerMolecule_labelBounds sourceM)
        (definition57BoundedOneLayerMolecule_labelBounds targetM)
        sourceM.1.molecule.labels.injective
        targetM.1.molecule.labels.injective relabeling
        (definition510Equation526PhysicalRegularSplitRetainedCanonicalDockingWitnessAt
          sourceSplit targetSplit sourceRegular targetRegular relabeling)
        targetZ
    _ = ((sourceLink.toDatum (d := d)).toCarrierExactPresentationAt).truncatedIndicator
            (definition57MoleculeDataIsoConfigurationEquiv (d := d)
              relabeling.dataIso targetZ) :=
      (retainedDatumTruncatedIndicator_eq_outer
        sourceAlignment.carrierBoundary_eq sourceAlignment.rule_eq
          sourceAlignment.truncated_eq
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)).symm

/-- Common rule and truncated dynamics suffice for covariance of the complete
normalized certified equation-(5.10) multiplier on two linked regular split
outputs.  Their stored carrier boundaries may use independent reconstruction
choices; no equality with the complete canonical boundaries is required.

Partial-dynamics relabel covariance and local governing equivariance remain
inputs, as in the original complete-boundary alignment consumer. -/
theorem
    definition510Equation529PhysicalRegularSplitRetained_truncatedIndicator_covariant_of_commonDynamics
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (sourceSplit targetSplit :
      Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N)
    (sourceRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s
      sourceSplit.realization.retainedWithExternalRoots)
    (targetRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s
      targetSplit.realization.retainedWithExternalRoots)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceLink :
      Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
        (d := d) sourceSplit sourceRegular epsilon tau)
    (targetLink :
      Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
        (d := d) targetSplit targetRegular epsilon tau)
    (outerRule : Definition51ModifiedEvolutionRule d N epsilon)
    (outerTruncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma outerRule)
    (sourceRuleEq : sourceLink.realization.rule = outerRule)
    (sourceTruncatedEq :
      (sourceLink.toDatum (d := d)).truncatedAtRule outerRule sourceRuleEq =
        outerTruncated)
    (targetRuleEq : targetLink.realization.rule = outerRule)
    (targetTruncatedEq :
      (targetLink.toDatum (d := d)).truncatedAtRule outerRule targetRuleEq =
        outerTruncated)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      (definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
        sourceSplit sourceRegular)
      (definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
        targetSplit targetRegular))
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      outerTruncated.partialDynamics)
    (localGoverning : Definition57ExactEquation510LocalGoverningEquivariance
      (ell := ell) outerTruncated hcovariant)
    (targetZ : Boltzmann.Configuration d
      (definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
        targetSplit targetRegular).1.molecule.data.incidence.lineCount) :
    ((targetLink.toDatum (d := d)).toCarrierExactPresentationAt).truncatedIndicator
        targetZ =
      ((sourceLink.toDatum (d := d)).toCarrierExactPresentationAt).truncatedIndicator
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ) := by
  let sourceM :=
    definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
      sourceSplit sourceRegular
  let targetM :=
    definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
      targetSplit targetRegular
  let sourceBoundary :=
    definition510Equation526PhysicalRegularSplitRetainedCanonicalBoundary
      sourceSplit sourceRegular
  let targetBoundary :=
    definition510Equation526PhysicalRegularSplitRetainedCanonicalBoundary
      targetSplit targetRegular
  calc
    ((targetLink.toDatum (d := d)).toCarrierExactPresentationAt).truncatedIndicator
          targetZ =
        definition57ExactEquation510NormalizeAmbientFactor targetBoundary
          (definition57ExactTruncatedMoleculeIndicator outerTruncated
            targetM.1 targetBoundary) targetZ :=
      retainedDatumTruncatedIndicator_eq_outer_of_ambient
        (datum := targetLink.toDatum (d := d)) (outerBoundary := targetBoundary)
        targetLink.canonicalAmbient_eq targetRuleEq targetTruncatedEq targetZ
    _ = definition57ExactEquation510NormalizeAmbientFactor sourceBoundary
          (definition57ExactTruncatedMoleculeIndicator outerTruncated
            sourceM.1 sourceBoundary)
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ) := by
      exact canonicalEquation510TruncatedIndicator_covariant
        outerTruncated hcovariant localGoverning
        (definition57BoundedOneLayerMolecule_labelBounds sourceM)
        (definition57BoundedOneLayerMolecule_labelBounds targetM)
        sourceM.1.molecule.labels.injective
        targetM.1.molecule.labels.injective relabeling
        (definition510Equation526PhysicalRegularSplitRetainedCanonicalDockingWitnessAt
          sourceSplit targetSplit sourceRegular targetRegular relabeling)
        targetZ
    _ = ((sourceLink.toDatum (d := d)).toCarrierExactPresentationAt).truncatedIndicator
            (definition57MoleculeDataIsoConfigurationEquiv (d := d)
              relabeling.dataIso targetZ) :=
      (retainedDatumTruncatedIndicator_eq_outer_of_ambient
        (datum := sourceLink.toDatum (d := d)) (outerBoundary := sourceBoundary)
        sourceLink.canonicalAmbient_eq sourceRuleEq sourceTruncatedEq
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)).symm

end

end Boltzmann.HardSphere
