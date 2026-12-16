module

public import Boltzmann.HardSphere.Section5SupportedCreationTraceUniqueness

/-!
# Supported original sources retain the complete Penrose forest weight

Paper support reads back to the original component and selected-edge
events. Its three zero-one factors equal one there, so the original source
weight equals the complete original forest weight, with sign and AL intact.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

private theorem clusterSupport_eq_one_of_ne_zero
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (supported : clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial ≠ 0) :
    clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial = 1 := by
  unfold clusterSupportIndicator
  apply Finset.prod_eq_one
  intro cluster _
  exact ite_eq_left ((clusterSupportIndicator_ne_zero_iff M boundary hd positive Lambda Gamma tau initial).mp
    supported cluster)

/-- All three original factors are exactly one on nonzero paper support. -/
theorem paperWeight_eq_one_of_ne_zero
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (supported : paperWeight M boundary hd positive Lambda Gamma tau initial indexing ≠ 0) :
    paperWeight M boundary hd positive Lambda Gamma tau initial indexing = 1 := by
  have clusters := clusterSupport_eq_one_of_ne_zero M boundary hd positive Lambda Gamma tau initial
    (paperWeight_ne_zero_clusterSupport M boundary hd positive Lambda Gamma tau initial indexing supported)
  unfold paperWeight at supported ⊢
  split at supported
  next existsTimes =>
    rw [dite_eq_left existsTimes]
    have ordered : Definition57OverlapOrderEvent M (Classical.choice existsTimes).overlapTime := by
      have orderNonzero := (mul_ne_zero_iff.mp supported).2
      by_contra noOrder
      exact orderNonzero ((definition57PropositionIndicator_eq_zero_iff _).mpr noOrder)
    have pairs : (∏ pair, definition57PropositionIndicator
        (JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial pair)) = 1 := by
      apply Finset.prod_eq_one
      intro pair _
      exact (definition57PropositionIndicator_eq_one_iff _).mpr ((Classical.choice existsTimes).pairEvent pair)
    unfold paperWeightAtRealization
    rw [clusters, pairs, (definition57PropositionIndicator_eq_one_iff _).mpr ordered]
    norm_num
  next => exact (supported rfl).elim

/-- Supported paper factors give exactly the original component BODY
support and every selected original interaction, for any complete deletion. -/
theorem creationTrace_paperWeight_ne_zero_originalSupport
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (deletion : AllODeletedCMolecule M.molecule.data)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (supported : paperWeight M (definition57ExactCanonicalCarrierBoundary_of_labels M deletion
        (definition510CreationTrace_labelBounds M trace) (definition510CreationTrace_labelInjective M trace))
      hd positive Lambda Gamma tau.1 initial indexing ≠ 0) :
    actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau initial = 1 ∧
      ∀ overlap ∈ G, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial := by
  let bounds := definition510CreationTrace_labelBounds M trace
  let injective := definition510CreationTrace_labelInjective M trace
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deletion bounds injective
  have clusters := clusterSupport_eq_one_of_ne_zero M boundary hd positive Lambda Gamma tau.1 initial
    (paperWeight_ne_zero_clusterSupport M boundary hd positive Lambda Gamma tau.1 initial indexing supported)
  have transported := canonicalDeletion_clusterSupport_eq M deletion trace.allODeletedCMolecule
    bounds injective trace.target_labelSet_eq_full hd positive Lambda Gamma tau.1 initial
  have originalClusters : actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau initial = 1 := by
    rw [← creationTrace_clusterSupport_eq_components base M trace hd positive Lambda Gamma tau initial]
    exact transported.symm.trans clusters
  refine ⟨originalClusters, ?_⟩
  obtain ⟨times, _ordered⟩ := paperWeight_ne_zero_orderedRealization M boundary hd positive Lambda Gamma
    tau.1 initial indexing supported
  let mapped := times.canonicalDeletionMap M deletion trace.allODeletedCMolecule bounds injective
    trace.target_labelSet_eq_full hd positive Lambda Gamma tau.1 initial
  intro overlap member
  let atom := M.layerOAtom (trace.canonicalTargetOAtomEquivSet.symm ⟨overlap, member⟩)
  obtain ⟨context, interaction, _contact⟩ :=
    (creationTrace_joinedPairTimedEvent_iff base M trace hd positive Lambda Gamma tau.1 initial
      indexing atom (mapped.overlapTime atom)).mp
      ⟨(mapped.interaction atom).context, (mapped.interaction atom).interaction, mapped.actualPrecollision atom⟩
  have tag : (trace.canonicalTargetOAtomEquivSet atom.1).1 = overlap :=
    congrArg Subtype.val (trace.canonicalTargetOAtomEquivSet.apply_symm_apply ⟨overlap, member⟩)
  have original : PossibleOverlapInteraction base hd positive Lambda Gamma tau.1
      (trace.canonicalTargetOAtomEquivSet atom.1).1 initial := ⟨context, interaction⟩
  rwa [tag] at original

/-- On its actual nonzero support, an arbitrary original physical source
has exactly its original complete forest weight, pointwise. -/
theorem physicalSourceWeight_ne_zero_eq_forestWeight
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N)
    (supported : physicalSourceWeight hd positive two tau.1 source initial ≠ 0) :
    physicalSourceWeight hd positive two tau.1 source initial =
      actualPenroseForestWeight (definition510Equation525PhysicalUnderlyingBase source.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 initial := by
  let base := definition510Equation525PhysicalUnderlyingBase source.1
  let target := definition510Equation525PhysicalForget source
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let indexing := definition510PhysicalCreatedPaperOAtomIndexing two target
  obtain ⟨schedule, ⟨trace⟩⟩ := source.2.2.2
  have paperSupported : paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma
      tau.1 initial indexing ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp supported).1).2
  have one := paperWeight_eq_one_of_ne_zero M boundary.toExactBoundary hd positive parameters.Lambda
    parameters.Gamma tau.1 initial indexing paperSupported
  have canonicalSupported : paperWeight M
      (definition57ExactCanonicalCarrierBoundary_of_labels M boundary.clusters.globalDeletion
        (definition510CreationTrace_labelBounds M trace) (definition510CreationTrace_labelInjective M trace))
      hd positive parameters.Lambda parameters.Gamma tau.1 initial indexing ≠ 0 := by
    change paperWeight _ _ _ _ _ _ _ _ _ ≠ 0 at paperSupported
    rw [definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target
      (definition510CreationTrace_labelBounds M trace)] at paperSupported
    exact paperSupported
  obtain ⟨components, interactions⟩ := creationTrace_paperWeight_ne_zero_originalSupport base M trace
    boundary.clusters.globalDeletion hd positive parameters.Lambda parameters.Gamma tau initial indexing canonicalSupported
  have selected : (∏ overlap ∈ source.2.1.1, definition57PropositionIndicator
      (PossibleOverlapInteraction base hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial)) = 1 := by
    apply Finset.prod_eq_one
    intro overlap member
    exact (definition57PropositionIndicator_eq_one_iff _).mpr (interactions overlap member)
  change (-1 : ℝ) ^ source.2.1.1.card *
      paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma tau.1 initial indexing * _ = _
  rw [one, actualPenroseForestWeight, components, selected, mul_one, one_mul]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
