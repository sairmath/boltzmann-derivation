module

public import Boltzmann.HardSphere.Section5OriginalSplitForestWeight
public import Boltzmann.HardSphere.Section5RerootedPaperWeight

/-!
# The original source's ordered contacts in the retained block

Keep the original O-atom carrier and all its prescribed order relations.
Its genuine timed selected interactions read through the existing creation
trace. This gives the complete source weight as its original forest weight
times the original order event, and proves that the event is untouched by
the actual discarded flow. No order is discarded or resummed here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal BigOperators
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (M : Definition57OneLayerMolecule ell)
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  (trace : Definition510CreationTrace base G schedule M.molecule)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)

/-- Genuine original selected contacts with the complete original O order.
This is an event on the existing O-atom carrier, not a sum over schedules. -/
def originalOrderedContactEvent (initial : Definition51FullConfiguration d N) : Prop :=
  ∃ times : Definition57LayerOAtom M → ℝ≥0,
    (∀ atom, let overlap := (trace.canonicalTargetOAtomEquivSet atom.1).1
      ∃ context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial,
        EdgeInteraction context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) ∧
          EdgePrecollisionAt context (componentEdge base overlap.firstEdge)
            (componentEdge base overlap.secondEdge) (times atom)) ∧
    Definition57OverlapOrderEvent M times

/-- Exact original timed contacts are exactly the ordered realizations at
the trace's existing paper boundary, with every contact time unchanged. -/
theorem originalOrderedContactEvent_iff_paper
    (initial : Definition51FullConfiguration d N) (indexing : Definition57ExactPaperOAtomIndexing M) :
    originalOrderedContactEvent base M trace hd positive Lambda Gamma tau initial ↔
      ∃ times : PaperOverlapTimeRealization M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma tau initial indexing,
        Definition57OverlapOrderEvent M times.overlapTime := by
  constructor
  · rintro ⟨times, contacts, ordered⟩
    have paper (atom : Definition57LayerOAtom M) :=
      (creationTrace_joinedPairTimedEvent_iff base M trace hd positive Lambda Gamma tau initial
        indexing atom (times atom)).mpr (contacts atom)
    exact ⟨{
      interaction := fun atom => ⟨Classical.choose (paper atom), (Classical.choose_spec (paper atom)).1⟩
      overlapTime := times
      actualPrecollision := fun atom => (Classical.choose_spec (paper atom)).2 }, ordered⟩
  · rintro ⟨times, ordered⟩
    refine ⟨times.overlapTime, ?_, ordered⟩
    intro atom
    exact (creationTrace_joinedPairTimedEvent_iff base M trace hd positive Lambda Gamma tau initial
      indexing atom (times.overlapTime atom)).mp
      ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩

/-- The original order event includes every genuine selected interaction. -/
theorem originalOrderedContactEvent_selected
    {initial : Definition51FullConfiguration d N}
    (ordered : originalOrderedContactEvent base M trace hd positive Lambda Gamma tau initial)
    (overlap : Definition510PossibleOverlap base) (member : overlap ∈ G) :
    PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial := by
  obtain ⟨times, contacts, _⟩ := ordered
  let atom := M.layerOAtom (trace.canonicalTargetOAtomEquivSet.symm ⟨overlap, member⟩)
  obtain ⟨context, interaction, _⟩ := contacts atom
  have active : PossibleOverlapInteraction base hd positive Lambda Gamma tau
      (trace.canonicalTargetOAtomEquivSet atom.1).1 initial := ⟨context, interaction⟩
  have tag : (trace.canonicalTargetOAtomEquivSet atom.1).1 = overlap :=
    congrArg Subtype.val (trace.canonicalTargetOAtomEquivSet.apply_symm_apply ⟨overlap, member⟩)
  rwa [tag] at active

/-- The total paper weight is the original component BODY product times
its exact ordered-contact event on one input conull set. -/
theorem ae_tracePaperWeight_eq_body_mul_order
    (width : PositiveLayerWidth) (indexing : Definition57ExactPaperOAtomIndexing M) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight M (definition510CreationTrace_carrierBoundary M trace)
          hd positive Lambda Gamma width.1 initial indexing =
        actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma width initial *
          definition57PropositionIndicator
            (originalOrderedContactEvent base M trace hd positive Lambda Gamma width.1 initial) := by
  let boundary := definition510CreationTrace_carrierBoundary M trace
  filter_upwards [ae_paperWeight_eq_atRealization M boundary hd positive Lambda Gamma width.1 indexing]
    with initial read
  have body := creationTrace_clusterSupport_eq_components base M trace hd positive Lambda Gamma width initial
  by_cases ordered : originalOrderedContactEvent base M trace hd positive Lambda Gamma width.1 initial
  · obtain ⟨times, order⟩ :=
      (originalOrderedContactEvent_iff_paper base M trace hd positive Lambda Gamma width.1 initial indexing).mp ordered
    rw [read times]
    have pairs : (∏ pair, definition57PropositionIndicator
        (JoinedPairInteractionEvent M boundary hd positive Lambda Gamma width.1 initial pair)) = 1 := by
      apply Finset.prod_eq_one
      intro pair _
      exact (definition57PropositionIndicator_eq_one_iff _).mpr (times.pairEvent pair)
    change clusterSupportIndicator M boundary hd positive Lambda Gamma width.1 initial * _ * _ = _
    rw [pairs, (definition57PropositionIndicator_eq_one_iff _).mpr order,
      (definition57PropositionIndicator_eq_one_iff _).mpr ordered, mul_one, mul_one, mul_one]
    exact body
  · rw [(definition57PropositionIndicator_eq_zero_iff _).mpr ordered, mul_zero]
    by_cases existsTimes : Nonempty
        (PaperOverlapTimeRealization M boundary hd positive Lambda Gamma width.1 initial indexing)
    · obtain ⟨times⟩ := existsTimes
      have noOrder : ¬ Definition57OverlapOrderEvent M times.overlapTime := fun order =>
        ordered ((originalOrderedContactEvent_iff_paper base M trace hd positive Lambda Gamma
          width.1 initial indexing).mpr ⟨times, order⟩)
      rw [read times, paperWeightAtRealization,
        (definition57PropositionIndicator_eq_zero_iff _).mpr noOrder, mul_zero]
    · exact dite_eq_right existsTimes

variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The original order event of this literal physical source. -/
def sourceOrderedContactEvent
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) : Prop :=
  originalOrderedContactEvent (definition510Equation525PhysicalUnderlyingBase split.source.1)
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
      (definition510Equation525PhysicalForget split.source)) split.trace hd positive
    parameters.Lambda parameters.Gamma tau initial

/-- The complete SOURCE weight, including its chronological restriction,
is the forest weight times the exact original order event. -/
theorem ae_physicalSourceWeight_eq_forest_mul_order
    (width : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      physicalSourceWeight hd positive split.two_le_Lambda width.1 split.source initial =
        actualPenroseForestWeight (definition510Equation525PhysicalUnderlyingBase split.source.1)
          hd positive parameters.Lambda parameters.Gamma width s_le_N split.two_le_Lambda
          split.source.2.1 initial *
            definition57PropositionIndicator (sourceOrderedContactEvent hd positive width.1 split initial) := by
  let base := definition510Equation525PhysicalUnderlyingBase split.source.1
  let target := definition510Equation525PhysicalForget split.source
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let bounds := definition510CreationTrace_labelBounds M split.trace
  let injective := definition510CreationTrace_labelInjective M split.trace
  let indexing := definition510PhysicalCreatedPaperOAtomIndexing split.two_le_Lambda target
  have canonical := definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target bounds
  filter_upwards [ae_canonicalDeletion_paperWeight_eq M boundary.clusters.globalDeletion
    split.trace.allODeletedCMolecule bounds injective split.trace.target_labelSet_eq_full
    hd positive parameters.Lambda parameters.Gamma width.1 indexing,
    ae_tracePaperWeight_eq_body_mul_order base M split.trace hd positive
      parameters.Lambda parameters.Gamma width indexing] with initial changeDeletion bodyOrder
  have paper : paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma
      width.1 initial indexing = actualCanonicalComponentIndicatorProduct base hd positive
      parameters.Lambda parameters.Gamma width initial *
        definition57PropositionIndicator (sourceOrderedContactEvent hd positive width.1 split initial) := by
    rw [canonical]
    exact changeDeletion.trans bodyOrder
  change (-1 : ℝ) ^ split.source.2.1.1.card *
    paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma width.1 initial indexing * _ = _
  rw [paper]
  by_cases ordered : sourceOrderedContactEvent hd positive width.1 split initial
  · have selected : (∏ overlap ∈ split.source.2.1.1, definition57PropositionIndicator
        (PossibleOverlapInteraction base hd positive parameters.Lambda parameters.Gamma width.1 overlap initial)) = 1 := by
      apply Finset.prod_eq_one
      intro overlap member
      exact (definition57PropositionIndicator_eq_one_iff _).mpr
        (originalOrderedContactEvent_selected base M split.trace hd positive parameters.Lambda parameters.Gamma
          width.1 ordered overlap member)
    rw [(definition57PropositionIndicator_eq_one_iff _).mpr ordered, actualPenroseForestWeight, selected]
    ring
  · rw [(definition57PropositionIndicator_eq_zero_iff _).mpr ordered]
    ring

/-- Every original O clock and its full ordering survive discarded
geometric evolution, in both the regular and error regimes. -/
theorem sourceOrderedContactEvent_discardedFlow
    (width : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    sourceOrderedContactEvent hd positive tau split
        (sourceDiscardedGeometricFlow hd positive width split.source query initial) ↔
      sourceOrderedContactEvent hd positive tau split initial := by
  let base := definition510Equation525PhysicalUnderlyingBase split.source.1
  let data := definition510RootedTruncatedPenroseData base s_le_N
  unfold sourceOrderedContactEvent originalOrderedContactEvent
  apply exists_congr
  intro times
  apply and_congr
  · apply forall_congr'
    intro atom
    let overlap := (split.trace.canonicalTargetOAtomEquivSet atom.1).1
    have endpoints := data.selectionForest_edge_endpoints_mem_rootedComponentUnion parameters.Lambda
      (definition510PossibleOverlapSet base) split.source.2.1
      (split.trace.canonicalTargetOAtomEquivSet atom.1).2
      (show data.EdgeJoins overlap
        (base.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
        (base.1.data.incidence.moleculeComponentOfEdge overlap.secondEdge) from rfl)
    exact existsTimedEdgeInteraction_input_congr hd positive parameters.Lambda parameters.Gamma tau
      (possibleOverlapMolecules base overlap)
      (sourceDiscardedGeometricFlow_retainedEdge hd positive width split.source overlap.firstEdge endpoints.1 query initial)
      (sourceDiscardedGeometricFlow_retainedEdge hd positive width split.source overlap.secondEdge endpoints.2 query initial)
      (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) (times atom)
  · exact Iff.rfl

/-- The literal retained forest block with this source's original order
condition, including sign, selected interactions and complete AL-prime. -/
def sourceRetainedOrderedFactor
    (width : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  sourceRetainedForestFactor hd positive width split.source split.two_le_Lambda initial *
    definition57PropositionIndicator (sourceOrderedContactEvent hd positive width.1 split initial)

/-- The actual complete source weight separates with its original order
factor in the retained block, on one original-input conull set. -/
theorem ae_physicalSourceWeight_eq_ordered_retained_mul_discarded
    (width : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      physicalSourceWeight hd positive split.two_le_Lambda width.1 split.source initial =
        sourceRetainedOrderedFactor hd positive width split initial *
          sourceDiscardedForestFactor hd positive width split.source initial := by
  filter_upwards [ae_physicalSourceWeight_eq_forest_mul_order hd positive width split]
    with initial weight
  rw [weight, actualPenroseForestWeight_eq_retained_mul_discarded hd positive width split.source]
  unfold sourceRetainedOrderedFactor
  ring

/-- In the regular regime the complete ordered retained factor is local
under the actual discarded subproduct, pointwise on every input. -/
theorem sourceRetainedOrderedFactor_discardedFlow
    (width : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall
        parameters.Lambda split.source.2.1.1)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    sourceRetainedOrderedFactor hd positive width split
        (sourceDiscardedGeometricFlow hd positive width split.source query initial) =
      sourceRetainedOrderedFactor hd positive width split initial := by
  unfold sourceRetainedOrderedFactor
  rw [sourceRetainedForestFactor_discardedFlow hd positive width split small query initial,
    propext (sourceOrderedContactEvent_discardedFlow hd positive width.1 width split query initial)]

/-- The complete actual regular SOURCE operator, including its original
O order, equals its ordered retained block composed with the full discarded
block. ONE OUTPUT conull set precedes ALL densities; complete geometric raw
fibers are finite. This is the source-level (5.28) factorization, before
identification with an independently constructed intrinsic retained operator. -/
theorem ae_physicalSourceClassOperator_eq_ordered_retained_comp_discarded
    (width : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall
        parameters.Lambda split.source.2.1.1) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalSourceClassOperator hd positive split.two_le_Lambda width
            (definition510Equation525PhysicalExtensionalSourceClass split.source) density output =
          phaseFiberSumReal (sourceRetainedGeometricFlow hd positive width split.source width.1)
            (fun intermediate => sourceRetainedOrderedFactor hd positive width split intermediate *
              phaseFiberSumReal (sourceDiscardedGeometricFlow hd positive width split.source width.1)
                (fun initial => sourceDiscardedForestFactor hd positive width split.source initial * density initial)
                intermediate) output := by
  let family := definition55CanonicalIndexedComponentFamily
    (definition510Equation525PhysicalUnderlyingBase split.source.1)
  let product := componentGeometricProductFlow hd positive width family width.1
  let good := fun initial => physicalSourceWeight hd positive split.two_le_Lambda width.1 split.source initial =
    sourceRetainedOrderedFactor hd positive width split initial *
      sourceDiscardedForestFactor hd positive width split.source initial
  have goodAE : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume, good initial :=
    ae_physicalSourceWeight_eq_ordered_retained_mul_discarded hd positive width split
  have null : volume (product '' {initial | ¬ good initial}) = 0 :=
    volume_componentGeometricProduct_image_eq_zero hd positive width family width.1 _ (ae_iff.mp goodAE)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null,
    ae_physicalSourceClassOperator_eq_originalGeometricRaw hd positive split.two_le_Lambda width split.source]
    with output avoids read
  intro density
  have weighted : phaseFiberSumReal product
      (fun initial => physicalSourceWeight hd positive split.two_le_Lambda width.1 split.source initial * density initial)
      output = phaseFiberSumReal product
        (fun initial => (sourceRetainedOrderedFactor hd positive width split initial *
          sourceDiscardedForestFactor hd positive width split.source initial) * density initial) output := by
    apply tsum_congr
    intro initial
    have same : good initial.1 := by
      by_contra bad
      exact avoids ⟨initial.1, bad, initial.2⟩
    exact congrArg (fun weight : ℝ => weight * density initial.1) same
  rw [read density]
  change phaseFiberSumReal product
    (fun initial => physicalSourceWeight hd positive split.two_le_Lambda width.1 split.source initial * density initial) output = _
  rw [weighted]
  dsimp only [product]
  rw [componentGeometricProduct_partition hd positive width family (sourceRetainedComponentIndices split.source)]
  change phaseFiberSumReal
    (sourceRetainedGeometricFlow hd positive width split.source width.1 ∘
      sourceDiscardedGeometricFlow hd positive width split.source width.1) _ output = _
  rw [phaseFiberSumReal_comp _ _
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive width split.source width.1 point).2)
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive width split.source width.1 point).1)]
  apply tsum_congr
  intro intermediate
  change (∑' initial : {initial // sourceDiscardedGeometricFlow hd positive width split.source width.1 initial = intermediate.1},
    (sourceRetainedOrderedFactor hd positive width split initial.1 *
      sourceDiscardedForestFactor hd positive width split.source initial.1) * density initial.1) =
    sourceRetainedOrderedFactor hd positive width split intermediate.1 *
      ∑' initial : {initial // sourceDiscardedGeometricFlow hd positive width split.source width.1 initial = intermediate.1},
        sourceDiscardedForestFactor hd positive width split.source initial.1 * density initial.1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro initial
  have retained := sourceRetainedOrderedFactor_discardedFlow hd positive width split small width.1 initial.1
  rw [initial.2] at retained
  rw [retained]
  ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
