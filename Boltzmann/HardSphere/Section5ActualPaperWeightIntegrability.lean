module

public import Boltzmann.HardSphere.Section5ActualInteractionMeasurability
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight
public import Boltzmann.HardSphere.Section5ActualBodyWeightedIntegrability

/-!
# Measurability and input integrability of the complete actual paper weight

Original O-contact times have measurable readers on one ambient conull
set. The actual joined-pair factors and the literal original order then
give the full ordered-contact event. Multiplying by the actual BODY factor
proves measurability and L1 input weighting for all three factors of (5.10).
This does not assert an infinite-sector interchange or the remaining
whole-to-piece reverse support theorem.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section
attribute [local instance] Fintype.ofFinite

/-- Measurable times read every genuine O-contact realization on one
original-input conull set, before any realization is chosen. -/
theorem exists_measurable_actualPaperOverlapTimes
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (tau : PositiveLayerWidth) (indexing : Definition57ExactPaperOAtomIndexing M) :
    ∃ reader : Definition51FullConfiguration d N → (Definition57LayerOAtom M → ℝ≥0),
      Measurable reader ∧ ∀ᵐ initial ∂(volume : Measure (Definition51FullConfiguration d N)),
        ∀ times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau.1 initial indexing,
          reader initial = times.overlapTime := by
  have individual (atom : Definition57LayerOAtom M) :=
    exists_measurable_actualEdgeContact_query hd positive Lambda Gamma tau
      (joinedPairMolecules M boundary (indexing.joinedPair atom))
      (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
      (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
  choose queries measurableQueries reads using individual
  refine ⟨fun initial atom => queries atom initial, measurable_pi_lambda _ measurableQueries, ?_⟩
  filter_upwards [ae_all_iff.mpr reads] with initial reads
  intro times
  funext atom
  exact reads atom (times.interaction atom).context (times.overlapTime atom) (times.actualPrecollision atom)

/-- The original ordered-contact event is null measurable, including all
original joined-pair interactions and the empty O-atom case. -/
theorem nullMeasurableSet_actualPaperOrderedContactEvent
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    NullMeasurableSet {initial | paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 indexing initial} volume := by
  obtain ⟨reader, measurableReader, reads⟩ :=
    exists_measurable_actualPaperOverlapTimes M boundary hd positive Lambda Gamma tau indexing
  have order : MeasurableSet {initial | Definition57OverlapOrderEvent M (reader initial)} := by
    unfold Definition57OverlapOrderEvent
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro first
    apply MeasurableSet.iInter
    intro second
    by_cases precedes : M.molecule.data.incidence.Precedes first.1.1 second.1.1
    · by_cases shares : Definition57OAtomsShareMaximalOvSegment M first second
      · simpa only [precedes, shares, true_implies, Set.iInter_true, Function.comp_def] using
          (measurableSet_lt ((measurable_pi_apply first).comp measurableReader)
            ((measurable_pi_apply second).comp measurableReader))
      · simp only [shares, Set.iInter_false, Set.iInter_univ, MeasurableSet.univ]
    · simp only [precedes, Set.iInter_false, MeasurableSet.univ]
  have pairs : NullMeasurableSet {initial | ∀ pair,
      JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau.1 initial pair} volume := by
    simpa only [Set.setOf_forall] using NullMeasurableSet.iInter
      (fun pair => nullMeasurableSet_actualJoinedPairInteraction M boundary hd positive Lambda Gamma capPositive tau pair)
  apply (pairs.inter order.nullMeasurableSet).congr
  filter_upwards [reads] with initial reads
  apply propext
  change ((∀ pair, JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau.1 initial pair) ∧
    Definition57OverlapOrderEvent M (reader initial)) ↔ _
  constructor
  · rintro ⟨events, order⟩
    obtain ⟨times⟩ := (paperOverlapTimeRealization_nonempty_iff_pairEvents indexing).mpr events
    exact ⟨times, (reads times) ▸ order⟩
  · rintro ⟨times, order⟩
    exact ⟨times.pairEvent, (reads times).symm ▸ order⟩

/-- The complete actual mixed paper weight in (5.10) is AE measurable on
ordinary ambient physical volume, with no remaining measurability premise. -/
theorem aemeasurable_actualPaperWeight
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    AEMeasurable (fun initial => paperWeight M boundary hd positive Lambda Gamma tau.1 initial indexing)
      (volume : Measure (Definition51FullConfiguration d N)) := by
  have event := nullMeasurableSet_actualPaperOrderedContactEvent M boundary hd positive Lambda Gamma capPositive tau indexing
  have indicator : AEMeasurable (fun initial => definition57PropositionIndicator
      (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 indexing initial)) volume := by
    convert (aemeasurable_const : AEMeasurable (fun _ : Definition51FullConfiguration d N => (1 : ℝ)) volume).indicator₀ event using 1
    funext initial
    simp only [Set.indicator_apply, Set.mem_setOf_eq, definition57PropositionIndicator]
  apply ((aemeasurable_clusterSupportIndicator M boundary hd positive Lambda Gamma capPositive tau).mul indicator).congr
  filter_upwards [ae_paperWeight_eq_body_mul_orderedContact M boundary hd positive Lambda Gamma tau.1 indexing]
    with initial same
  exact same.symm

/-- All three original paper factors preserve integrability of every
original signed L1 input density; no retained-output L1 oracle is used here. -/
theorem integrable_actualPaperWeight_mul
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fun initial => paperWeight M boundary hd positive Lambda Gamma tau.1 initial indexing * density initial) volume := by
  apply inputL1.bdd_mul
    (aemeasurable_actualPaperWeight M boundary hd positive Lambda Gamma capPositive tau indexing).aestronglyMeasurable
    (c := 1)
  filter_upwards [ae_paperWeight_eq_body_mul_orderedContact M boundary hd positive Lambda Gamma tau.1 indexing]
    with initial same
  rw [same]
  simp only [clusterSupportIndicator, definition55_finiteIndicatorProduct_eq_indicator_forall]
  unfold definition57PropositionIndicator
  split_ifs <;> norm_num

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
