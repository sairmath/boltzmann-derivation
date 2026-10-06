module

public import Boltzmann.HardSphere.Section5CanonicalPossibleOverlapInteractions
public import Boltzmann.HardSphere.Section5ActualPossibleOverlapProduct

/-!
# The original possible-overlap weight on selected C components

Retain the same complete edge correspondence with both endpoint-selection
conditions. The existing actual (5.9) identifies the selected overlap
product with the selected original pair-union conditions. Unselected
factors are the multiplicative identity, including the empty selection.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (selected : Definition55ComponentLabel (definition55AmbientComponentCount base) → Prop)
  (tau : PositiveLayerWidth)

/-- The actual original BODY and pair-union support on selected components. -/
def selectedOriginalComponentConditions (initial : Definition51FullConfiguration d N) : Prop :=
  (∀ index, selected index → actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
    ((definition55CanonicalIndexedComponentFamily base).component index) initial) ∧
  ∀ first second, selected first → selected second → ∀ different : first ≠ second,
    NoCrossCollision hd positive Lambda Gamma tau.1
      ((definition55CanonicalIndexedComponentFamily base).pair first second different) initial

private abbrev edgeIndex (edge : base.1.data.incidence.Edge) :=
  definition510Equation527ComponentIndexOfEdge (definition55CanonicalIndexedComponentFamily base) edge

private def selectedOverlapSupport (initial : Definition51FullConfiguration d N) : Prop :=
  (∀ index, selected index → actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
    ((definition55CanonicalIndexedComponentFamily base).component index) initial) ∧
  ∀ overlap : Definition510PossibleOverlap base,
    selected (edgeIndex base overlap.firstEdge) → selected (edgeIndex base overlap.secondEdge) →
      ¬ PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial

/-- Actual (5.9), with both ORIGINAL endpoints constrained to the selected
region. The existing complete carrier comparison supplies every edge. -/
theorem ae_selectedConditions_iff_noPossibleOverlapInteraction :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      selectedOriginalComponentConditions base hd positive Lambda Gamma selected tau initial ↔
        selectedOverlapSupport base hd positive Lambda Gamma selected tau initial := by
  let family := definition55CanonicalIndexedComponentFamily base
  have pairs : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ first second (different : first ≠ second),
        ∀ context : EdgeContext hd positive Lambda Gamma tau.1 (family.pair first second different) initial,
          NoCrossCollision hd positive Lambda Gamma tau.1 (family.pair first second different) initial ↔
            ∀ firstEdge secondEdge, EdgeNoninteraction context firstEdge secondEdge := by
    apply ae_all_iff.mpr
    intro first
    apply ae_all_iff.mpr
    intro second
    by_cases different : first ≠ second
    · filter_upwards [ae_noCrossCollision_iff_all_edgeNoninteractions hd positive Lambda Gamma tau.1
        (family.pair first second different)] with initial equivalent
      intro _ context
      exact equivalent context
    · exact Filter.Eventually.of_forall (fun _ impossible => (different impossible).elim)
  filter_upwards [pairs] with initial pairEvents
  constructor
  · rintro ⟨events, noCross⟩
    refine ⟨events, ?_⟩
    intro overlap firstSelected secondSelected active
    obtain ⟨first, second, firstMember, secondMember, different, context, firstEdge, secondEdge, interaction⟩ :=
      (exists_selectedComponentEdgeInteraction_iff_exists_selectedPossibleOverlap
        base hd positive Lambda Gamma tau.1 initial selected).mpr ⟨overlap, firstSelected, secondSelected, active⟩
    exact interaction ((pairEvents first second different context).mp
      (noCross first second firstMember secondMember different) firstEdge secondEdge)
  · rintro ⟨events, absent⟩
    refine ⟨events, ?_⟩
    intro first second firstMember secondMember different
    let context : EdgeContext hd positive Lambda Gamma tau.1 (family.pair first second different) initial :=
      ⟨Classical.choice (events first firstMember), Classical.choice (events second secondMember)⟩
    apply (pairEvents first second different context).mpr
    intro firstEdge secondEdge
    by_contra interaction
    obtain ⟨overlap, firstSelected, secondSelected, active⟩ :=
      (exists_selectedComponentEdgeInteraction_iff_exists_selectedPossibleOverlap
        base hd positive Lambda Gamma tau.1 initial selected).mp
          ⟨first, second, firstMember, secondMember, different, context, firstEdge, secondEdge, interaction⟩
    exact absent overlap firstSelected secondSelected active

/-- The same original BODY and internal overlap factors, with unselected
indices contributing one and each actual possible overlap counted once. -/
def actualSelectedPossibleOverlapWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  (∏ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
    if selected index then
      if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial then (1 : ℝ) else 0
    else 1) *
  ∏ overlap : Definition510PossibleOverlap base,
    if selected (edgeIndex base overlap.firstEdge) ∧ selected (edgeIndex base overlap.secondEdge) then
      possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau.1 overlap initial else 1

private theorem selectedWeight_eq_indicator (initial : Definition51FullConfiguration d N) :
    actualSelectedPossibleOverlapWeight base hd positive Lambda Gamma selected tau initial =
      if selectedOverlapSupport base hd positive Lambda Gamma selected tau initial then 1 else 0 := by
  have body (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) :
      (if selected index then
        if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
          ((definition55CanonicalIndexedComponentFamily base).component index) initial then (1 : ℝ) else 0
        else 1) =
      if selected index → actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial then 1 else 0 := by
    by_cases member : selected index <;> simp only [member, ite_true, ite_false, true_implies, false_implies]
  have factor (overlap : Definition510PossibleOverlap base) :
      (if selected (edgeIndex base overlap.firstEdge) ∧ selected (edgeIndex base overlap.secondEdge) then
        possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau.1 overlap initial else 1) =
      if selected (edgeIndex base overlap.firstEdge) → selected (edgeIndex base overlap.secondEdge) →
        ¬ PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial then (1 : ℝ) else 0 := by
    by_cases first : selected (edgeIndex base overlap.firstEdge)
    · by_cases second : selected (edgeIndex base overlap.secondEdge)
      · by_cases active : PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial <;>
          simp only [first, second, active, possibleOverlapNoninteractionFactor,
            definition57PropositionIndicator, true_and, true_implies, ite_true, ite_false,
            not_true_eq_false, not_false_eq_true, sub_self, sub_zero]
      · simp only [second, and_false, ite_false, false_implies, implies_true, ite_true]
    · simp only [first, false_and, ite_false, false_implies, ite_true]
  unfold actualSelectedPossibleOverlapWeight selectedOverlapSupport
  simp only [body, factor, definition55_finiteIndicatorProduct_eq_indicator_forall]
  by_cases components : ∀ index, selected index → actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
      ((definition55CanonicalIndexedComponentFamily base).component index) initial
  · by_cases overlaps : ∀ overlap : Definition510PossibleOverlap base,
        selected (edgeIndex base overlap.firstEdge) → selected (edgeIndex base overlap.secondEdge) →
          ¬ PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial
    · rw [ite_eq_left components, ite_eq_left overlaps, ite_eq_left ⟨components, overlaps⟩, one_mul]
    · rw [ite_eq_left components, ite_eq_right overlaps, ite_eq_right (fun both => overlaps both.2), one_mul]
  · rw [ite_eq_right components, zero_mul, ite_eq_right (fun both => components both.1)]

/-- The entire original selected multiplier is the actual selected BODY
and no-cross indicator on one input conull set, in either forest regime. -/
theorem ae_selectedPossibleOverlapWeight_eq_conditionsIndicator :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualSelectedPossibleOverlapWeight base hd positive Lambda Gamma selected tau initial =
        if selectedOriginalComponentConditions base hd positive Lambda Gamma selected tau initial then 1 else 0 := by
  filter_upwards [ae_selectedConditions_iff_noPossibleOverlapInteraction base hd positive Lambda Gamma selected tau]
    with initial equivalent
  rw [selectedWeight_eq_indicator, ← propext equivalent]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
