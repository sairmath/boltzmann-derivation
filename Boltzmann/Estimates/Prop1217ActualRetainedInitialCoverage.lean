module

public import Boltzmann.Estimates.Prop129ActualClauseEight
public import Boltzmann.Estimates.Prop1217ActualHalfSupportCharges

/-!
# Actual initial-link coverage of the retained absent-lower lines

At H0 every retained line already has initial support. At a positive
boundary, a retained line missing the initial-link alternative is an
actual Proposition 12.9(8) exception: cycle and other-boundary alternatives
would persist into the same strict-lower region and violate retention.
The actual Clause 8 count therefore bounds missing support by 2R. No
claim that the selected line itself carries an initial link is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

variable {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

private theorem retained_selected (sel : q1213OriginalHalfUpper M R gamma K)
    {line : M.data.incidence.Line} (member : line ∈ q1217HalfNoneRetained sel) : line ∈ sel.lineSet := by
  unfold q1217HalfNoneRetained at member
  split_ifs at member
  · exact member
  · exact (Finset.mem_sdiff.mp member).1

/-- A retained line lacking initial support is an original molecular
Clause 8 exception at the actual preceding physical boundary. -/
theorem q1217_half_unlinked_subset_single (lowest : M.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper M R gamma K) (layer : AtomLayer M.data.layers.bounds)
    (boundary : sel.boundary = some layer) :
    q1217HalfNoneRetained sel \ q1217HalfLinkedRetained sel ⊆
      M.data.tr129SingleLines M.wellFormed layer (R.atomsThinIio ⟨sel.layerOne, 0⟩) := by
  have adjacent := sel.adjacent
  rw [boundary] at adjacent
  change layer.val + 1 = sel.layerOne.val at adjacent
  have lower := layer.lower_le
  have first : sel.layerOne.val ≠ 1 := by omega
  have before : (⟨sel.layerOne, 0⟩ : ThinLayer M.data.layers.bounds).Le sel.zetaU :=
    Or.inr ⟨rfl, Nat.zero_le _⟩
  have subset : R.atomsThinIio ⟨sel.layerOne, 0⟩ ⊆ R.atomsThinIio sel.zetaU := by
    intro atom inside
    obtain ⟨retained, earlier⟩ := (R.mem_atomsThinIio _ atom).mp inside
    exact (R.mem_atomsThinIio _ atom).mpr ⟨retained, ThinLayer.lt_of_lt_of_le earlier before⟩
  have region : q1213HalfLowerRegion R (layerSelectionLowestThin M.data.layers.bounds) sel.zetaU =
      R.atomsThinIio sel.zetaU := by
    apply Finset.filter_true_of_mem
    intro atom _
    exact layerSelectionLowestThin_le _ _
  intro line missing
  obtain ⟨retained, unlinked⟩ := Finset.mem_sdiff.mp missing
  have selected := retained_selected sel retained
  have crossing := (q1213_boundary_lineSet_subset M R sel.boundary sel.layerOne sel.thinIndex).1 selected
  rw [boundary] at crossing
  apply Finset.mem_filter.mpr
  refine ⟨crossing, ?_⟩
  intro connected
  have larger := M.data.tr129connectedWithin_mono M.wellFormed layer subset connected
  rcases larger with initial | cycle | ⟨other, different, otherCrossing, joined⟩
  · exact unlinked (Finset.mem_filter.mpr ⟨retained, initial⟩)
  · rw [q1217HalfNoneRetained, ite_eq_right first] at retained
    apply (Finset.mem_sdiff.mp retained).2
    apply Finset.mem_filter.mpr
    refine ⟨selected, Or.inl ?_⟩
    rwa [region]
  · rw [q1217HalfNoneRetained, ite_eq_right first] at retained
    apply (Finset.mem_sdiff.mp retained).2
    apply Finset.mem_filter.mpr
    refine ⟨selected, Or.inr ⟨other, ?_, different, ?_⟩⟩
    · rw [boundary]
      exact (M.data.layers.mem_linesCrossingAt layer other).mpr otherCrossing
    · rwa [region]

/-- Actual retained lines have initial-link-within support except for at
most two lines per genuine O-prefix step; H0 needs no exception payment. -/
theorem q1217_actual_half_initial_coverage_steps (source target : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (exactF : MoleculeData.ExactIsFRepresentative parameters source)
    (trace : ODeletionPrefix source.data target.data)
    (view : target.data.layers.Refinement) (empty : view.deleted = ∅)
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target view gamma K) :
    (q1217HalfNoneRetained sel).card ≤ (q1217HalfLinkedRetained sel).card + 2 * trace.stepCount := by
  have lowest : target.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact exactF.1
  cases boundary : sel.boundary with
  | none =>
      have supported : q1217HalfNoneRetained sel ⊆ q1217HalfLinkedRetained sel := by
        intro line retained
        have initial := (q1213_boundary_lineSet_subset target view sel.boundary sel.layerOne sel.thinIndex).1
          (retained_selected sel retained)
        rw [boundary] at initial
        exact Finset.mem_filter.mpr ⟨retained,
          target.data.lineHasInitialLink_implies_formsInitialLinkWithin target.wellFormed _ line
            ((mem_linesWithInitialLink target line).mp initial)⟩
      exact (Finset.card_le_card supported).trans (Nat.le_add_right _ _)
  | some layer =>
      have successor := sel.adjacent
      rw [boundary] at successor
      change layer.val + 1 = sel.layerOne.val at successor
      have missing := (Finset.card_le_card
        (q1217_half_unlinked_subset_single lowest sel layer boundary)).trans
          (q129_actual_clause_eight_steps source target exactF trace view empty layer
            ⟨sel.layerOne, 0⟩ rfl successor.symm)
      have partition := Finset.card_le_card_sdiff_add_card
        (s := q1217HalfNoneRetained sel) (t := q1217HalfLinkedRetained sel)
      omega

/-- The same actual selected-source budget gives at most the paper's
2R missing initial-link alternatives among these retained lines. -/
theorem q1217_actual_half_initial_coverage_rho (source target : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (exactF : MoleculeData.ExactIsFRepresentative parameters source)
    (trace : ODeletionPrefix source.data target.data)
    (chosen : Finset (AtomLayer source.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      source.data.incidence.recollisionNumber source.wellFormed.bondOrientation (source.data.layers.atomsAt layer))
    (view : target.data.layers.Refinement) (empty : view.deleted = ∅)
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target view gamma K) :
    (q1217HalfNoneRetained sel).card ≤ (q1217HalfLinkedRetained sel).card +
      2 * layerSelectionTotalRecollisions target.data.layers target.wellFormed.bondOrientation :=
  (q1217_actual_half_initial_coverage_steps source target exactF trace view empty sel).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (q1213_actual_selected_steps_le_total_recollisions source target exactF trace chosen budget)) _)

end Boltzmann.HardSphere
