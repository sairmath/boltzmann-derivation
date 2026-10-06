module

public import Boltzmann.Estimates.Prop1215HalfThinNumericSource
public import Boltzmann.Estimates.Prop1213ActualUpperNumeric
public import Boltzmann.Estimates.Prop1213ActualClosedNumeric
public import Boltzmann.Estimates.Prop1213ActualMiddleNumeric
public import Boltzmann.Estimates.Prop1215ActualFourSourceBudget
public import Boltzmann.Estimates.Prop1213ActualHalfRootOuterBudget

/-!
# Actual component budgets from the proved thin numerical inputs

Replay the original root/upper/closed/middle component proofs and the
literal eta minimum argument. Only the five elementary original source
charges are used; they are produced by the corrected-half adapter. The
outside and isolated counts pay the same actual Option 1 inner prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

section Eta
variable {M : RawIncidence} {data : LayerData M} {hbond : M.BondOrientationWellFormed}
  {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
def q1215Thin_b1213EtaGood (sel : q1215ThinChoice data hbond Rf gamma K)
    (eta : ThinLayer data.bounds) : Prop :=
  layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU =
      Rf.atomsThinIcc eta sel.upper.zetaZero ∧
    (sel.upper.vStar eta : ℝ) ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ)

def q1215Thin_b1213HasEta (sel : q1215ThinChoice data hbond Rf gamma K) : Prop :=
  ∃ eta : ThinLayer data.bounds, q1215Thin_b1213EtaGood sel eta

theorem q1215Thin_b1213EtaData_some (sel : q1215ThinChoice data hbond Rf gamma K)
    (z : ThinLayer data.bounds) (hz : sel.zetaD = some z)
    (eta : ThinLayer data.bounds) (hindex : eta.index < gamma + 2)
    (hgt : z.Lt eta) (hle : eta.Le sel.upper.zetaZero)
    (hmiddle : layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU =
      Rf.atomsThinIcc eta sel.upper.zetaZero) :
    q1215Thin_b1213HasEta sel := by
  refine ⟨eta, hmiddle, ?_⟩
  have hthird : sel.rhoThird = sel.upper.vStar z := by
    unfold q1215ThinChoice.rhoThird
    rw [hz]
  rw [hthird]
  exact le_of_lt (lt_of_lt_of_le (sel.v_lt z hz eta hindex hgt hle)
    (q1215_thin_v_chain sel z hz eta hindex hgt))

theorem q1215Thin_b1213EtaData_of_middle_empty
    (sel : q1215ThinChoice data hbond Rf gamma K)
    (hempty : layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU = ∅) :
    q1215Thin_b1213HasEta sel := by
  classical
  have hIcc : Rf.atomsThinIcc sel.upper.zetaU sel.upper.zetaZero = ∅ := by
    refine Finset.eq_empty_of_forall_notMem ?_
    intro a ha
    rw [Rf.mem_atomsThinIcc] at ha
    exact ThinLayer.lt_irrefl sel.upper.zetaU
      (ThinLayer.lt_of_le_of_lt (ThinLayer.le_trans ha.2.1 ha.2.2)
        sel.upper.zetaZero_lt)
  refine ⟨sel.upper.zetaU, by rw [hempty, hIcc], ?_⟩
  have hzero : sel.upper.vStar sel.upper.zetaU = 0 := by
    rw [q1215ThinUpper.vStar, definition1212VStar, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hbad
    have hmeet : M.LineIntersectsAtomSet
        (Rf.atomsThinIcc sel.upper.zetaU sel.upper.zetaZero) p := by
      rcases hbad with hcyc | ⟨q, _, _, hconn⟩
      · exact ⟨hcyc.choose.1, hcyc.choose.2, hcyc.choose_spec.1⟩
      · exact LinesConnectedVia.first_intersects M _ hconn
    obtain ⟨a, ha, -⟩ := hmeet
    rw [hIcc] at ha
    exact absurd ha (Finset.notMem_empty a)
  rw [hzero, Nat.cast_zero]
  exact mul_nonneg
    (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive)
    (Nat.cast_nonneg _)

theorem q1215Thin_b1213Isolated_le_closedBelow
    (sel : q1215ThinChoice data hbond Rf gamma K) :
    layerSelectionIsolatedComponentNumber M
        (layerSelectionAtZetaD Rf sel.zetaD)
        (Rf.atomsAtThin sel.upper.zetaU ∪
          layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU) ≤
      M.bondComponentNumber
        (layerSelectionClosedBelow Rf sel.zetaD sel.upper.zetaU) := by
  have hlt : ∀ z : ThinLayer data.bounds, sel.zetaD = some z →
      z.Lt sel.upper.zetaU := fun z hz => ThinLayer.lt_of_le_of_lt (sel.zetaD_le z hz) sel.upper.zetaZero_lt
  have hAB : layerSelectionAtZetaD Rf sel.zetaD ⊆
      layerSelectionClosedBelow Rf sel.zetaD sel.upper.zetaU := by
    cases hzd : sel.zetaD with
    | none =>
        rw [b1213AtZetaD_none]
        exact Finset.empty_subset _
    | some z =>
        rw [b1213AtZetaD_some, b1213ClosedBelow_some]
        exact Rf.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl z)
          (ThinLayer.le_of_lt (hlt z hzd))
  refine M.b1213Isolated_le hAB ?_
  intro b hb hnot
  rw [b1213ClosedBelow_eq Rf sel.zetaD sel.upper.zetaU hlt, Finset.mem_union,
    Finset.mem_union] at hb
  rcases hb with h | h | h
  · exact Finset.mem_union_right _ h
  · exact absurd h hnot
  · exact Finset.mem_union_left _ h


end Eta

section Prop1213ActualEta
theorem q1215Thin_q1213_actual_has_eta_of_some
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (gamma : ℕ) (K : LayerSelectionConstants)
    (sel : q1215ThinChoice data.layers wf.bondOrientation R gamma K)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (lower : ThinLayer data.layers.bounds) (chosen : sel.zetaD = some lower) :
    q1215Thin_b1213HasEta sel := by
  classical
  let candidates : Finset (ThinLayer data.layers.bounds) :=
    (layerSelectionAdmissibleThin data.layers.bounds gamma).filter
      (fun thin => lower.Lt thin ∧ thin.Le sel.upper.zetaZero)
  have contains : ∀ atom : data.incidence.Atom, lower.Lt (R.thinLayer atom) →
      (R.thinLayer atom).Lt sel.upper.zetaU → R.thinLayer atom ∈ candidates := by
    intro atom above below
    have index : (R.thinLayer atom).index < gamma + 2 := by
      change R.index atom < gamma + 2
      have bounded := cap atom
      omega
    exact Finset.mem_filter.mpr
      ⟨(layerSelection_mem_admissibleThin data.layers.bounds gamma _).mpr index,
        above, layerSelection_le_zetaZero_of_lt sel.upper.layerBelow_succ index below⟩
  by_cases nonempty : candidates.Nonempty
  · obtain ⟨eta, member, minimum⟩ := Finset.exists_min_image candidates
      (fun thin : ThinLayer data.layers.bounds => layerSelectionThinCount data.layers.bounds gamma thin) nonempty
    have selected := Finset.mem_filter.mp member
    have index : eta.index < gamma + 2 :=
      (layerSelection_mem_admissibleThin data.layers.bounds gamma eta).mp selected.1
    apply q1215Thin_b1213EtaData_some sel lower chosen eta index selected.2.1 selected.2.2
    rw [chosen, b1213Middle_some]
    ext atom
    rw [R.mem_atomsThinIoo, R.mem_atomsThinIcc]
    constructor
    · rintro ⟨retained, above, below⟩
      have admissible := contains atom above below
      refine ⟨retained, ?_, (Finset.mem_filter.mp admissible).2.2⟩
      by_contra tooLow
      have earlier : (R.thinLayer atom).Lt eta := by
        by_contra notEarlier
        exact tooLow ((ThinLayer.not_lt_iff_le (R.thinLayer atom) eta).mp notEarlier)
      exact absurd (layerSelectionThinCount_lt data.layers.bounds gamma earlier index)
        (not_lt.mpr (minimum _ admissible))
    · rintro ⟨retained, above, below⟩
      exact ⟨retained, ThinLayer.lt_of_lt_of_le selected.2.1 above,
        ThinLayer.lt_of_le_of_lt below sel.upper.zetaZero_lt⟩
  · apply q1215Thin_b1213EtaData_of_middle_empty sel
    rw [chosen, b1213Middle_some]
    apply Finset.eq_empty_of_forall_notMem
    intro atom member
    have middle := (R.mem_atomsThinIoo lower sel.upper.zetaU atom).mp member
    exact nonempty ⟨R.thinLayer atom, contains atom middle.2.1 middle.2.2⟩

end Prop1213ActualEta

section Prop1213ActualUpperNumeric
theorem q1215Thin_q1213_actual_selected_upper_component_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel) :
    (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have steps := q1213_actual_selected_steps_le_total_recollisions M N member trace chosen budget
  have coarse : N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers sel.upper.layerOne +
        (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
    have scale : layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation ≤
        (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation :=
      Nat.le_mul_of_pos_left _ (by omega)
    rcases Nat.eq_zero_or_pos sel.upper.thinIndex with isZero | isPositive
    · let original := AtomLayer.cast trace.bounds_eq.symm sel.upper.layerOne
      have same : AtomLayer.cast trace.bounds_eq original = sel.upper.layerOne := by
        apply Subtype.ext
        simp only [original, AtomLayer.val_cast]
      have fiber := zero original
      have physical := q1213_actual_prefix_physical_components_le_crossings_add_steps M N member trace original
      rw [same] at fiber physical
      change N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨sel.upper.layerOne, sel.upper.thinIndex⟩) ≤ _
      rw [isZero]
      omega
    · have fiber := positive sel.upper.layerOne sel.upper.thinIndex isPositive
      have total := b1213LayerRecollisions_le_total N.wellFormed.bondOrientation sel.upper.layerOne
      exact fiber.trans (total.trans (scale.trans (Nat.le_add_left _ _)))
  have castBound : (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
        (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) := by
    exact_mod_cast coarse
  apply b1213Target K sel.rhoThird (m := 2) (by norm_num)
  calc
    _ ≤ _ := castBound
    _ ≤ K.cFive⁻¹ * (sel.rhoThird : ℝ) + K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
      add_le_add (inputs.crossing) (inputs.thin)
    _ = _ := (two_mul _).symm

end Prop1213ActualUpperNumeric

section Prop1213ActualClosedNumeric
theorem q1215Thin_q1213_actual_selected_closed_component_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower) :
    (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have belowZero : ∀ z, sel.zetaD = some z → z.Lt (ThinLayer.mk sel.upper.layerOne 0) :=
    inputs.belowPhysical
  have lowerBelow : lower.layer.val ≤ sel.upper.layerBelow.val := by
    have order := belowZero lower selected
    have adjacent := sel.upper.layerBelow_succ
    change lower.layer.val < sel.upper.layerOne.val ∨
      (lower.layer.val = sel.upper.layerOne.val ∧ lower.index < 0) at order
    omega
  have ascents := q1213_actual_selected_band_PL_ascents M N member trace chosen budget R empty cap parent closed
    positive lower sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne sel.upper.layerBelow_succ rfl lowerBelow sel.upper.lineSet
  have uniqueClosed : N.data.incidence.b1213Remark105 (R.atomsThinIcc lower sel.upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => lower.Le thin ∧ thin.Le sel.upper.zetaU)
      (fun atom => R.mem_atomsThinIcc lower sel.upper.zetaU atom)
      (fun _ _ _ first last low high => ⟨ThinLayer.le_trans first.1 low, ThinLayer.le_trans high last.2⟩)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213ClosedBelow_some] using uniqueClosed
  have pl : N.data.incidence.b1213PLAscent (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) (R.survivingLayer sel.upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213ClosedBelow_some] using ascents.1
  have natBound := N.data.incidence.b1213ComponentNumber_le_layerOne R
    (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) sel.upper.layerBelow sel.upper.layerOne
    (sel.upper.thinIndex + 1) _ unique
    (b1213ThinRange_subset_closedBelow R sel.zetaD sel.upper.layerOne sel.upper.thinIndex belowZero)
    (fun atom member same => b1213closedBelow_layerOne R sel.zetaD sel.upper.layerOne sel.upper.thinIndex atom member same) pl
  have rangeBound := q1213_actual_selected_thin_range_count M N member trace chosen budget R positive zero
    sel.upper.layerOne (sel.upper.thinIndex + 1) (by have bound := sel.upper.thinIndex_le; omega)
  have avoiding : (layerSelectionAvoiding N.data.layers R sel.upper.layerBelow sel.upper.layerOne
      (sel.upper.thinIndex + 1)).card =
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := rfl
  rw [avoiding] at natBound
  have total : N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers sel.upper.layerOne +
      (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      (2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := by omega
  have castBound : (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
      (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) := by
    exact_mod_cast total
  apply b1213Target K sel.rhoThird (m := 4) (by norm_num)
  have crossing := inputs.crossing
  have thin := inputs.thin
  have recollisions := inputs.recollisions
  have shift := inputs.shift
  linarith

end Prop1213ActualClosedNumeric

section Prop1213ActualMiddleNumeric
theorem q1215Thin_q1213_actual_selected_middle_without_Y_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower) :
    (N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  obtain ⟨eta, middleEta, etaBound⟩ := q1215Thin_q1213_actual_has_eta_of_some N.data N.wellFormed R
    parameters.recollisionCap K sel cap lower selected
  have belowZero : ∀ z, sel.zetaD = some z → z.Lt (ThinLayer.mk sel.upper.layerOne 0) :=
    inputs.belowPhysical
  have lowerBelow : lower.layer.val ≤ sel.upper.layerBelow.val := by
    have order := belowZero lower selected
    have adjacent := sel.upper.layerBelow_succ
    change lower.layer.val < sel.upper.layerOne.val ∨
      (lower.layer.val = sel.upper.layerOne.val ∧ lower.index < 0) at order
    omega
  have ascents := q1213_actual_selected_band_PL_ascents M N member trace chosen budget R empty cap parent closed
    positive lower sel.upper.zetaU sel.upper.layerBelow sel.upper.layerOne sel.upper.layerBelow_succ rfl lowerBelow sel.upper.lineSet
  have uniqueMiddle : N.data.incidence.b1213Remark105 (R.atomsThinIoo lower sel.upper.zetaU) :=
    q1213_actual_thin_region_remark105 N.data N.wellFormed R empty parent _
      (fun thin => lower.Lt thin ∧ thin.Lt sel.upper.zetaU)
      (fun atom => R.mem_atomsThinIoo lower sel.upper.zetaU atom)
      (fun _ _ _ first last low high => ⟨ThinLayer.lt_of_lt_of_le first.1 low, ThinLayer.lt_of_le_of_lt high last.2⟩)
  have unique : N.data.incidence.b1213Remark105 (layerSelectionMiddle R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213Middle_some] using uniqueMiddle
  have pl : N.data.incidence.b1213PLAscent
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) (R.survivingLayer sel.upper.layerOne)
      ((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
    simpa only [selected, b1213Middle_some] using ascents.2.2
  have natBound := N.data.incidence.b1213ComponentNumber_sdiffY_le R sel.zetaD sel.upper.zetaU
    eta sel.upper.zetaZero sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex _ middleEta unique
    (b1213ThinRange_subset_middle R sel.zetaD sel.upper.layerOne sel.upper.thinIndex belowZero)
    (fun atom member same => b1213middle_layerOne R sel.zetaD sel.upper.layerOne sel.upper.thinIndex atom member same) pl
  have rangeBound := q1213_actual_selected_thin_range_count M N member trace chosen budget R positive zero
    sel.upper.layerOne sel.upper.thinIndex (by have bound := sel.upper.thinIndex_le; omega)
  have avoiding : (layerSelectionAvoiding N.data.layers R sel.upper.layerBelow sel.upper.layerOne
      (sel.upper.thinIndex + 1)).card =
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) := rfl
  have vCount : definition1212VStar R N.wellFormed.bondOrientation
      (definition1212LineSet N.data.layers R sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex)
      (N.data.layers.linesCrossingAt sel.upper.layerBelow) eta sel.upper.zetaZero = sel.upper.vStar eta := rfl
  have lineSet : definition1212LineSet N.data.layers R sel.upper.layerBelow sel.upper.layerOne sel.upper.thinIndex =
      sel.upper.lineSet := rfl
  rw [avoiding, vCount, lineSet] at natBound
  have total : N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) ≤
      layerSelectionCrossingCount N.data.layers sel.upper.layerOne +
      (parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      (2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation +
      layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) +
      sel.upper.vStar eta := by omega
  have castBound : (N.data.incidence.bondComponentNumber
      (layerSelectionMiddle R sel.zetaD sel.upper.zetaU \
        proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      (layerSelectionCrossingCount N.data.layers sel.upper.layerOne : ℝ) +
      (((parameters.recollisionCap + 2) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (((2 * parameters.recollisionCap + 4) * layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) +
      (layerSelectionUShift N.data.layers R sel.upper.layerBelow sel.upper.layerOne (sel.upper.thinIndex + 1) : ℝ) +
      (sel.upper.vStar eta : ℝ) := by exact_mod_cast total
  apply b1213Target K sel.rhoThird (m := 5) (by norm_num)
  have crossing := inputs.crossing
  have thin := inputs.thin
  have recollisions := inputs.recollisions
  have shift := inputs.shift
  linarith

end Prop1213ActualMiddleNumeric

section Prop1215ActualFourSourceBudget
theorem q1215Thin_q1215_actual_selected_original_cost_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (lower : ThinLayer N.data.layers.bounds) (selected : sel.zetaD = some lower)
    (Y : Finset N.data.incidence.Atom)
    (sourceY : Y = proposition1213Y R N.wellFormed.bondOrientation (N.data.layers.linesCrossingAt sel.upper.layerBelow)
      sel.upper.lineSet (some lower) sel.upper.zetaU) :
    (N.data.incidence.bondComponentNumber
      (q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y).outside : ℝ) +
      (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) ≤
      20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have middleBound := q1215Thin_q1213_actual_selected_middle_without_Y_bound M N member trace chosen budget R empty cap
    parent closed positive zero K sel inputs lower selected
  have closedBound := q1215Thin_q1213_actual_selected_closed_component_bound M N member trace chosen budget R empty cap
    parent closed positive zero K sel inputs lower selected
  have outsideBound : (N.data.incidence.bondComponentNumber
      (q1215_source_thin_setup N.data N.wellFormed R lower sel.upper.zetaU Y).outside : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    change (N.data.incidence.bondComponentNumber (R.atomsThinIoo lower sel.upper.zetaU \ Y) : ℝ) ≤ _
    simpa only [sourceY, selected, b1213Middle_some] using middleBound
  have isolatedNat : N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
      (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ≤
      N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) := by
    simpa only [selected, b1213AtZetaD_some, b1213Middle_some] using q1215Thin_b1213Isolated_le_closedBelow sel
  have isolated : (N.data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
      (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) : ℝ) ≤
      (N.data.incidence.bondComponentNumber (layerSelectionClosedBelow R sel.zetaD sel.upper.zetaU) : ℝ) := by
    exact_mod_cast isolatedNat
  linarith

end Prop1215ActualFourSourceBudget

section Roots
theorem q1215Thin_q1213_actual_half_root_component_bounds
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
 :
    (N.data.incidence.bondComponentNumber R.survivors : ℝ) ≤ 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) ∧
    (N.data.incidence.bondComponentNumber (layerSelectionAboveZetaD R sel.zetaD) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  have roots := inputs.roots
  have recollisions := inputs.recollisions
  have numeric (ground : Finset N.data.incidence.Atom) (lo : AtomLayer N.data.layers.bounds) (cut : ℕ)
      (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo N.data.layers.bounds.top cut) :
      (N.data.incidence.bondComponentNumber ground : ℝ) ≤ 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    have ascent := q1213_actual_selected_PL_ascent M N member trace chosen budget R empty cap closed positive
      ground ∅ lo N.data.layers.bounds.top cut region
    have count := N.data.incidence.b1213ComponentNumber_le_lines_add ground N.data.layers.rootLines _ region.unique
      (wirB1213PLAscentRootLines N.data.incidence ground ∅ _ ascent)
    have castCount : (N.data.incidence.bondComponentNumber ground : ℝ) ≤ (N.data.layers.rootLines.card : ℝ) +
        (((2 * parameters.recollisionCap + 4) *
          layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℕ) : ℝ) := by
      exact_mod_cast count
    apply b1213Target K sel.rhoThird (m := 2) (by norm_num)
    linarith
  have whole := numeric R.survivors N.data.layers.bounds.bottom 0
    (q1213_actual_survivors_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent)
  have tailBound (zeta : ThinLayer N.data.layers.bounds) :
      (N.data.incidence.bondComponentNumber (R.atomsThinIoi zeta) : ℝ) ≤ 10 * K.cFive⁻¹ * (sel.rhoThird : ℝ) :=
    numeric (R.atomsThinIoi zeta) zeta.layer (zeta.index + 1)
      (q1213_actual_upper_tail_ascent_region N.data N.wellFormed R parameters.recollisionCap empty parent zeta)
  refine ⟨whole, tailBound sel.upper.zetaU, ?_⟩
  cases lower : sel.zetaD with
  | none => simpa only [layerSelectionAboveZetaD, lower] using whole
  | some zeta => simpa only [layerSelectionAboveZetaD, lower] using tailBound zeta

theorem q1215Thin_q1215_actual_half_outer_cost_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (K : LayerSelectionConstants)
    (sel : q1215ThinChoice N.data.layers N.wellFormed.bondOrientation R parameters.recollisionCap K)
    (inputs : q1215ThinNumericInputs sel)
    (S : Finset N.data.incidence.Atom) :
    (N.data.incidence.bondComponentNumber (R.atomsThinIoi sel.upper.zetaU) : ℝ) +
      ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
        (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
          N.data.incidence.degreeIn Finset.univ atom = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      20 * K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
  classical
  obtain ⟨whole, upper, _⟩ := q1215Thin_q1213_actual_half_root_component_bounds M N member trace chosen budget R
    empty cap parent closed positive K sel inputs
  have survivors : R.survivors = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    rw [R.mem_survivors, empty]
    exact Finset.notMem_empty _
  rw [survivors] at whole
  have subsetCount : (Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card ≤
      N.data.incidence.bondComponentNumber Finset.univ := by
    rw [N.data.incidence.b1213BondComponentNumber_eq, Nat.card_eq_fintype_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)
  have castCount : ((Finset.univ.filter (fun component : N.data.incidence.BondComponent Finset.univ =>
      (∀ atom ∈ N.data.incidence.toyBondComponentAtoms Finset.univ component,
        N.data.incidence.degreeIn Finset.univ atom = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ component ⊆ S)).card : ℝ) ≤
      (N.data.incidence.bondComponentNumber Finset.univ : ℝ) := by exact_mod_cast subsetCount
  linarith

end Roots

end Boltzmann.HardSphere
