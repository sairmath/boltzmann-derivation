module

public import Boltzmann.Estimates.Prop1215OptionTwoDecisionCount
public import Boltzmann.Estimates.Prop1215ComponentDeletionCorrespondence
public import Boltzmann.Estimates.Prop1215OptionTwoCurrentComponentGeometry
public import Boltzmann.Estimates.Prop1215OptionTwoFreeRemainder
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreePartition

/-!
# The exact decrement under each actual component cut

Both actual remainders have the original surviving component count.
Removing the selected component therefore subtracts precisely its printed
free-decision indicator, on the actual partition used by the trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents

/-- Cutting a current component as fixed leaves its actual free remainder
with exactly the decisions of the other original component classes. -/
theorem q1215_option2_fixed_remainder_decision_count
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation U.lower)
    (c : data.incidence.BondComponent U.lower) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let A := data.incidence.componentOfClass U.lower c
    let free := generalCutOutputData data wf Aᶜ true
    let native := (generalCutOutputData_wellFormed data wf Aᶜ true).linePathWellFormed.bondOrientation
    let W := p1218_stageFour_free_partition data wf U whole A
    q1215OptionTwoFreeComponentNumber data.incidence hbond U.lower U.upper =
      q1215OptionTwoFreeComponentNumber free.incidence native W.lower W.upper +
        if (data.incidence.udBondsBetween hbond A U.upper).card ≠ 1 then 1 else 0 := by
  intro hbond A free native W
  let M := data.incidence
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  have lowerInside : U.lower \ A ⊆ Aᶜ := fun _ member => Finset.mem_compl.mpr (Finset.mem_sdiff.mp member).2
  have upperInside : U.upper ⊆ Aᶜ := by
    intro a member
    exact Finset.mem_compl.mpr (fun low => Finset.disjoint_left.mp U.disjoint_parts member
      (M.componentOfClass_subset U.lower c low))
  have lowerEq : W.lower = Finset.univ.filter (fun a => (atoms a).val ∈ U.lower \ A) := by
    ext a
    have retained : (atoms a).val ∉ A := Finset.mem_compl.mp (of_decide_eq_true (atoms a).property)
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ U.lower) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, retained, not_false_eq_true, and_true]
  obtain ⟨_, _, _, convex, _, _⟩ := q1215_option2_current_component_geometry hbond U whole noReverse full forest c
  have same := q1215_actual_free_convex_free_decision_count data wf hbond Aᶜ (U.lower \ A) U.upper
    lowerInside upperInside convex
  change q1215OptionTwoFreeComponentNumber free.incidence native
    (Finset.univ.filter (fun a => (atoms a).val ∈ U.lower \ A)) W.upper =
      q1215OptionTwoFreeComponentNumber M hbond (U.lower \ A) U.upper at same
  rw [lowerEq]
  change q1215OptionTwoFreeComponentNumber M hbond U.lower U.upper = _ + _
  rw [same]
  have count := q1215_component_sdiff_filtered_count U.lower c (fun K => (M.udBondsBetween hbond K U.upper).card ≠ 1)
  unfold q1215OptionTwoFreeComponentNumber
  convert count using 1
  · apply congrArg Finset.card
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · congr 1
    · apply congrArg Finset.card
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    · split_ifs <;> rfl

/-- Cutting a current component as free leaves the genuine fixed remainder
with exactly the same decisions on all other original component classes. -/
theorem q1215_option2_free_remainder_decision_count
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (U : data.incidence.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (full : data.incidence.r106IsFullIn U.state U.lower)
    (c : data.incidence.BondComponent U.lower) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let A := data.incidence.componentOfClass U.lower c
    let after := U.afterFreeCut A
    let fixed := generalCutOutputData data wf after.stateᶜ false
    let native := (generalCutOutputData_wellFormed data wf after.stateᶜ false).linePathWellFormed.bondOrientation
    let W := p1218_actual_fixed_partition data wf after
    q1215OptionTwoFreeComponentNumber data.incidence hbond U.lower U.upper =
      q1215OptionTwoFreeComponentNumber fixed.incidence native W.lower W.upper +
        if (data.incidence.udBondsBetween hbond A U.upper).card ≠ 1 then 1 else 0 := by
  intro hbond A after fixed native W
  let M := data.incidence
  have lowerEq : after.lower = U.lower \ A := by
    change U.lower ∩ (U.state \ A) = _
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun member => ⟨member.1, member.2.2⟩,
      fun member => ⟨member.1, proposition1217_lower_subset_state U member.1, member.2⟩⟩
  have upperEq : after.upper = U.upper := by
    change U.upper ∩ (U.state \ A) = _
    apply Finset.inter_eq_left.mpr
    intro a member
    exact Finset.mem_sdiff.mpr ⟨proposition1217_upper_subset_state U member,
      fun low => Finset.disjoint_left.mp U.disjoint_parts member (M.componentOfClass_subset U.lower c low)⟩
  have afterFull := q1215_lower_full_after_component_cut wf.linePathWellFormed regular U noReverse full c
  have same := q1215_actual_fixed_full_free_decision_count data wf regular hbond after.state after.lower after.upper
    (proposition1217_lower_subset_state after) afterFull
  change q1215OptionTwoFreeComponentNumber M hbond U.lower U.upper = _ + _
  change q1215OptionTwoFreeComponentNumber fixed.incidence native W.lower W.upper =
    q1215OptionTwoFreeComponentNumber M hbond after.lower after.upper at same
  rw [same, lowerEq, upperEq]
  have count := q1215_component_sdiff_filtered_count U.lower c (fun K => (M.udBondsBetween hbond K U.upper).card ≠ 1)
  unfold q1215OptionTwoFreeComponentNumber
  convert count using 1
  · apply congrArg Finset.card
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · congr 1
    · apply congrArg Finset.card
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    · split_ifs <;> rfl

end Boltzmann.HardSphere
