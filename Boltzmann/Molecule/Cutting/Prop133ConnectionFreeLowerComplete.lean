module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeFamilyDown
public import Boltzmann.Molecule.Cutting.Prop132LowerDown
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Complete lower cutting with one 33A per original connection-free component

First append the actual selected-component DOWN executions from batch 375.
Then construct the original DOWN on the remaining lower carrier. Source
Reduction 2(ii) excludes its full components, so this last DOWN also has
zero Four. The same chronological complete tally retains every selected
33A and contains neither 33B nor 44.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The complete actual lower tally gains one 33A per original component
without M1 or M2. The final lower remainder is processed by the original
DOWN, with its zero Four cost derived from the actual source boundary. -/
theorem p133_connection_free_native_lower_complete
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} {U : data.incidence.proposition1217UD}
    (whole : U.state = Finset.univ)
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    (condition : data.incidence.proposition1217LowerComponentsCondition U) :
    ∃ T : data.incidence.proposition1217Tally,
      T.start = U.lower ∧ T.fourCount = 0 ∧
      (Finset.univ \ data.incidence.proposition133ConnectionComponents U).card ≤
        (T.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  let M := data.incidence
  have noBottom := p133_noBottom_lower_after_upper_cut wf.linePathWellFormed
    canonical.1.2.2.2.2 canonical.2.2
  obtain ⟨R, start, subset, mono, four, pairs, excluded⟩ :=
    p133_connection_free_native_family_down data wf regular noTwo whole canonical condition
      (Finset.univ \ M.proposition133ConnectionComponents U)
      (fun _ member => (Finset.mem_sdiff.mp member).2) U.lower (Finset.Subset.refl _)
      (fun c _ => M.componentOfClass_subset U.lower c) noBottom
  have connected := p133_lower_condition_full_connected wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts (hbond := hbond) condition
  obtain ⟨_fin, _t, _p, L, _trace, _empty, lStart, lEnd, lFour, lExcluded⟩ :=
    p132_lower_down_exists wf.linePathWellFormed wf.parentAcyclic regular noTwo
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts connected R.remaining subset mono
  let tail : M.proposition1217Tally := { toproposition1217Run := L, complete := lEnd }
  have middle : tail.start = R.remaining := lStart
  have tailB : tail.thirtyThreeBCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro sa member
    simpa only [decide_eq_true_eq] using (lExcluded sa member).1
  have tail44 : tail.fortyFourCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro sa member
    simpa only [decide_eq_true_eq] using (lExcluded sa member).2
  refine ⟨R.appendTally tail middle, start, ?_, ?_,
    q1217_appendTally_thirtyThreeBCount_eq_zero R tail middle
      (fun sa member => (excluded sa member).1) tailB,
    q1217_appendTally_fortyFourCount_eq_zero R tail middle
      (fun sa member => (excluded sa member).2) tail44⟩
  · rw [proposition1217_appendTally_fourCount, four]
    simpa only [Nat.zero_add, proposition1217Tally.fourCount,
      proposition1217Run.fourCount, tail] using lFour
  · change _ ≤ (R.steps ++ L.steps).countP _
    rw [List.countP_append]
    exact pairs.trans (Nat.le_add_right _ _)

end Boltzmann.Molecule.RawIncidence
