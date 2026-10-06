module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedGeneralReplay

/-!
# Exact 33A count in the actual native fixed-output replay

Decode the supplied tally once through the existing literal atom map.
The existing exact total-33 count and reflection of 33B show that a tally
with no 33B or 44 keeps exactly its Four and 33A counts on the original
displayed state. No new native splitting data is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents
attribute [local instance] Classical.propDecidable

private theorem all33_eq_33A {M : RawIncidence} (T : M.proposition1217Tally)
    (noB : T.thirtyThreeBCount = 0) :
    (T.steps.countP fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
      (T.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) := by
  apply List.countP_congr
  intro sa member
  simp only [decide_eq_true_eq]
  constructor
  · intro pair
    by_contra notA
    have zero := noB
    change T.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0 at zero
    have excluded : ¬ M.PieceIsThirtyThreeB sa.1 sa.2 := by
      simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero) sa member
    exact excluded ⟨pair, notA⟩
  · exact fun pair => pair.1

/-- Exact replay of a supplied native fixed-output tally, preserving
its literal chronological states, pieces, Four count and 33A count. -/
theorem p133_actual_fixed_tally_exact_pair_replay
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ R : F.incidence.proposition1217Tally,
      R.start = Finset.univ → R.thirtyThreeBCount = 0 → R.fortyFourCount = 0 →
      ∃ T : data.incidence.proposition1217Tally,
        T.start = S ∧ T.steps = R.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
        T.fourCount = R.fourCount ∧
        (T.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) =
          (R.steps.countP fun sa => decide (F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ∧
        T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  intro F atoms decode R start noB no44
  obtain ⟨T, tStart, recorded, four, tNo44, allPairs, _shapes, reflects⟩ :=
    p1218_actual_fixed_tally_original_general data wf regular S R start no44
  have tNoB : T.thirtyThreeBCount = 0 := by
    change T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    intro bad
    obtain ⟨sb, sbMember, _, originalBad⟩ := reflects sa member bad
    have zero := noB
    change R.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThreeB sa.1 sa.2)) = 0 at zero
    have excluded : ¬ F.incidence.PieceIsThirtyThreeB sb.1 sb.2 := by
      simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero) sb sbMember
    exact excluded originalBad
  refine ⟨T, tStart, recorded, four, ?_, tNoB, tNo44⟩
  rw [← all33_eq_33A T tNoB, ← all33_eq_33A R noB]
  exact allPairs

end Boltzmann.Molecule.RawIncidence
