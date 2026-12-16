module

public import Boltzmann.Molecule.Cutting.Prop133NativeFixedPairReplay

/-!
# Evaluate the same native pair tally using the original physical D

Decode the supplied actual retained tally literally once, preserving Four
and the exact 33A count and excluding 33B/44. Apply original Reduction 1
to these decoded original pieces. No native splitting data or native
goodness equivalence is constructed or assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The raw native 33A counter is bounded by the good count of the same
literal decoded tally evaluated with the original physical D. -/
theorem p1218_actual_fixed_tally_original_pair_good
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ S →
      ∀ A : Finset data.incidence.Atom, A ⊆ V →
        data.incidence.PieceIsThirtyThreeA V A → data.incidence.IsGoodPiece V A D) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ R : F.incidence.proposition1217Tally,
      R.start = Finset.univ → R.thirtyThreeBCount = 0 → R.fortyFourCount = 0 →
      ∃ T : data.incidence.proposition1217Tally,
        T.start = S ∧ T.steps = R.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
        T.fourCount = R.fourCount ∧
        (R.steps.countP fun sa => decide (F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤ T.goodCount D ∧
        T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  intro F atoms decode R start noB no44
  obtain ⟨T, tStart, tSteps, four, pairs, tNoB, tNo44⟩ :=
    p133_actual_fixed_tally_exact_pair_replay data wf regular S R start noB no44
  have good : (T.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
      T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    have current : sa.1 ⊆ S := tStart ▸
      proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
    exact decide_eq_true (reductionOne sa.1 current sa.2 (T.piece_subset sa member)
      (of_decide_eq_true shape))
  exact ⟨T, tStart, tSteps, four, pairs ▸ good, tNoB, tNo44⟩

end Boltzmann.Molecule.RawIncidence
