module

public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeDownRun

/-!
# Replay the supplied recorded cluster tally on the original current state

The near/far producer already chose its complete native tally. Apply the
published free-tally and fixed-run replay maps to that supplied tally,
retaining its exact chronology. No second DOWN execution or equality to
an older auxiliary tally is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section

private theorem free_replay (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    ∀ (nativeT : free.incidence.proposition1217Tally), nativeT.start = Finset.univ →
    (∀ entry ∈ nativeT.steps, ¬ free.incidence.PieceIsFortyFour entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2) →
    ∃ R : data.incidence.proposition1217Run,
      R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
      R.steps = nativeT.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
      R.fourCount = nativeT.fourCount ∧
      ∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
        data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
  intro free atoms decode nativeT start excluded
  let M := data.incidence
  have nativeShapes : ∀ sa ∈ nativeT.steps,
      free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases nativeT.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pair))
    · exact False.elim ((excluded sa member).1 bad)
  obtain ⟨R, rStart, rEnd, rSteps, rFour, rawShapes, _⟩ :=
    p1218_actual_free_tally_original_run data wf regular A nativeT start nativeShapes
  have shapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases rawShapes sa member with two | three | four | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      rw [rSteps] at member
      obtain ⟨nativePiece, nativeMember, equal⟩ := List.mem_map.mp member
      subst sa
      have state : (Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ A \ nativePiece.1.image decode)) = nativePiece.1 := by
        ext a
        have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
        have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
          true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
      have reflected := p1218_actual_free_thirtyThreeB_reflect data wf regular A
        (A \ nativePiece.1.image decode) Finset.sdiff_subset nativePiece.2
      rw [state] at reflected
      exact (excluded nativePiece nativeMember).2
        (reflected (nativeT.piece_subset nativePiece nativeMember) (nativeT.elementary nativePiece nativeMember)
          (excluded nativePiece nativeMember).1 ⟨pair, notA⟩)
  exact ⟨R, rStart, rEnd, rSteps, rFour, shapes⟩

/-- The very tally supplying native good references has a literal original
replay from S to S minus A, with zero Four and no 33B or 44 shape. -/
theorem section14_recorded_cluster_original_replay
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    let freeAtoms := generalCutOutputAtomEquiv fixed wfFixed B true
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    ∀ (T : free.incidence.proposition1217Tally), T.start = Finset.univ →
    (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) →
    ∃ (nativeR : fixed.incidence.proposition1217Run) (R : data.incidence.proposition1217Run),
      nativeR.start = Finset.univ ∧ nativeR.remaining = Finset.univ \ B ∧
      nativeR.steps = T.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      R.start = S ∧ R.remaining = S \ A ∧
      R.steps = nativeR.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = 0 ∧
      ∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
  intro fixed wfFixed atoms decode B free freeAtoms freeDecode T start excluded
  let M := data.incidence
  have regularFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  obtain ⟨nativeR, nativeStart, nativeEnd, nativeSteps, nativeFour, nativeShapes⟩ :=
    free_replay fixed wfFixed regularFixed B T start
      (fun entry member => ⟨(excluded entry member).2.2, (excluded entry member).1⟩)
  obtain ⟨R, rStart, remaining, rSteps, rFour, shapes⟩ :=
    p1218_actual_fixed_run_original_run data wf regular S nativeR nativeStart nativeShapes
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have whole : (Finset.univ.image decode : Finset M.Atom) = S := by
    ext a
    constructor
    · rintro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      simpa using (atoms b).property
    · intro member
      have nativeMember : decide (a ∈ Sᶜ) = false := by simp only [Finset.mem_compl, member, not_true_eq_false, decide_false]
      let b := atoms.symm ⟨a, nativeMember⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  have part : B.image decode = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, bMember, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp bMember).2
    · intro member
      have present : a ∈ Finset.univ.image decode := whole.symm ▸ inside member
      obtain ⟨b, _bMember, equal⟩ := Finset.mem_image.mp present
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, equal.symm ▸ member⟩, equal⟩
  have rEnd : R.remaining = S \ A := by
    rw [remaining, nativeEnd, Finset.image_sdiff _ _ injective, whole, part]
  have tFour : T.fourCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro entry member counted
    exact (excluded entry member).2.1 (of_decide_eq_true counted)
  have zero : R.fourCount = 0 := rFour.trans (nativeFour.trans tFour)
  refine ⟨nativeR, R, nativeStart, nativeEnd, nativeSteps, rStart, rEnd, rSteps, zero, ?_⟩
  intro entry member
  rcases shapes entry member with two | three | four | pair
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact False.elim (List.countP_eq_zero.mp zero entry member (decide_eq_true four))
  · exact Or.inr (Or.inr pair)

end
end Boltzmann.Molecule.RawIncidence
