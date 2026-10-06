module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPairClassification
public import Boltzmann.Molecule.Cutting.Prop1218LowerFinishGood

/-!
# Replay an arbitrary non-44 tally of the actual retained output

Preserve the given chronological list, exact Four and all-ThirtyThree
counts. Original ThirtyThreeB pieces trace back to the same native B,
allowing their lower location to be recovered without excluding them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem thirty_iff_card_two {M : RawIncidence} {S A : Finset M.Atom}
    (shapes : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨ M.PieceIsFour S A ∨
      M.PieceIsThirtyThree S A) : M.PieceIsThirtyThree S A ↔ A.card = 2 := by
  constructor
  · rintro ⟨m, n, different, equal, _⟩
    rw [equal, Finset.card_pair different]
  · intro count
    rcases shapes with ⟨a, equal, _⟩ | ⟨a, equal, _⟩ | ⟨a, equal, _⟩ | pair
    · rw [equal, Finset.card_singleton] at count
      omega
    · rw [equal, Finset.card_singleton] at count
      omega
    · rw [equal, Finset.card_singleton] at count
      omega
    · exact pair

/-- Decode the same retained-output tally on the original retained state.
The tally is supplied, not regenerated. ThirtyThreeB is allowed. -/
theorem p1218_actual_fixed_tally_original_general
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ tally : F.incidence.proposition1217Tally,
      tally.start = Finset.univ → tally.fortyFourCount = 0 →
      ∃ T : M.proposition1217Tally,
        T.start = S ∧ T.steps = tally.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
        T.fourCount = tally.fourCount ∧ T.fortyFourCount = 0 ∧
        T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
          tally.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ∧
        (∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
        (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
          ∃ sb ∈ tally.steps, sa = (sb.1.image decode, sb.2.image decode) ∧
            F.incidence.PieceIsThirtyThreeB sb.1 sb.2) := by
  intro M F atoms decode tally start no44
  let entry := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (sa.1.image decode, sa.2.image decode)
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have selected (a : F.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have imageMember (V : Finset F.incidence.Atom) (a : F.incidence.Atom) :
      decode a ∈ V.image decode ↔ a ∈ V := by
    constructor
    · intro member
      obtain ⟨b, inV, equal⟩ := Finset.mem_image.mp member
      exact injective equal ▸ inV
    · intro member
      exact Finset.mem_image.mpr ⟨a, member, rfl⟩
  have whole : (Finset.univ.image decode : Finset M.Atom) = S := by
    ext a
    constructor
    · rintro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      exact selected b
    · intro member
      have native : decide (a ∈ Sᶜ) = false := by simp only [Finset.mem_compl, member, not_true_eq_false, decide_false]
      let b := atoms.symm ⟨a, native⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
        congrArg Subtype.val (atoms.apply_symm_apply ⟨a, native⟩)⟩
  have nativeState (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a => decode a ∉ S \ V.image decode)) = V := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, imageMember, not_not]
  have originalState (V : Finset F.incidence.Atom) : S \ (S \ V.image decode) = V.image decode := by
    apply Finset.sdiff_sdiff_eq_self
    intro a member
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
    exact selected b
  have excludes44 (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ tally.steps) : ¬ F.incidence.PieceIsFortyFour sa.1 sa.2 := by
    have zero := no44
    change tally.steps.countP (fun sb => decide (F.incidence.PieceIsFortyFour sb.1 sb.2)) = 0 at zero
    simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero) sa member
  have nativeShapes (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ tally.steps) :
      F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
        F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    rcases tally.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pair))
    · exact False.elim (excludes44 sa member bad)
  have facts (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ tally.steps) :
      (F.incidence.PieceIsFour sa.1 sa.2 ↔ M.PieceIsFour (entry sa).1 (entry sa).2) ∧
      (M.PieceIsTwo (entry sa).1 (entry sa).2 ∨ M.PieceIsThree (entry sa).1 (entry sa).2 ∨
        M.PieceIsFour (entry sa).1 (entry sa).2 ∨ M.PieceIsThirtyThree (entry sa).1 (entry sa).2) := by
    have contained : sa.2 ⊆ Finset.univ.filter (fun a => decode a ∉ S \ sa.1.image decode) := by
      rw [nativeState]
      exact tally.piece_subset sa member
    have comparison := p1218_actual_fixed_piece_shapes_no44 data wf regular S
      (S \ sa.1.image decode) sa.2 contained
    change (F.incidence.PieceIsFour
        (Finset.univ.filter (fun a => decode a ∉ S \ sa.1.image decode)) sa.2 ↔
        M.PieceIsFour (S \ (S \ sa.1.image decode)) (sa.2.image decode)) ∧ _ at comparison
    rw [nativeState, originalState] at comparison
    exact ⟨comparison.1, comparison.2 (tally.elementary sa member) (excludes44 sa member)⟩
  have remaining (V : Finset F.incidence.Atom)
      (steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom)) :
      M.proposition1217Remaining (V.image decode) (steps.map entry) =
        (F.incidence.proposition1217Remaining V steps).image decode := by
    induction steps generalizing V with
    | nil => rfl
    | cons sa rest ih =>
        change M.proposition1217Remaining (V.image decode \ sa.2.image decode) (rest.map entry) =
          (F.incidence.proposition1217Remaining (V \ sa.2) rest).image decode
        rw [← Finset.image_sdiff V sa.2 injective]
        exact ih (V \ sa.2)
  let T : M.proposition1217Tally :=
    { start := tally.start.image decode
      steps := tally.steps.map entry
      piece_subset := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        exact Finset.image_subset_image (tally.piece_subset old oldMember)
      elementary := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        rcases (facts old oldMember).2 with two | three | four | pair
        · exact M.pieceIsElementary_of_pieceIsTwo two
        · exact M.pieceIsElementary_of_pieceIsThree three
        · exact M.pieceIsElementary_of_pieceIsFour four
        · exact M.pieceIsElementary_of_pieceIsThirtyThree pair
      chain := by
        apply List.isChain_map_of_isChain entry _ tally.chain
        intro sa sb link
        change sb.1.image decode = sa.1.image decode \ sa.2.image decode
        rw [link, Finset.image_sdiff sa.1 sa.2 injective]
      head := by
        intro sa member
        have mapped : (tally.steps.map entry).head? = some sa := member
        rw [List.head?_map] at mapped
        obtain ⟨old, oldHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
        exact congrArg (Finset.image decode) (tally.head old oldHead)
      complete := by rw [remaining, tally.complete, Finset.image_empty] }
  have shapes : ∀ sa ∈ T.steps,
      M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact (facts old oldMember).2
  refine ⟨T, ?_, rfl, ?_, ?_, ?_, shapes, ?_⟩
  · change tally.start.image decode = S
    rw [start, whole]
  · change (tally.steps.map entry).countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) =
      tally.steps.countP (fun sa => decide (F.incidence.PieceIsFour sa.1 sa.2))
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    simpa only [Function.comp_apply, decide_eq_true_eq] using (facts sa member).1.symm
  · change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    intro bad
    rcases shapes sa member with two | three | four | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)
  · change (tally.steps.map entry).countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = _
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    have sameCard : (sa.2.image decode).card = sa.2.card :=
      Finset.card_image_of_injective _ injective
    have same := (thirty_iff_card_two (facts sa member).2).trans
      ((Iff.of_eq (congrArg (fun n : ℕ => n = 2) sameCard)).trans
        (thirty_iff_card_two (nativeShapes sa member)).symm)
    simpa only [Function.comp_apply, decide_eq_true_eq] using same
  · intro sa member isB
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    refine ⟨old, oldMember, rfl, ?_⟩
    have contained : old.2 ⊆ Finset.univ.filter (fun a => decode a ∉ S \ old.1.image decode) := by
      rw [nativeState]
      exact tally.piece_subset old oldMember
    have comparison := p1218_actual_fixed_thirtyThreeB_reflect data wf regular S
      (S \ old.1.image decode) old.2 contained
    change F.incidence.PieceIsElementary
        (Finset.univ.filter (fun a => decode a ∉ S \ old.1.image decode)) old.2 →
      ¬ F.incidence.PieceIsFortyFour
        (Finset.univ.filter (fun a => decode a ∉ S \ old.1.image decode)) old.2 →
      M.PieceIsThirtyThreeB (S \ (S \ old.1.image decode)) (old.2.image decode) →
      F.incidence.PieceIsThirtyThreeB
        (Finset.univ.filter (fun a => decode a ∉ S \ old.1.image decode)) old.2 at comparison
    rw [nativeState, originalState] at comparison
    exact comparison (tally.elementary old oldMember) (excludes44 old oldMember) isB

end Boltzmann.Molecule.RawIncidence
