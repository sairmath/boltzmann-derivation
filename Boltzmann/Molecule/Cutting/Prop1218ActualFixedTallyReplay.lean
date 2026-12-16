module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPieceShapes
public import Boltzmann.Molecule.Cutting.Prop1218LowerFinishGood

/-!
# Replay the actual fixed branch as an original complete tally

A given actual fixed-output tally is decoded after its free complement
has been exhausted. Preserve its exact chronological list and Four count;
its absence of 33B and 44 is proved again on the original decoded pieces.
This supplies the remaining branch needed for actual-cut concatenation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The same complete fixed-output tally becomes an original tally on its
retained carrier, with literal mapped steps, exact Four count and no new
33B or 44 pieces. The source is the given native tally, not a new producer. -/
theorem p1218_actual_fixed_tally_original_tally
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ tally : F.incidence.proposition1217Tally,
      tally.start = Finset.univ → tally.thirtyThreeBCount = 0 → tally.fortyFourCount = 0 →
      ∃ T : M.proposition1217Tally,
        T.start = S ∧ T.steps = tally.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
        T.fourCount = tally.fourCount ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        (∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro M F atoms decode tally start no33B no44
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
  have facts (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (member : sa ∈ tally.steps) :
      (F.incidence.PieceIsFour sa.1 sa.2 ↔ M.PieceIsFour (entry sa).1 (entry sa).2) ∧
      (M.PieceIsTwo (entry sa).1 (entry sa).2 ∨ M.PieceIsThree (entry sa).1 (entry sa).2 ∨
        M.PieceIsFour (entry sa).1 (entry sa).2 ∨ M.PieceIsThirtyThreeA (entry sa).1 (entry sa).2) := by
    have excludes33B : ¬ F.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
      have zero := no33B
      change tally.steps.countP (fun sb => decide (F.incidence.PieceIsThirtyThreeB sb.1 sb.2)) = 0 at zero
      simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero) sa member
    have excludes44 : ¬ F.incidence.PieceIsFortyFour sa.1 sa.2 := by
      have zero := no44
      change tally.steps.countP (fun sb => decide (F.incidence.PieceIsFortyFour sb.1 sb.2)) = 0 at zero
      simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero) sa member
    have contained : sa.2 ⊆ Finset.univ.filter (fun a => decode a ∉ S \ sa.1.image decode) := by
      rw [nativeState]
      exact tally.piece_subset sa member
    have comparison := p1218_actual_fixed_piece_shapes data wf regular S
      (S \ sa.1.image decode) sa.2 contained
    change (F.incidence.PieceIsFour
        (Finset.univ.filter (fun a => decode a ∉ S \ sa.1.image decode)) sa.2 ↔
        M.PieceIsFour (S \ (S \ sa.1.image decode)) (sa.2.image decode)) ∧ _ at comparison
    rw [nativeState, originalState] at comparison
    exact ⟨comparison.1, comparison.2 (tally.elementary sa member) excludes33B excludes44⟩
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
        · exact M.pieceIsElementary_of_pieceIsThirtyThreeA pair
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
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact (facts old oldMember).2
  refine ⟨T, ?_, rfl, ?_, ?_, ?_, shapes⟩
  · change tally.start.image decode = S
    rw [start, whole]
  · change (tally.steps.map entry).countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) =
      tally.steps.countP (fun sa => decide (F.incidence.PieceIsFour sa.1 sa.2))
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    simpa only [Function.comp_apply, decide_eq_true_eq] using (facts sa member).1.symm
  · change T.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional (shapes sa member)).1
  · change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional (shapes sa member)).2

end Boltzmann.Molecule.RawIncidence
