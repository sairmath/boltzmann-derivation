module

public import Boltzmann.Estimates.Prop1217ActualFixedPairShapes
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedTallyReplay

/-!
# Construct the actual fixed-output tally from the given original tally

The original chronological list is pulled back through the literal atom
bijection. Every state, selected piece and deletion is preserved; native
elementary shapes are proved from the original allowed shapes. The
result decodes exactly to the given list, preserves its Four count and
introduces no ThirtyThreeB or FortyFour pieces. No new tally producer is
invoked and no original physical metadata is altered.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- A given original allowed-shape tally produces its literal actual fixed
branch tally, with exact chronology, exhaustion and Four count. -/
theorem q1217_original_tally_actual_fixed
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let lift := fun A : Finset M.Atom => Finset.univ.filter (fun a : F.incidence.Atom => decode a ∈ A)
    ∀ T : M.proposition1217Tally, T.start = S →
      (∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) →
      ∃ native : F.incidence.proposition1217Tally,
        native.start = Finset.univ ∧ native.steps = T.steps.map (fun sa => (lift sa.1, lift sa.2)) ∧
        native.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) = T.steps ∧
        native.fourCount = T.fourCount ∧ native.thirtyThreeBCount = 0 ∧ native.fortyFourCount = 0 ∧
        (∀ sa ∈ native.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
          F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro M F atoms decode lift T start shapes
  let entry := fun sa : Finset M.Atom × Finset M.Atom => (lift sa.1, lift sa.2)
  have selected (a : F.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have image (A : Finset M.Atom) (inside : A ⊆ S) : (lift A).image decode = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, nativeMember, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp nativeMember).2
    · intro member
      have retained : decide (a ∈ Sᶜ) = false := by simpa using inside member
      let b := atoms.symm ⟨a, retained⟩
      have decoded : decode b = a := congrArg Subtype.val (atoms.apply_symm_apply _)
      refine Finset.mem_image.mpr ⟨b, ?_, decoded⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decoded.symm ▸ member⟩
  have liftDiff (A B : Finset M.Atom) : lift (A \ B) = lift A \ lift B := by
    ext a
    simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have stateInside (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps) : sa.1 ⊆ S := by
    rw [← start]
    exact proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
  have facts (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps) :
      (F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ↔ M.PieceIsFour sa.1 sa.2) ∧
      (F.incidence.PieceIsTwo (lift sa.1) (lift sa.2) ∨ F.incidence.PieceIsThree (lift sa.1) (lift sa.2) ∨
        F.incidence.PieceIsFour (lift sa.1) (lift sa.2) ∨ F.incidence.PieceIsThirtyThreeA (lift sa.1) (lift sa.2)) := by
    have pieceInside := (T.piece_subset sa member).trans (stateInside sa member)
    have nativeState : (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ S \ sa.1)) = lift sa.1 := by
      ext a
      simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        selected a, true_and, not_not]
    have originalState : S \ (S \ sa.1) = sa.1 := Finset.sdiff_sdiff_eq_self (stateInside sa member)
    have contained : lift sa.2 ⊆ Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ S \ sa.1) := by
      rw [nativeState]
      intro a member'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.piece_subset sa member (Finset.mem_filter.mp member').2⟩
    have singles := q1217_actual_fixed_singleton_shapes data wf regular S (S \ sa.1) (lift sa.2) contained
    have pair := q1217_actual_fixed_thirtyThreeA_iff data wf regular S (S \ sa.1) (lift sa.2) contained
    have four := (p1218_actual_fixed_piece_shapes data wf regular S (S \ sa.1) (lift sa.2) contained).1
    change (M.PieceIsTwo (S \ (S \ sa.1)) ((lift sa.2).image decode) → F.incidence.PieceIsTwo _ (lift sa.2)) ∧ _ at singles
    change (F.incidence.PieceIsThirtyThreeA _ (lift sa.2) ↔ M.PieceIsThirtyThreeA (S \ (S \ sa.1)) ((lift sa.2).image decode)) at pair
    change (F.incidence.PieceIsFour _ (lift sa.2) ↔ M.PieceIsFour (S \ (S \ sa.1)) ((lift sa.2).image decode)) at four
    rw [nativeState, originalState, image sa.2 pieceInside] at singles pair four
    refine ⟨four, ?_⟩
    rcases shapes sa member with two | three | four' | pair'
    · exact Or.inl (singles.1 two)
    · exact Or.inr (Or.inl (singles.2.1 three))
    · exact Or.inr (Or.inr (Or.inl (singles.2.2 four')))
    · exact Or.inr (Or.inr (Or.inr (pair.mpr pair')))
  have remaining (V : Finset M.Atom) (steps : List (Finset M.Atom × Finset M.Atom)) :
      F.incidence.proposition1217Remaining (lift V) (steps.map entry) =
        lift (M.proposition1217Remaining V steps) := by
    induction steps generalizing V with
    | nil => rfl
    | cons sa rest ih =>
      change F.incidence.proposition1217Remaining (lift V \ lift sa.2) (rest.map entry) =
        lift (M.proposition1217Remaining (V \ sa.2) rest)
      rw [← liftDiff]
      exact ih (V \ sa.2)
  let native : F.incidence.proposition1217Tally :=
    { start := lift T.start
      steps := T.steps.map entry
      piece_subset := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        intro a member'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.piece_subset old oldMember (Finset.mem_filter.mp member').2⟩
      elementary := by
        intro sa member
        obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
        rcases (facts old oldMember).2 with two | three | four | pair
        · exact F.incidence.pieceIsElementary_of_pieceIsTwo two
        · exact F.incidence.pieceIsElementary_of_pieceIsThree three
        · exact F.incidence.pieceIsElementary_of_pieceIsFour four
        · exact F.incidence.pieceIsElementary_of_pieceIsThirtyThreeA pair
      chain := by
        apply List.isChain_map_of_isChain entry _ T.chain
        intro sa sb link
        change lift sb.1 = lift sa.1 \ lift sa.2
        rw [link, liftDiff]
      head := by
        intro sa member
        have mapped : (T.steps.map entry).head? = some sa := member
        rw [List.head?_map] at mapped
        obtain ⟨old, oldHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
        exact congrArg lift (T.head old oldHead)
      complete := by
        rw [remaining, T.complete]
        ext a
        simp only [lift, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, and_false] }
  have nativeShapes : ∀ sa ∈ native.steps,
      F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
        F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact (facts old oldMember).2
  refine ⟨native, ?_, rfl, ?_, ?_, ?_, ?_, nativeShapes⟩
  · change lift T.start = Finset.univ
    rw [start]
    ext a
    simp only [lift, Finset.mem_filter, Finset.mem_univ, selected a, and_self]
  · change (T.steps.map entry).map (fun sa => (sa.1.image decode, sa.2.image decode)) = T.steps
    rw [List.map_map]
    conv_rhs => rw [← List.map_id T.steps]
    apply List.map_congr_left
    intro sa member
    exact Prod.ext (image sa.1 (stateInside sa member))
      (image sa.2 ((T.piece_subset sa member).trans (stateInside sa member)))
  · change (T.steps.map entry).countP (fun sa => decide (F.incidence.PieceIsFour sa.1 sa.2)) =
      T.steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2))
    rw [List.countP_map]
    apply List.countP_congr
    intro sa member
    simpa only [Function.comp_apply, decide_eq_true_eq] using (facts sa member).1
  · change native.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional (nativeShapes sa member)).1
  · change native.steps.countP (fun sa => decide (F.incidence.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional (nativeShapes sa member)).2

end Boltzmann.HardSphere
