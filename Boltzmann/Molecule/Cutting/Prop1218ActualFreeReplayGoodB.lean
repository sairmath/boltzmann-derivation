module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOriginalGoodB

/-!
# Original-D 33B goodness along the same actual free tally replay

Every original 33B in the literal mapped list reflects to native 33B.
Extract its physical Good33B witness and transport its two end ports,
velocity separation and atom clocks by the actual reader. The supplied
tally and replay are unchanged, and the conclusion uses the original D.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem goodB_of_good {M : RawIncidence} {S A : Finset M.Atom} {d : ℕ}
    {D : M.SplittingData d} (shape : M.PieceIsThirtyThreeB S A) (good : M.IsGoodPiece S A D) :
    M.GoodThirtyThreeB S A D := by
  rcases good with three | pairA | pairB | fortyFour | four
  · exact False.elim (M.false_of_pieceIsSinglePair
      (M.pieceIsSingleOfDegree_of_pieceIsThree (M.pieceIsThree_of_goodThree three))
      (M.pieceIsPairOfDegree_of_pieceIsThirtyThree shape.1))
  · exact False.elim (shape.2 pairA.1)
  · exact pairB
  · exact False.elim (M.false_of_pieceIsPairOfDegree
      (M.pieceIsPairOfDegree_of_pieceIsThirtyThree shape.1)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour fortyFour.1) (by decide))
  · exact False.elim (M.false_of_pieceIsSinglePair
      (M.pieceIsSingleOfDegree_of_pieceIsFour (M.pieceIsFour_of_goodFour four))
      (M.pieceIsPairOfDegree_of_pieceIsThirtyThree shape.1))

/-- Physical native 33B goodness transfers along the exact supplied
free-output tally replay to the same original D. -/
theorem p1218_actual_free_replay_original_goodB
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ (nativeT : free.incidence.proposition1217Tally) (P : data.incidence.proposition1217Run),
      nativeT.fortyFourCount = 0 →
      P.steps = nativeT.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) →
      (∀ sa ∈ nativeT.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        free.incidence.IsGoodPiece sa.1 sa.2 nativeD) →
      ∀ sa ∈ P.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        data.incidence.IsGoodPiece sa.1 sa.2 D := by
  intro free atoms decode nativeD nativeT P no44 steps goodNative sa member shape
  rw [steps] at member
  obtain ⟨piece, nativeMember, equal⟩ := List.mem_map.mp member
  subst sa
  let E := A \ piece.1.image decode
  have state : (Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ E)) = piece.1 := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have nativeNo44 : ¬ free.incidence.PieceIsFortyFour piece.1 piece.2 := by
    intro bad
    exact (List.countP_eq_zero.mp no44 piece nativeMember) (decide_eq_true bad)
  have reflected := p1218_actual_free_thirtyThreeB_reflect data wf regular A E Finset.sdiff_subset piece.2
  rw [state] at reflected
  have nativeShape := reflected (nativeT.piece_subset piece nativeMember)
    (nativeT.elementary piece nativeMember) nativeNo44 shape
  have physical := goodB_of_good nativeShape (goodNative piece nativeMember nativeShape)
  have transported := p1218_actual_free_goodThirtyThreeB_original data wf A E Finset.sdiff_subset
    convex D piece.2
  rw [state] at transported
  exact Or.inr (Or.inr (Or.inl (transported physical shape)))

end Boltzmann.Molecule.RawIncidence
