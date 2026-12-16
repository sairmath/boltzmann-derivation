module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOriginalGoodThree
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOriginalGoodFour
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOriginalGoodB

/-!
# The whole physical native good counter survives the same free replay

Transport GoodThree and GoodFour with their actual witnesses. For pairs,
original Reduction 1 handles original 33A, while the physical Good33B
reader handles original 33B. With no 44 piece, every good native step is
therefore good in the literal original list. Counting the very same map
proves the full goodCount bound, not only a raw pair-count bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Every physical native good piece without 44 retains original-D
goodness; the original paper's Reduction 1 resolves original 33A. -/
theorem p1218_actual_free_original_good_piece
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A E : Finset data.incidence.Atom) (inside : E ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ Finset.univ →
      ∀ B : Finset data.incidence.Atom, B ⊆ V →
        data.incidence.PieceIsThirtyThreeA V B → data.incidence.IsGoodPiece V B D) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ E)
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ B : Finset free.incidence.Atom, B ⊆ V → ¬ free.incidence.PieceIsFortyFour V B →
      free.incidence.IsGoodPiece V B nativeD →
        data.incidence.IsGoodPiece (Finset.univ \ E) (B.image decode) D := by
  intro free atoms decode V nativeD B contained no44 good
  have originalInside : B.image decode ⊆ Finset.univ \ E := by
    intro a member
    obtain ⟨b, bMember, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (contained bMember)).2⟩
  have handleA : data.incidence.PieceIsThirtyThreeA (Finset.univ \ E) (B.image decode) →
      data.incidence.IsGoodPiece (Finset.univ \ E) (B.image decode) D :=
    reductionOne _ (Finset.subset_univ _) _ originalInside
  rcases good with three | pairA | pairB | fortyFour | four
  · exact Or.inl (p1218_actual_free_goodThree_original data wf regular A E inside convex D B three)
  · exact handleA (p1218_actual_free_thirtyThreeA data wf regular A E inside B contained pairA.1)
  · by_cases originalA : data.incidence.PieceIsThirtyThreeA (Finset.univ \ E) (B.image decode)
    · exact handleA originalA
    · have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
      have pairCard : (B.image decode).card = 2 := by
        rw [Finset.card_image_of_injective B injective]
        obtain ⟨m, n, different, carrier, _⟩ := pairB.1.1
        rw [carrier, Finset.card_pair different]
      have shapes := (p1218_lower_actual_free_piece_shapes data wf regular A E inside B contained).2
        (Or.inr (Or.inr pairB.1.1))
      have originalPair : data.incidence.PieceIsThirtyThree (Finset.univ \ E) (B.image decode) := by
        rcases shapes with ⟨a, singleton, _⟩ | ⟨a, singleton, _⟩ | pair
        · rw [singleton, Finset.card_singleton] at pairCard
          omega
        · rw [singleton, Finset.card_singleton] at pairCard
          omega
        · exact pair
      exact Or.inr (Or.inr (Or.inl
        (p1218_actual_free_goodThirtyThreeB_original data wf A E inside convex D B
          pairB ⟨originalPair, originalA⟩)))
  · exact False.elim (no44 fortyFour.1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (p1218_actual_free_goodFour_original data wf regular A E inside convex D B four))))

/-- The full physical native good counter is bounded by the good count
of the same literal original replay, without generating another tally. -/
theorem p1218_actual_free_replay_original_goodCount
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ Finset.univ →
      ∀ B : Finset data.incidence.Atom, B ⊆ V →
        data.incidence.PieceIsThirtyThreeA V B → data.incidence.IsGoodPiece V B D) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ (nativeT : free.incidence.proposition1217Tally) (P : data.incidence.proposition1217Run),
      nativeT.fortyFourCount = 0 →
      P.steps = nativeT.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) →
      nativeT.goodCount nativeD ≤ P.goodCount D := by
  intro free atoms decode nativeD nativeT P no44 steps
  unfold proposition1217Tally.goodCount proposition1217Run.goodCount
  rw [steps, List.countP_map]
  apply List.countP_mono_left
  intro piece member counted
  have good := of_decide_eq_true counted
  let E := A \ piece.1.image decode
  have state : (Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ E)) = piece.1 := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have nativeNo44 : ¬ free.incidence.PieceIsFortyFour piece.1 piece.2 := by
    intro bad
    exact (List.countP_eq_zero.mp no44 piece member) (decide_eq_true bad)
  have transported := p1218_actual_free_original_good_piece data wf regular A E Finset.sdiff_subset
    convex D reductionOne piece.2
  rw [state] at transported
  exact decide_eq_true (transported (nativeT.piece_subset piece member) nativeNo44 good)

end Boltzmann.Molecule.RawIncidence
