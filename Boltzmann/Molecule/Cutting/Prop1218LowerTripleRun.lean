module

public import Boltzmann.Molecule.Cutting.Prop1218LowerTripleStep

/-!
# The literal general C/O distance-two triple Run

The macro records the selected marked singleton in its original state
followed by the actual 33 pair in the intermediate state. Its literal
endpoint removes exactly the three selected atoms. The same original
reference survives, with no degree two at either intermediate endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The distance-two branch of (5) constructs its two actual elementary
steps, exact zero Four / one 33 counts, and the next geometric invariant. -/
theorem p1218_lower_nearProper_triple_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    (noPair : ∀ x ∈ S, ∀ y ∈ S, M.degreeIn S x = 3 → M.degreeIn S y = 3 →
      M.proposition1218OvAdjacentIn S x y → x = y)
    {a b c : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (distinct : a ≠ c)
    (first : M.proposition1218OvAdjacentIn S a b)
    (last : M.proposition1218OvAdjacentIn S b c)
    (aThree : M.degreeIn S a = 3) (bFour : M.degreeIn S b = 4) (cThree : M.degreeIn S c = 3) :
    ∃ P : M.proposition1217Run,
      P.start = S ∧ P.steps = [(S, {a}), (S \ {a}, {b, c})] ∧
      P.remaining = S \ {a, b, c} ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 ∧
      (∀ q ∈ S \ {a}, M.degreeIn (S \ {a}) q = 3 ∨ M.degreeIn (S \ {a}) q = 4) ∧
      M.proposition1218LowerNearProper hbond R P.remaining ∧
      ∀ q ∈ P.remaining, M.degreeIn P.remaining q = 3 ∨ M.degreeIn P.remaining q = 4 := by
  classical
  obtain ⟨single, pair, intermediate, next⟩ := p1218_lower_triple_intermediate path acyclic
    regular noTwo state noPair ha hb hc distinct first last aThree bFour cThree
  have ba : b ≠ a := by intro equal; rw [equal] at bFour; omega
  have pairInside : ({b, c} : Finset M.Atom) ⊆ S \ {a} := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hb, by simpa using ba⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hc, by simpa using distinct.symm⟩)
  let P : M.proposition1217Run := {
    start := S
    steps := [(S, {a}), (S \ {a}, {b, c})]
    piece_subset := by
      intro sa member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Finset.singleton_subset_iff.mpr ha
      · exact pairInside
    elementary := by
      intro sa member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact M.pieceIsElementary_of_pieceIsThree single
      · exact M.pieceIsElementary_of_pieceIsThirtyThree pair
    chain := by simp
    head := by simp }
  have remaining : P.remaining = S \ {a, b, c} := by
    change (S \ {a}) \ {b, c} = S \ {a, b, c}
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have singleNotFour : ¬ M.PieceIsFour S {a} := fun four =>
    M.false_of_pieceIsSingleOfDegree (M.pieceIsSingleOfDegree_of_pieceIsThree single)
      (M.pieceIsSingleOfDegree_of_pieceIsFour four) (by decide)
  have pairNotFour : ¬ M.PieceIsFour (S \ {a}) {b, c} := by
    intro four
    have one := M.card_eq_one_of_pieceIsFour four
    have two := M.card_eq_two_of_pieceIsThirtyThree pair
    omega
  have singleNotPair : ¬ M.PieceIsThirtyThree S {a} := by
    intro thirty
    have one := M.card_eq_one_of_pieceIsThree single
    have two := M.card_eq_two_of_pieceIsThirtyThree thirty
    omega
  refine ⟨P, rfl, rfl, remaining, ?_, ?_, ?_, intermediate, ?_, ?_⟩
  · intro sa member
    change sa ∈ [(S, {a}), (S \ {a}, {b, c})] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact Or.inl single
    · exact Or.inr pair
  · change ([(S, {a}), (S \ {a}, {b, c})].countP
      fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0
    simp [singleNotFour, pairNotFour]
  · simp [P, singleNotPair, pair]
  · exact remaining ▸ next
  · rw [remaining]
    exact p1218_lower_nearProper_degrees next

end Boltzmann.Molecule.RawIncidence
