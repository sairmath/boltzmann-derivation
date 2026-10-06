module

public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerTripleStep

/-!
# The literal lower triple Run while the upper carrier survives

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
theorem p1218_lowerLayer_nearProper_triple_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R : Finset M.Atom} {U : M.proposition1217UD}
    (state : M.proposition1218LowerLayerNearProper hbond R U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noPair : ∀ x ∈ U.lower, ∀ y ∈ U.lower, M.degreeIn U.state x = 3 → M.degreeIn U.state y = 3 →
      M.proposition1218OvAdjacentIn U.state x y → x = y)
    {a b c : M.Atom} (ha : a ∈ U.lower) (hb : b ∈ U.lower) (hc : c ∈ U.lower) (distinct : a ≠ c)
    (first : M.proposition1218OvAdjacentIn U.state a b)
    (last : M.proposition1218OvAdjacentIn U.state b c)
    (aThree : M.degreeIn U.state a = 3) (bFour : M.degreeIn U.state b = 4) (cThree : M.degreeIn U.state c = 3) :
    ∃ P : M.proposition1217Run,
      P.start = U.state ∧ P.steps = [(U.state, {a}), (U.state \ {a}, {b, c})] ∧
      P.remaining = U.state \ {a, b, c} ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 ∧
      (∀ q ∈ U.lower \ {a}, M.degreeIn (U.state \ {a}) q = 3 ∨ M.degreeIn (U.state \ {a}) q = 4) ∧
      M.proposition1218LowerLayerNearProper hbond R P.remaining (U.lower \ {a, b, c}) ∧
      ∀ q ∈ U.lower \ {a, b, c}, M.degreeIn P.remaining q = 3 ∨ M.degreeIn P.remaining q = 4 := by
  classical
  obtain ⟨single, pair, intermediate, next⟩ := p1218_lowerLayer_triple_intermediate path acyclic
    regular noTwo state noReverse noPair ha hb hc distinct first last aThree bFour cThree
  have ba : b ≠ a := by intro equal; rw [equal] at bFour; omega
  have pairInside : ({b, c} : Finset M.Atom) ⊆ U.state \ {a} := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨state.carrier hb, by simpa using ba⟩, ?_⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨state.carrier hc, by simpa using distinct.symm⟩)
  let P : M.proposition1217Run := {
    start := U.state
    steps := [(U.state, {a}), (U.state \ {a}, {b, c})]
    piece_subset := by
      intro sa member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Finset.singleton_subset_iff.mpr (state.carrier ha)
      · exact pairInside
    elementary := by
      intro sa member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact M.pieceIsElementary_of_pieceIsThree single
      · exact M.pieceIsElementary_of_pieceIsThirtyThree pair
    chain := by simp
    head := by simp }
  have remaining : P.remaining = U.state \ {a, b, c} := by
    change (U.state \ {a}) \ {b, c} = U.state \ {a, b, c}
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have singleNotFour : ¬ M.PieceIsFour U.state {a} := fun four =>
    M.false_of_pieceIsSingleOfDegree (M.pieceIsSingleOfDegree_of_pieceIsThree single)
      (M.pieceIsSingleOfDegree_of_pieceIsFour four) (by decide)
  have pairNotFour : ¬ M.PieceIsFour (U.state \ {a}) {b, c} := by
    intro four
    have one := M.card_eq_one_of_pieceIsFour four
    have two := M.card_eq_two_of_pieceIsThirtyThree pair
    omega
  have singleNotPair : ¬ M.PieceIsThirtyThree U.state {a} := by
    intro thirty
    have one := M.card_eq_one_of_pieceIsThree single
    have two := M.card_eq_two_of_pieceIsThirtyThree thirty
    omega
  refine ⟨P, rfl, rfl, remaining, ?_, ?_, ?_, intermediate, ?_, ?_⟩
  · intro sa member
    change sa ∈ [(U.state, {a}), (U.state \ {a}, {b, c})] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact Or.inl single
    · exact Or.inr pair
  · change ([(U.state, {a}), (U.state \ {a}, {b, c})].countP
      fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0
    simp [singleNotFour, pairNotFour]
  · simp [P, singleNotPair, pair]
  · exact remaining ▸ next
  · rw [remaining]
    exact p1218_lowerLayer_nearProper_degrees next

end Boltzmann.Molecule.RawIncidence
