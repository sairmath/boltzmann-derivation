module

public import Boltzmann.Molecule.Cutting.Prop1218UpperSingleLowerGeometry

/-!
# Execute the legal upper singleton and its finite lower repair

The actual singleton branch of MAINUD (3) supplies the lower geometry to
(4)--(5). The same original Run records that singleton followed by the
constructed repair trace. It removes precisely the chosen upper atom,
restores lower properness, and retains exact Four and 33 accounting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The legal singleton branch followed by the actual finite lower repair.
The selected upper degree, proper lower source and absence of a marked
lower neighbour are source conditions; every endpoint and count is produced. -/
theorem p1218_upper_single_normalize_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p : M.Atom} (hp : p ∈ U.upper)
    (degree : M.degreeIn U.state p = 3 ∨ M.degreeIn U.state p = 4)
    (noMarked : ∀ q ∈ U.lower, M.degreeIn U.state q = 3 →
      ¬ M.proposition1218OvAdjacentIn U.state p q) :
    ∃ N P : M.proposition1217Run,
      N.start = U.state \ {p} ∧
      M.proposition1218LowerLayerRepairTrace hbond (U.state \ {p}) U.lower N.steps
        N.remaining (U.lower ∩ N.remaining) ∧
      P.start = U.state ∧ P.steps = (U.state, {p}) :: N.steps ∧ P.remaining = N.remaining ∧
      M.proposition1218StageThreeOvProper hbond P.remaining (U.lower ∩ P.remaining) ∧
      M.proposition1218LowerLayerNearProper hbond U.state P.remaining (U.lower ∩ P.remaining) ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount = (if M.degreeIn U.state p = 4 then 1 else 0) ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
        N.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ∧
      (∀ sa ∈ N.steps, sa.2 ⊆ U.lower) ∧
      (∀ sa ∈ P.steps, ∀ q ∈ U.lower ∩ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      U.lower.card ≤ (U.lower ∩ P.remaining).card +
        3 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ∧
      P.remaining \ U.lower = U.upper \ {p} ∧
      U.upper ∩ P.remaining = U.upper \ {p} ∧
      (U.upper ∩ P.remaining).card < U.upper.card := by
  classical
  let V := U.afterFreeCut {p}
  have lower : V.lower = U.lower := by
    change U.lower ∩ (U.state \ {p}) = U.lower
    apply Finset.inter_eq_left.mpr
    intro q hq
    refine Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U hq, ?_⟩
    intro singleton
    exact Finset.disjoint_left.mp U.disjoint_parts
      ((Finset.mem_singleton.mp singleton).symm ▸ hp) hq
  have upper : V.upper = U.upper \ {p} := by
    change U.upper ∩ (U.state \ {p}) = U.upper \ {p}
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, proposition1217_upper_subset_state U h.1, h.2⟩⟩
  have initial : M.proposition1218LowerLayerNearProper hbond U.state V.state V.lower := by
    rw [lower]
    exact p1218_upper_single_lower_nearProper path acyclic regular noTwo proper noReverse none hp noMarked
  have vNoReverse : ∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b := by
    intro a ha b hb
    exact noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
  obtain ⟨N, nStart, trace, nProper, nState, nShapes, nFour, nCuts, nDegrees, _, nCost, nUpper⟩ :=
    p1218_lowerLayer_normalization_exists path acyclic regular noTwo initial vNoReverse
  rw [lower] at trace nProper nState nCuts nDegrees nCost nUpper
  rw [upper] at nUpper
  have shape : M.PieceIsThree U.state {p} ∨ M.PieceIsFour U.state {p} := degree.elim
    (fun three => Or.inl (M.pieceIsThree_of_degreeIn_eq_three path regular three))
    (fun four => Or.inr (M.pieceIsFour_of_degreeIn_eq_four path regular four))
  have elementary : M.PieceIsElementary U.state {p} := shape.elim
    M.pieceIsElementary_of_pieceIsThree M.pieceIsElementary_of_pieceIsFour
  let P := M.p1218_prependSingleton U.state p N nStart (proposition1217_upper_subset_state U hp) elementary
  have remaining : P.remaining = N.remaining := p1218_prependSingleton_remaining U.state p N nStart
    (proposition1217_upper_subset_state U hp) elementary
  have noPair : ¬ M.PieceIsThirtyThree U.state {p} := by
    intro pair
    have two := M.card_eq_two_of_pieceIsThirtyThree pair
    simp only [Finset.card_singleton] at two
    omega
  have count : P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
      N.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
    change ((U.state, {p}) :: N.steps).countP _ = _
    simp [noPair]
  have upperRemaining : U.upper ∩ P.remaining = U.upper \ {p} := by
    rw [remaining]
    ext q
    constructor
    · intro member
      obtain ⟨inUpper, inN⟩ := Finset.mem_inter.mp member
      rw [← nUpper]
      exact Finset.mem_sdiff.mpr ⟨inN, Finset.disjoint_left.mp U.disjoint_parts inUpper⟩
    · intro member
      have inUpper := (Finset.mem_sdiff.mp member).1
      rw [← nUpper] at member
      exact Finset.mem_inter.mpr ⟨inUpper, (Finset.mem_sdiff.mp member).1⟩
  refine ⟨N, P, nStart, trace, rfl, rfl, remaining, ?_, ?_, ?_, ?_, count, nCuts, ?_, ?_, ?_,
    upperRemaining, ?_⟩
  · rw [remaining]
    exact nProper
  · rw [remaining]
    exact nState
  · intro sa member
    change sa ∈ (U.state, {p}) :: N.steps at member
    rcases List.mem_cons.mp member with rfl | tail
    · exact shape.elim Or.inl (fun four => Or.inr (Or.inl four))
    · exact (nShapes sa tail).elim Or.inl (fun pair => Or.inr (Or.inr pair))
  · change ((U.state, {p}) :: N.steps).countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) = _
    change N.steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0 at nFour
    rcases degree with three | four
    · have notFour : ¬ M.PieceIsFour U.state {p} := fun h =>
        M.false_of_pieceIsSingleOfDegree
          (M.pieceIsSingleOfDegree_of_pieceIsThree (M.pieceIsThree_of_degreeIn_eq_three path regular three))
          (M.pieceIsSingleOfDegree_of_pieceIsFour h) (by decide)
      simp [nFour, notFour, three]
    · have fourShape := M.pieceIsFour_of_degreeIn_eq_four path regular four
      simp [nFour, fourShape, four]
  · intro sa member q alive
    change sa ∈ (U.state, {p}) :: N.steps at member
    rcases List.mem_cons.mp member with rfl | tail
    · exact proper.2.1 q (Finset.mem_inter.mp alive).1
    · exact nDegrees sa tail q alive
  · rw [remaining, count]
    exact nCost
  · rw [remaining]
    exact nUpper
  · rw [upperRemaining]
    have size := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hp)
    simp only [Finset.card_singleton] at size
    omega

end Boltzmann.Molecule.RawIncidence
