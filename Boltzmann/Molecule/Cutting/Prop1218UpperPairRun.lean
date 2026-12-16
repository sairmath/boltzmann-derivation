module

public import Boltzmann.Molecule.Cutting.Prop1218UpperPairLowerGeometry

/-!
# The actual elementary prefix of MAINUD's upper/lower pair branch

When the upper atom has degree three the pair is an actual 33. When it
has degree four, the elementary refinement records the lower Three first
and the surviving upper Three second. The source geometry controls every
intermediate lower degree, and the endpoint removes exactly the pair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Construct the literal elementary upper/lower pair prefix, with the
specified split at upper degree four, its own counts, and derived endpoint
lower geometry. Every recorded lower degree is three or four. -/
theorem p1218_upper_pair_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p q : M.Atom} (hp : p ∈ U.upper) (hq : q ∈ U.lower)
    (near : M.proposition1218OvAdjacentIn U.state p q)
    (pDegree : M.degreeIn U.state p = 3 ∨ M.degreeIn U.state p = 4)
    (qThree : M.degreeIn U.state q = 3) :
    ∃ H : M.proposition1217Run, H.start = U.state ∧
      H.steps = (if M.degreeIn U.state p = 3 then [(U.state, {p, q})]
        else [(U.state, {q}), (U.state \ {q}, {p})]) ∧
      H.remaining = U.state \ {p, q} ∧
      (∀ sa ∈ H.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      H.fourCount = 0 ∧
      H.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
        (if M.degreeIn U.state p = 3 then 1 else 0) ∧
      (∀ sa ∈ H.steps, sa.2 ⊆ ({p, q} : Finset M.Atom)) ∧
      (∀ sa ∈ H.steps, ∀ x ∈ U.lower ∩ sa.1, M.degreeIn sa.1 x = 3 ∨ M.degreeIn sa.1 x = 4) ∧
      M.proposition1218LowerLayerNearProper hbond U.state H.remaining (U.lower \ {q}) := by
  classical
  have distinct : p ≠ q := fun equal => Finset.disjoint_left.mp U.disjoint_parts (equal ▸ hp) hq
  have pState := proposition1217_upper_subset_state U hp
  have qState := proposition1217_lower_subset_state U hq
  have final := p1218_upper_pair_lower_nearProper path acyclic regular noTwo proper noReverse none hp hq near qThree
  by_cases pThree : M.degreeIn U.state p = 3
  · have shape := p1218_pieceIsThirtyThree_of_ovAdjacent path regular near pThree qThree
    let H : M.proposition1217Run := {
      start := U.state
      steps := [(U.state, {p, q})]
      piece_subset := by
        intro sa member
        have same := List.mem_singleton.mp member
        subst sa
        exact Finset.insert_subset_iff.mpr ⟨pState, Finset.singleton_subset_iff.mpr qState⟩
      elementary := by simpa only [List.mem_singleton, forall_eq] using M.pieceIsElementary_of_pieceIsThirtyThree shape
      chain := by simp
      head := by simp }
    have notFour : ¬ M.PieceIsFour U.state {p, q} := by
      intro four
      have one := M.card_eq_one_of_pieceIsFour four
      have two := M.card_eq_two_of_pieceIsThirtyThree shape
      omega
    refine ⟨H, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, final⟩
    · simp [H, pThree]
    · intro sa member
      have same := List.mem_singleton.mp member
      subst sa
      exact Or.inr shape
    · change ([(U.state, {p, q})].countP fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0
      simp [notFour]
    · simp [H, shape, pThree]
    · intro sa member
      have same := List.mem_singleton.mp member
      subst sa
      exact Finset.Subset.refl _
    · intro sa member x alive
      have same := List.mem_singleton.mp member
      subst sa
      exact proper.2.1 x (Finset.mem_inter.mp alive).1
  · have pFour := pDegree.resolve_left pThree
    have drop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo pState distinct near
    rw [← Finset.sdiff_singleton_eq_erase, pFour] at drop
    have pThreeAfter : M.degreeIn (U.state \ {q}) p = 3 := by omega
    have first := M.pieceIsThree_of_degreeIn_eq_three path regular qThree
    have second := M.pieceIsThree_of_degreeIn_eq_three path regular pThreeAfter
    let H : M.proposition1217Run := {
      start := U.state
      steps := [(U.state, {q}), (U.state \ {q}, {p})]
      piece_subset := by
        intro sa member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact Finset.singleton_subset_iff.mpr qState
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨pState, by simpa using distinct⟩)
      elementary := by
        intro sa member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact M.pieceIsElementary_of_pieceIsThree first
        · exact M.pieceIsElementary_of_pieceIsThree second
      chain := by simp
      head := by simp }
    have remaining : H.remaining = U.state \ {p, q} := by
      change (U.state \ {q}) \ {p} = _
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have notFourFirst : ¬ M.PieceIsFour U.state {q} := fun four =>
      M.false_of_pieceIsSingleOfDegree (M.pieceIsSingleOfDegree_of_pieceIsThree first)
        (M.pieceIsSingleOfDegree_of_pieceIsFour four) (by decide)
    have notFourSecond : ¬ M.PieceIsFour (U.state \ {q}) {p} := fun four =>
      M.false_of_pieceIsSingleOfDegree (M.pieceIsSingleOfDegree_of_pieceIsThree second)
        (M.pieceIsSingleOfDegree_of_pieceIsFour four) (by decide)
    have notPairFirst : ¬ M.PieceIsThirtyThree U.state {q} := fun pair =>
      M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree first)
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
    have notPairSecond : ¬ M.PieceIsThirtyThree (U.state \ {q}) {p} := fun pair =>
      M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree second)
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
    refine ⟨H, rfl, ?_, remaining, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [H, pThree]
    · intro sa member
      change sa ∈ [(U.state, {q}), (U.state \ {q}, {p})] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Or.inl first
      · exact Or.inl second
    · change ([(U.state, {q}), (U.state \ {q}, {p})].countP
        fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0
      simp [notFourFirst, notFourSecond]
    · simp [H, notPairFirst, notPairSecond, pThree]
    · intro sa member
      change sa ∈ [(U.state, {q}), (U.state \ {q}, {p})] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · simp
      · simp
    · intro sa member x alive
      change sa ∈ [(U.state, {q}), (U.state \ {q}, {p})] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact proper.2.1 x (Finset.mem_inter.mp alive).1
      · have single := p1218_lowerLayer_proper_single_nearProper path acyclic regular noTwo hbond U
          noReverse proper hq qThree
        apply p1218_lowerLayer_nearProper_degrees single x
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp alive).1,
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp alive).2).2⟩
    · rw [remaining]
      exact final

end Boltzmann.Molecule.RawIncidence
