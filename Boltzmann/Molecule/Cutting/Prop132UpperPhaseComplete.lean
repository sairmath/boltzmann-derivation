module

public import Boltzmann.Molecule.Cutting.Prop132UpperFocusRun

/-!
# One complete original 2CONNUP upper phase

The canonical input produces its actual preferred-lowest anchor. Its
first prescribed cut and the constructed frozen-focus tail form one
original Run. Exhaustion restores canonical boundary geometry for cleanup;
the only possible Four is the anchor and each actual pair is 33A.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- These actual 2CONNUP shapes exclude both forbidden piece classes. -/
theorem p132_shape_noExceptional {S B : Finset M.Atom}
    (shape : M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨ M.PieceIsFour S B ∨ M.PieceIsThirtyThreeA S B) :
    ¬ M.PieceIsThirtyThreeB S B ∧ ¬ M.PieceIsFortyFour S B := by
  constructor
  · intro bad
    have two := M.card_eq_two_of_pieceIsThirtyThree bad.1
    rcases shape with h | h | h | h
    · have one := M.card_eq_one_of_pieceIsTwo h
      omega
    · have one := M.card_eq_one_of_pieceIsThree h
      omega
    · have one := M.card_eq_one_of_pieceIsFour h
      omega
    · exact bad.2 h
  · intro bad
    rcases shape with h | h | h | h
    · have one := M.card_eq_one_of_pieceIsTwo h
      have two := M.card_eq_two_of_pieceIsFortyFour bad
      omega
    · have one := M.card_eq_one_of_pieceIsThree h
      have two := M.card_eq_two_of_pieceIsFortyFour bad
      omega
    · have one := M.card_eq_one_of_pieceIsFour h
      have two := M.card_eq_two_of_pieceIsFortyFour bad
      omega
    · have count := M.card_eq_two_of_pieceIsThirtyThree h.1
      obtain ⟨a, member⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
      have three := M.pieceDegree_eq_three_of_pieceIsThirtyThree h.1 a member
      have four := M.pieceDegree_eq_four_of_pieceIsFortyFour bad a member
      omega

private theorem shape_pair_iff {S B : Finset M.Atom}
    (shape : M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨ M.PieceIsFour S B ∨ M.PieceIsThirtyThreeA S B) :
    M.PieceIsThirtyThreeA S B ↔ B.card = 2 := by
  constructor
  · exact fun pair => M.card_eq_two_of_pieceIsThirtyThree pair.1
  · intro count
    rcases shape with two | three | four | pair
    · have one := M.card_eq_one_of_pieceIsTwo two
      omega
    · have one := M.card_eq_one_of_pieceIsThree three
      omega
    · have one := M.card_eq_one_of_pieceIsFour four
      omega
    · exact pair

/-- Construct a whole original upper phase, with its literal source choice,
actual pair trace, terminal carriers, and exact Four and pair counters. -/
theorem p132_upper_phase_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (source current : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond current)
    (lower : current.lower = source.lower ∩ current.state) (nonempty : current.upper.Nonempty) :
    ∃ (n : M.Atom) (B : Finset M.Atom) (R : M.proposition1217Run) (V : M.proposition1217UD),
      n ∈ current.upper ∧
      (if (M.proposition132UpperCandidates current).Nonempty
        then M.IsLowestIn (M.proposition132UpperCandidates current) n
        else M.IsLowestIn current.upper n) ∧
      M.proposition132UpperCut source current.state n B ∧
      R.start = current.state ∧ R.steps.head? = some (current.state, B) ∧ R.remaining = V.state ∧
      M.proposition132UpperFocusTrace source (M.proposition132UpperFocus current n) current.state R.steps V.state ∧
      V.state ⊆ current.state ∧ n ∉ V.state ∧ V.state.card < current.state.card ∧
      V.upper = current.upper ∩ V.state ∧ V.lower = current.lower ∩ V.state ∧
      M.proposition132UpperFocus current n ∩ V.state = ∅ ∧ M.proposition1218StageOneInvariant hbond V ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = (if M.degreeIn current.state n = 4 then 1 else 0) ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  obtain ⟨n, upper, lowest, _, focusUpper, full, _, _, _⟩ :=
    p132_next_upper_anchor path acyclic regular top bottom current canonical nonempty
  obtain ⟨B, cut⟩ := p132_upper_cut_exists source current.state n
  have alive := proposition1217_upper_subset_state current upper
  obtain ⟨nCut, inside⟩ := p132_upper_cut_members alive cut
  let next := current.afterFreeCut B
  have focusState : M.proposition132UpperFocus current n ⊆ current.state :=
    fun _ member => proposition1217_upper_subset_state current (focusUpper member)
  have nextInv : M.proposition132UpperPhaseGeometry next
      (M.proposition132UpperFocus current n ∩ next.state) := by
    change M.proposition132UpperPhaseGeometry next
      (M.proposition132UpperFocus current n ∩ (current.state \ B))
    rw [p1218_phase_inter_cut_of_subset focusState]
    exact p132_phaseGeometry_after_first_cut path acyclic regular noTwo top bottom canonical lower upper full cut
  have nextLower : next.lower = source.lower ∩ next.state := by
    change current.lower ∩ (current.state \ B) = source.lower ∩ (current.state \ B)
    rw [lower, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset]
  have nextNoReverse : ∀ a ∈ next.lower, ∀ b ∈ next.upper, ¬ M.Parent a b := by
    intro a ha b hb
    exact canonical.1.2.2.2.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
  have anchorCut : n ∉ next.state := fun member => (Finset.mem_sdiff.mp member).2 nCut
  obtain ⟨Q, V, start, remaining, trace, subset, upperFinal, lowerFinal, finalGeometry,
      exhausted, shapes, qFour, _⟩ := p132_upper_focus_tail_exists path acyclic regular noTwo top bottom
        source current n canonical.1.2.2.2.2 next nextNoReverse nextLower anchorCut nextInv
  have baseInv := proposition1218StageOneInvariant_of_canonical canonical
  have shape := p132_upper_cut_pieceShape path acyclic regular noTwo top bottom lower
    baseInv.noReverse baseInv.noBottom baseInv.monoProperty upper cut
  have elementary := p132_upper_cut_elementary path acyclic regular noTwo top bottom lower
    baseInv.noReverse baseInv.noBottom baseInv.monoProperty upper cut
  let R := M.p1218_prependPiece current.state B Q start inside elementary
  have rest : R.remaining = Q.remaining := p1218_prependPiece_remaining current.state B Q start inside elementary
  have upperIdentity : V.upper = current.upper ∩ V.state := by
    calc V.upper = (current.upper ∩ next.state) ∩ V.state := upperFinal
      _ = current.upper ∩ V.state := by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
  have lowerIdentity : V.lower = current.lower ∩ V.state := by
    calc V.lower = (current.lower ∩ next.state) ∩ V.state := lowerFinal
      _ = current.lower ∩ V.state := by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
  have upperSubset : V.upper ⊆ current.upper := upperIdentity ▸ Finset.inter_subset_left
  have lowerSubset : V.lower ⊆ current.lower := lowerIdentity ▸ Finset.inter_subset_left
  have noTop : M.NoCTopFixedEndIn V.state V.upper := by
    simpa only [exhausted, Finset.sdiff_empty] using finalGeometry.noTop
  have finalInv : M.proposition1218StageOneInvariant hbond V :=
    ⟨M.opt1_isForestIn_of_subset hbond upperSubset baseInv.upperForest,
      M.opt1_isForestIn_of_subset hbond lowerSubset baseInv.lowerForest,
      fun a ha b hb => baseInv.noReverse a (lowerSubset ha) b (upperSubset hb),
      noTop, finalGeometry.lowerNoBottom⟩
  have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    change sa ∈ (current.state, B) :: Q.steps at member
    rcases List.mem_cons.mp member with rfl | member
    · exact shape
    · rcases shapes sa member with two | three | pair
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inr pair))
  have firstFour : M.PieceIsFour current.state B ↔ M.degreeIn current.state n = 4 := by
    cases cut with
    | single _ =>
        constructor
        · rintro ⟨a, equal, degree⟩
          have same : a = n := Finset.singleton_inj.mp equal.symm
          subst a
          rw [M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)] at degree
          exact degree
        · exact M.pieceIsFour_of_degreeIn_eq_four path regular
    | @pair k nThree member _ _ =>
        have kLower := p132_connection_lower_of_retained lower member
        have different : n ≠ k := fun equal => Finset.disjoint_left.mp current.disjoint_parts (equal ▸ upper) kLower
        constructor
        · intro four
          have count := M.card_eq_one_of_pieceIsFour four
          rw [Finset.card_pair different] at count
          omega
        · intro four
          omega
  have nGone : n ∉ V.state := fun member => anchorCut (subset member)
  refine ⟨n, B, R, V, upper, lowest, cut, rfl, rfl, rest.trans remaining, ?_,
    subset.trans Finset.sdiff_subset, nGone, ?_, upperIdentity, lowerIdentity, exhausted, finalInv,
    allShapes, ?_, ?_⟩
  · apply proposition132UpperFocusTrace.cons (m := n) ?_ cut trace
    rw [Finset.inter_eq_left.mpr focusState]
    have highest := p1218_stageFive_anchor_highest acyclic alive
    exact ⟨Finset.mem_inter.mpr ⟨upper, highest.1⟩,
      fun a ha => highest.2 a (Finset.mem_inter.mp ha).2⟩
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (subset.trans Finset.sdiff_subset)]
    exact ⟨n, alive, nGone⟩
  · change List.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) ((current.state, B) :: Q.steps) = _
    have qCount : List.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) Q.steps = 0 := qFour
    simp only [List.countP_cons, qCount, firstFour, decide_eq_true_eq, Nat.zero_add]
  · change List.countP _ R.steps = _
    apply List.countP_congr
    intro sa member
    simpa only [decide_eq_true_eq] using shape_pair_iff (allShapes sa member)

end Boltzmann.Molecule.RawIncidence
