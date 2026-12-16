module

public import Boltzmann.Molecule.Cutting.Prop1218UpperPairRun

/-!
# Execute the upper/lower pair and its actual lower normalization

The elementary pair prefix and the finite priority-respecting lower repair
are joined as one original Run. Its endpoint restores lower properness and
removes exactly one upper atom. The lower atom cost is charged to that same
Run's actual 33 count, with one exception only at an upper degree-four seed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The legal pair branch followed by its internally constructed lower
repair. The three/four split is recorded literally, with no output oracle. -/
theorem p1218_upper_pair_normalize_exists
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
    ∃ H N P : M.proposition1217Run,
      H.start = U.state ∧
      H.steps = (if M.degreeIn U.state p = 3 then [(U.state, {p, q})]
        else [(U.state, {q}), (U.state \ {q}, {p})]) ∧
      H.remaining = U.state \ {p, q} ∧ N.start = H.remaining ∧
      M.proposition1218LowerLayerRepairTrace hbond (U.state \ {p, q}) (U.lower \ {q})
        N.steps N.remaining (U.lower ∩ N.remaining) ∧
      P.start = U.state ∧ P.steps = H.steps ++ N.steps ∧ P.remaining = N.remaining ∧
      M.proposition1218StageThreeOvProper hbond P.remaining (U.lower ∩ P.remaining) ∧
      M.proposition1218LowerLayerNearProper hbond U.state P.remaining (U.lower ∩ P.remaining) ∧
      (∀ sa ∈ P.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
        N.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          (if M.degreeIn U.state p = 3 then 1 else 0) ∧
      (∀ sa ∈ N.steps, sa.2 ⊆ U.lower) ∧
      (∀ sa ∈ P.steps, ∀ x ∈ U.lower ∩ sa.1, M.degreeIn sa.1 x = 3 ∨ M.degreeIn sa.1 x = 4) ∧
      U.lower.card ≤ (U.lower ∩ P.remaining).card +
        3 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          (if M.degreeIn U.state p = 4 then 1 else 0) ∧
      P.remaining \ U.lower = U.upper \ {p} ∧
      U.upper ∩ P.remaining = U.upper \ {p} ∧
      (U.upper ∩ P.remaining).card < U.upper.card := by
  classical
  obtain ⟨H, hStart, hSteps, hRemaining, hShapes, hFour, hCount, _, hDegrees, geometry⟩ :=
    p1218_upper_pair_run path acyclic regular noTwo proper noReverse none hp hq near pDegree qThree
  let V := U.afterFreeCut {p, q}
  have lower : V.lower = U.lower \ {q} := by
    change U.lower ∩ (U.state \ {p, q}) = U.lower \ {q}
    ext x
    constructor
    · intro member
      obtain ⟨inLower, rest⟩ := Finset.mem_inter.mp member
      obtain ⟨_, outside⟩ := Finset.mem_sdiff.mp rest
      exact Finset.mem_sdiff.mpr ⟨inLower, fun atQ => outside (Finset.mem_insert_of_mem atQ)⟩
    · intro member
      obtain ⟨inLower, notQ⟩ := Finset.mem_sdiff.mp member
      refine Finset.mem_inter.mpr ⟨inLower, Finset.mem_sdiff.mpr
        ⟨proposition1217_lower_subset_state U inLower, ?_⟩⟩
      intro pair
      rcases Finset.mem_insert.mp pair with atP | atQ
      · exact Finset.disjoint_left.mp U.disjoint_parts (atP.symm ▸ hp) inLower
      · exact notQ atQ
  have upper : V.upper = U.upper \ {p} := by
    change U.upper ∩ (U.state \ {p, q}) = U.upper \ {p}
    ext x
    constructor
    · intro member
      obtain ⟨inUpper, rest⟩ := Finset.mem_inter.mp member
      obtain ⟨_, outside⟩ := Finset.mem_sdiff.mp rest
      exact Finset.mem_sdiff.mpr ⟨inUpper, fun atP => outside (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp atP)))⟩
    · intro member
      obtain ⟨inUpper, notP⟩ := Finset.mem_sdiff.mp member
      refine Finset.mem_inter.mpr ⟨inUpper, Finset.mem_sdiff.mpr
        ⟨proposition1217_upper_subset_state U inUpper, ?_⟩⟩
      intro pair
      rcases Finset.mem_insert.mp pair with atP | atQ
      · exact notP (Finset.mem_singleton.mpr atP)
      · exact Finset.disjoint_left.mp U.disjoint_parts inUpper ((Finset.mem_singleton.mp atQ).symm ▸ hq)
  have initial : M.proposition1218LowerLayerNearProper hbond U.state V.state V.lower := by
    rw [lower]
    rw [hRemaining] at geometry
    exact geometry
  have vNoReverse : ∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b := by
    intro a ha b hb
    exact noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
  obtain ⟨N, nStart, trace, nProper, nState, nShapes, nFour, nCuts, nDegrees, _, nCost, nUpper⟩ :=
    p1218_lowerLayer_normalization_exists path acyclic regular noTwo initial vNoReverse
  have nStartH : N.start = H.remaining := nStart.trans hRemaining.symm
  have nStartPair : N.start = U.state \ {p, q} := nStart
  have nSubset : N.remaining ⊆ U.state \ {p, q} := nStartPair ▸ p1218_remaining_subset N.start N.steps
  have qAbsent {x : M.Atom} (alive : x ∈ N.remaining) : x ∉ ({q} : Finset M.Atom) :=
    fun atQ => (Finset.mem_sdiff.mp (nSubset alive)).2 (Finset.mem_insert_of_mem atQ)
  rw [lower] at trace nProper nState nCuts nDegrees nCost nUpper
  rw [upper] at nUpper
  have terminalLower : (U.lower \ {q}) ∩ N.remaining = U.lower ∩ N.remaining := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qAbsent h.2⟩, h.2⟩⟩
  rw [terminalLower] at trace nProper nState nCost
  have outside : N.remaining \ U.lower = U.upper \ {p} := by
    rw [← nUpper]
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · exact fun h => ⟨h.1, fun inside => h.2 inside.1⟩
    · exact fun h => ⟨h.1, fun inside => h.2 ⟨inside, qAbsent h.1⟩⟩
  let P := H.appendRun N nStartH
  have remaining : P.remaining = N.remaining := H.appendRun_remaining N nStartH
  have count : P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
      N.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        (if M.degreeIn U.state p = 3 then 1 else 0) := by
    change (H.steps ++ N.steps).countP _ = _
    rw [List.countP_append, hCount, Nat.add_comm]
  have upperRemaining : U.upper ∩ P.remaining = U.upper \ {p} := by
    rw [remaining]
    ext x
    constructor
    · intro member
      obtain ⟨inUpper, inN⟩ := Finset.mem_inter.mp member
      rw [← outside]
      exact Finset.mem_sdiff.mpr ⟨inN, Finset.disjoint_left.mp U.disjoint_parts inUpper⟩
    · intro member
      have inUpper := (Finset.mem_sdiff.mp member).1
      rw [← outside] at member
      exact Finset.mem_inter.mpr ⟨inUpper, (Finset.mem_sdiff.mp member).1⟩
  refine ⟨H, N, P, hStart, hSteps, hRemaining, nStartH, trace, hStart, rfl, remaining,
    ?_, ?_, ?_, ?_, count, ?_, ?_, ?_, ?_, upperRemaining, ?_⟩
  · rw [remaining]
    exact nProper
  · rw [remaining]
    exact nState
  · intro sa member
    exact (List.mem_append.mp member).elim (hShapes sa) (nShapes sa)
  · change (H.appendRun N nStartH).fourCount = 0
    rw [proposition1217Run.appendRun_fourCount, hFour, nFour, Nat.zero_add]
  · intro sa member
    exact (nCuts sa member).trans Finset.sdiff_subset
  · intro sa member x alive
    rcases List.mem_append.mp member with head | tail
    · exact hDegrees sa head x alive
    · have saSubset : sa.1 ⊆ U.state \ {p, q} :=
        nStartPair ▸ proposition1217_state_subset_of_mem N.chain N.piece_subset N.head tail
      apply nDegrees sa tail x
      obtain ⟨inLower, inState⟩ := Finset.mem_inter.mp alive
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨inLower,
        fun atQ => (Finset.mem_sdiff.mp (saSubset inState)).2 (Finset.mem_insert_of_mem atQ)⟩, inState⟩
  · rw [remaining, count]
    have size := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hq)
    simp only [Finset.card_singleton] at size
    rcases pDegree with three | four
    · rw [ite_eq_left three, ite_eq_right (by omega)]
      omega
    · rw [ite_eq_right (by omega), ite_eq_left four]
      omega
  · rw [remaining]
    exact outside
  · rw [upperRemaining]
    have size := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hp)
    simp only [Finset.card_singleton] at size
    omega

end Boltzmann.Molecule.RawIncidence
