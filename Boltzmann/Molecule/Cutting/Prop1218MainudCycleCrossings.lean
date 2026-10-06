module

public import Boltzmann.Molecule.Cutting.Prop1218MainudRepairTraceCrossings

/-!
# Crossing charge of the same actual MAINUD local cycle

The Two and upper-single branches lose no lower atoms before repair.
A mixed pair loses one lower atom, meeting at most two original crossings.
Its degree-three branch pays from its actual 33 piece; its degree-four
branch retains the original exceptional anchor charge. The remainder is
the same recorded lower repair trace. This does not remove the exceptional
factor two or assert the original global five/one estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Charge original crossings removed by this actual local cycle to its
own 33 pieces and twice its original degree-four anchor exception. -/
theorem p1218_mainud_localTrace_crossing_charge
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    {origin U : M.proposition1217UD}
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection origin e)
    (lower : U.lower ⊆ origin.lower)
    {hbond : M.BondOrientationWellFormed} {p : M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)} {T : Finset M.Atom}
    (trace : M.proposition1218MainudLocalCycle hbond U p steps T) :
    ((U.lower \ T).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
      4 * steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        2 * (if M.degreeIn U.state p = 4 then 1 else 0) := by
  classical
  have notLower (member : p ∈ U.upper) : p ∉ U.lower :=
    fun hp => Finset.disjoint_left.mp U.disjoint_parts member hp
  cases trace with
  | two member degree noMarked =>
      have retained : U.lower ⊆ U.state \ {p} := by
        intro a ha
        exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U ha,
          fun cut => notLower member ((Finset.mem_singleton.mp cut) ▸ ha)⟩
      rw [Finset.sdiff_eq_empty_iff_subset.mpr retained]
      simp only [Finset.biUnion_empty, Finset.card_empty]
      exact Nat.zero_le _
  | repair cycle =>
      cases cycle with
      | @single rest T member proper degree noMarked tail =>
          have carrier : U.lower ⊆ U.state \ {p} := by
            intro a ha
            exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U ha,
              fun cut => notLower member ((Finset.mem_singleton.mp cut) ▸ ha)⟩
          have bound := p1218_lowerLayer_repairTrace_crossing_charge path acyclic regular noTwo top
            noReverse connections carrier lower tail
          have difference : U.lower \ (U.lower ∩ T) = U.lower \ T := by
            ext a
            simp only [Finset.mem_sdiff, Finset.mem_inter]
            tauto
          rw [difference] at bound
          rw [List.countP_cons]
          omega
      | @pair q rest T member proper degree qLower three near tail =>
          have carrier : U.lower \ {q} ⊆ U.state \ {p, q} := by
            intro a ha
            obtain ⟨ha, different⟩ := Finset.mem_sdiff.mp ha
            refine Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U ha, ?_⟩
            intro cut
            rcases Finset.mem_insert.mp cut with equal | cut
            · exact notLower member (equal ▸ ha)
            · exact different cut
          have bound := p1218_lowerLayer_repairTrace_crossing_charge path acyclic regular noTwo top
            noReverse connections carrier (Finset.sdiff_subset.trans lower) tail
          have qCount := p1218_lower_udConnectionsThrough_card_le_two path top noReverse
            connections (lower qLower)
          have cover : (U.lower \ T).biUnion (M.proposition1218UDConnectionsThrough E) ⊆
              M.proposition1218UDConnectionsThrough E q ∪
                ((U.lower \ {q}) \ (U.lower ∩ T)).biUnion (M.proposition1218UDConnectionsThrough E) := by
            intro e entry
            obtain ⟨a, removed, through⟩ := Finset.mem_biUnion.mp entry
            by_cases equal : a = q
            · exact Finset.mem_union_left _ (equal ▸ through)
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_sdiff.mp removed).1, by simpa using equal⟩,
                  fun alive => (Finset.mem_sdiff.mp removed).2 (Finset.mem_inter.mp alive).2⟩, through⟩)
          have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
          let front : List (Finset M.Atom × Finset M.Atom) :=
            if M.degreeIn U.state p = 3 then [(U.state, {p, q})]
            else [(U.state, {q}), (U.state \ {q}, {p})]
          have headPay : 2 ≤ 4 * front.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
              2 * (if M.degreeIn U.state p = 4 then 1 else 0) := by
            rcases degree with pThree | pFour
            · have pair := p1218_pieceIsThirtyThree_of_ovAdjacent path regular near pThree three
              simp [front, pThree, pair]
            · simp only [pFour, ite_eq_left, mul_one]
              omega
          change _ ≤ 4 * (front ++ rest).countP _ + _
          rw [List.countP_append]
          omega

end Boltzmann.Molecule.RawIncidence
