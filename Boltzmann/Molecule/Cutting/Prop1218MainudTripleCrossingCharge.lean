module

public import Boltzmann.Molecule.Cutting.Prop1218MainudPairCrossingCharge

/-!
# Crossing capacity of a priority-respecting lower repair triple

Along a chain or fork each new child adds at most one original crossing.
At a merge the two internal top ports cover every crossing through the
middle atom. Pair priority separates these two ports. Hence the actual
three-atom repair carrier meets at most four original crossing identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Three lower atoms in an actual distance-two repair meet at most four
original UD crossings, retaining all maximal segments and original edges. -/
theorem p1218_lower_triple_crossing_union_card_le_four
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    {S : Finset M.Atom} {a b c : M.Atom}
    (aLower : a ∈ U.lower) (bLower : b ∈ U.lower) (cLower : c ∈ U.lower)
    (distinct : a ≠ c) (unrelated : ¬ M.proposition1218OvAdjacentIn S a c)
    (first : M.proposition1218OvAdjacentIn S a b)
    (last : M.proposition1218OvAdjacentIn S b c) :
    (M.proposition1218UDConnectionsThrough E a ∪ M.proposition1218UDConnectionsThrough E b ∪
      M.proposition1218UDConnectionsThrough E c).card ≤ 4 := by
  classical
  let through := M.proposition1218UDConnectionsThrough E
  have childPort {x y : M.Atom} (parent : M.OvParentIn S x y) :
      ∃ p ∈ M.topPortsAt y, M.SegmentIntact S (M.portEdge p) ∧ x ∈ M.segmentAtoms (M.portEdge p) := by
    obtain ⟨r, owner, side, intact, _different, sees⟩ := parent
    obtain ⟨p, pOwner, pSide, same, back⟩ := M.exists_top_port_of_seesAtom_bottom side sees
    refine ⟨p, (M.mem_topPortsAt y p).mpr ⟨pOwner, pSide⟩,
      (M.segmentIntact_congr S same).mp intact, ?_⟩
    rw [← owner]
    exact M.mem_segmentAtoms_of_seesAtom back
  have addChild {x y : M.Atom} (yLower : y ∈ U.lower) (parent : M.OvParentIn S x y)
      (A : Finset M.Edge) (contains : through x ⊆ A) : (A ∪ through y).card ≤ A.card + 1 := by
    obtain ⟨p, port, _intact, other⟩ := childPort parent
    have bound := p1218_lower_crossing_difference_card_le_one path top noReverse
      connections yLower port other
    have subset : through y \ A ⊆ through y \ through x := by
      intro e member
      obtain ⟨atY, absent⟩ := Finset.mem_sdiff.mp member
      exact Finset.mem_sdiff.mpr ⟨atY, fun atX => absent (contains atX)⟩
    have difference : (through y \ A).card ≤ 1 := (Finset.card_le_card subset).trans bound
    have cover : A ∪ through y = A ∪ (through y \ A) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [cover]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left difference _)
  have pairAB : (through a ∪ through b).card ≤ 3 :=
    p1218_lower_adjacent_crossing_union_card_le_three path top noReverse connections aLower bLower first
  have pairBC : (through b ∪ through c).card ≤ 3 :=
    p1218_lower_adjacent_crossing_union_card_le_three path top noReverse connections bLower cLower last
  rcases last with down | up
  · exact (addChild cLower down (through a ∪ through b) Finset.subset_union_right).trans (by omega)
  · rcases first with down | upFirst
    · obtain ⟨p, pTop, pIntact, aOn⟩ := childPort down
      obtain ⟨q, qTop, _qIntact, cOn⟩ := childPort up
      have portsDistinct : p ≠ q := by
        intro equal
        have cOnP : c ∈ M.segmentAtoms (M.portEdge p) := equal.symm ▸ cOn
        exact unrelated (M.ovParentIn_or_of_common_segment path pIntact aOn cOnP distinct)
      have allPorts : M.topPortsAt b = {p, q} := by
        apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · exact Finset.insert_subset_iff.mpr ⟨pTop, Finset.singleton_subset_iff.mpr qTop⟩
        · rw [M.card_topPortsAt top b, Finset.card_pair portsDistinct]
      have covered : through b ⊆ through a ∪ through c := by
        intro e member
        obtain ⟨original, onB⟩ := Finset.mem_filter.mp member
        obtain ⟨r, rTop, same⟩ := p1218_topPort_of_lower_mem_udConnection_segment path noReverse
          (connections e original) bLower onB
        rw [allPorts] at rTop
        rcases Finset.mem_insert.mp rTop with equal | singleton
        · rw [equal] at same
          apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨original, by rw [M.segmentAtoms_congr same]; exact aOn⟩
        · have equal := Finset.mem_singleton.mp singleton
          rw [equal] at same
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨original, by rw [M.segmentAtoms_congr same]; exact cOn⟩
      have subset : through a ∪ through b ∪ through c ⊆ through a ∪ through c := by
        intro e member
        rcases Finset.mem_union.mp member with first | atC
        · exact (Finset.mem_union.mp first).elim (Finset.mem_union_left _) (fun atB => covered atB)
        · exact Finset.mem_union_right _ atC
      have aCount := p1218_lower_udConnectionsThrough_card_le_two path top noReverse connections aLower
      have cCount := p1218_lower_udConnectionsThrough_card_le_two path top noReverse connections cLower
      change (through a).card ≤ 2 at aCount
      change (through c).card ≤ 2 at cCount
      exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans (by omega))
    · have bound := (addChild aLower upFirst (through b ∪ through c) Finset.subset_union_left).trans
        (show (through b ∪ through c).card + 1 ≤ 4 by omega)
      simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using bound

end Boltzmann.Molecule.RawIncidence
