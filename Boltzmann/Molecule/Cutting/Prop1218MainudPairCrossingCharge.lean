module

public import Boltzmann.Molecule.Cutting.Prop1218MainudLostCrossingCharge

/-!
# Adjacent lower atoms share crossing capacity

An internal top port cannot represent a new original crossing: any crossing
on that port's maximal segment also passes through the other lower atom.
Thus at most one original crossing through the child is new, and the union
through two ov-adjacent lower atoms has at most three original edges.
This local geometric charge keeps O atoms and original edge identities;
it does not assert the outstanding global MAINUD five/one estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- After accounting for all crossings through the other atom on a
specified top-port segment, at most one crossing through this atom is new. -/
theorem p1218_lower_crossing_difference_card_le_one
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    {a b : M.Atom} (lower : b ∈ U.lower) {p : M.Port}
    (port : p ∈ M.topPortsAt b) (other : a ∈ M.segmentAtoms (M.portEdge p)) :
    (M.proposition1218UDConnectionsThrough E b \ M.proposition1218UDConnectionsThrough E a).card ≤ 1 := by
  classical
  let C := M.proposition1218UDConnectionsThrough E b \ M.proposition1218UDConnectionsThrough E a
  have original (e : ↥C) : e.val ∈ E :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp e.property).1).1
  have witness (e : ↥C) : ∃ q ∈ M.topPortsAt b,
      M.SameMaximalOvSegment e.val (M.portEdge q) :=
    p1218_topPort_of_lower_mem_udConnection_segment path noReverse
      (connections e.val (original e)) lower
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp e.property).1).2
  have different (e : ↥C) : Classical.choose (witness e) ≠ p := by
    intro equal
    have same := (Classical.choose_spec (witness e)).2
    rw [equal] at same
    have atOther : a ∈ M.segmentAtoms e.val := by
      rw [M.segmentAtoms_congr same]
      exact other
    exact (Finset.mem_sdiff.mp e.property).2 (Finset.mem_filter.mpr ⟨original e, atOther⟩)
  let f (e : ↥C) : ↥((M.topPortsAt b).erase p) :=
    ⟨Classical.choose (witness e), Finset.mem_erase.mpr
      ⟨different e, (Classical.choose_spec (witness e)).1⟩⟩
  have injective : Function.Injective f := by
    intro e g equal
    have ports : (f e).val = (f g).val := congrArg Subtype.val equal
    have first : M.SameMaximalOvSegment e.val (M.portEdge (f e).val) :=
      (Classical.choose_spec (witness e)).2
    have last : M.SameMaximalOvSegment g.val (M.portEdge (f g).val) :=
      (Classical.choose_spec (witness g)).2
    rw [ports] at first
    exact Subtype.ext (p1218_udConnection_eq_of_sameMaximalOvSegment path noReverse
      (connections e.val (original e)) (connections g.val (original g))
      (first.trans (M.sameMaximalOvSegment_symm last)))
  have bound : C.card ≤ ((M.topPortsAt b).erase p).card := Finset.card_le_card_of_injective injective
  simpa only [Finset.card_erase_of_mem port, M.card_topPortsAt top b] using bound

/-- Two actual ov-adjacent lower atoms together meet at most three
original UD connections, rather than the separate two-plus-two bound. -/
theorem p1218_lower_adjacent_crossing_union_card_le_three
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    {S : Finset M.Atom} {a b : M.Atom} (aLower : a ∈ U.lower) (bLower : b ∈ U.lower)
    (adjacent : M.proposition1218OvAdjacentIn S a b) :
    (M.proposition1218UDConnectionsThrough E a ∪ M.proposition1218UDConnectionsThrough E b).card ≤ 3 := by
  classical
  have oriented {x y : M.Atom} (xLower : x ∈ U.lower) (yLower : y ∈ U.lower)
      (parent : M.OvParentIn S x y) :
      (M.proposition1218UDConnectionsThrough E x ∪ M.proposition1218UDConnectionsThrough E y).card ≤ 3 := by
    obtain ⟨p, owner, side, _intact, _distinct, sees⟩ := parent
    obtain ⟨q, qOwner, qSide, _same, back⟩ := M.exists_top_port_of_seesAtom_bottom side sees
    have atParent : x ∈ M.segmentAtoms (M.portEdge q) := by
      rw [← owner]
      exact M.mem_segmentAtoms_of_seesAtom back
    have difference := p1218_lower_crossing_difference_card_le_one path top noReverse
      connections yLower ((M.mem_topPortsAt y q).mpr ⟨qOwner, qSide⟩) atParent
    have first := p1218_lower_udConnectionsThrough_card_le_two path top noReverse connections xLower
    have cover : M.proposition1218UDConnectionsThrough E x ∪ M.proposition1218UDConnectionsThrough E y =
        M.proposition1218UDConnectionsThrough E x ∪
          (M.proposition1218UDConnectionsThrough E y \ M.proposition1218UDConnectionsThrough E x) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [cover]
    exact (Finset.card_union_le _ _).trans (by omega)
  rcases adjacent with forward | backward
  · exact oriented aLower bLower forward
  · rw [Finset.union_comm]
    exact oriented bLower aLower backward

end Boltzmann.Molecule.RawIncidence
