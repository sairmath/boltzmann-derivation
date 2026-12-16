module

public import Boltzmann.Molecule.Cutting.Prop1218MainudGoodCrossingCount

/-!
# Actual lost crossings are bounded by twice the removed lower atoms

Every original UD crossing through a lower atom uses one of that atom's
two top ports. Original crossing identities inject into those ports.
Charging a lost crossing to an actual missing lower atom therefore gives
a factor-two bound. This does not assert the factor-one charge needed by
the printed proof of Proposition 13.13.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every lower atom on an original UD crossing segment has a top port
on that same segment, by the original no-reverse orientation law. -/
theorem p1218_topPort_of_lower_mem_udConnection_segment
    (path : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e)
    {n : M.Atom} (lower : n ∈ U.lower) (onSegment : n ∈ M.segmentAtoms e) :
    ∃ p ∈ M.topPortsAt n, M.SameMaximalOvSegment e (M.portEdge p) := by
  obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms e n).mp onSegment
  cases side : M.portSide p with
  | top => exact ⟨p, (M.mem_topPortsAt n p).mpr ⟨owner, side⟩, same⟩
  | bottom =>
      have bottom : M.EdgeAtAtomOnSide n .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, owner, side, rfl⟩
      obtain ⟨a, upper, _, _, via⟩ := p1218_udConnection_parent_from_upper noReverse connection
      have different : e ≠ M.portEdge p := by
        intro equal
        have atoms := path.eq_atom_of_edgeAtAtomOnSide bottom (equal ▸ via.2.1)
        exact Finset.disjoint_left.mp U.disjoint_parts upper (atoms ▸ lower)
      rcases M.reflTransGen_oSerialNext_total path same with chain | chain
      · obtain ⟨w, top, rest⟩ := M.exists_top_edge_of_reflTransGen path chain different via.2.1
        have intact := (M.segmentIntact_congr U.state same).mp connection.1
        have aLower := p1218_lower_of_intact_oSerialChain path noReverse rest a n top bottom intact lower
        exact False.elim (Finset.disjoint_left.mp U.disjoint_parts upper aLower)
      · obtain ⟨w, top, rest⟩ := M.exists_top_edge_of_reflTransGen path chain (Ne.symm different) bottom
        obtain ⟨q, qOwner, qSide, qEdge⟩ := M.exists_port_of_edgeAtAtomOnSide top
        refine ⟨q, (M.mem_topPortsAt n q).mpr ⟨qOwner, qSide⟩, ?_⟩
        rw [qEdge]
        apply M.sameMaximalOvSegment_symm
        exact Relation.ReflTransGen.mono (fun _ _ step => Or.inl step) _ _ rest

/-- At most two distinct original UD connections pass through any one
lower atom, using its actual two top ports. -/
theorem p1218_lower_udConnectionsThrough_card_le_two
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection U e)
    {n : M.Atom} (lower : n ∈ U.lower) :
    (M.proposition1218UDConnectionsThrough E n).card ≤ 2 := by
  classical
  let C := M.proposition1218UDConnectionsThrough E n
  have witness (e : ↥C) : ∃ p ∈ M.topPortsAt n,
      M.SameMaximalOvSegment e.val (M.portEdge p) :=
    p1218_topPort_of_lower_mem_udConnection_segment path noReverse
      (connections e.val (Finset.mem_filter.mp e.property).1) lower
      (Finset.mem_filter.mp e.property).2
  let f (e : ↥C) : ↥(M.topPortsAt n) :=
    ⟨Classical.choose (witness e), (Classical.choose_spec (witness e)).1⟩
  have injective : Function.Injective f := by
    intro e g equal
    have ports : (f e).val = (f g).val := congrArg Subtype.val equal
    have first : M.SameMaximalOvSegment e.val (M.portEdge (f e).val) :=
      (Classical.choose_spec (witness e)).2
    have last : M.SameMaximalOvSegment g.val (M.portEdge (f g).val) :=
      (Classical.choose_spec (witness g)).2
    rw [ports] at first
    exact Subtype.ext (p1218_udConnection_eq_of_sameMaximalOvSegment path noReverse
      (connections e.val (Finset.mem_filter.mp e.property).1)
      (connections g.val (Finset.mem_filter.mp g.property).1)
      (first.trans (M.sameMaximalOvSegment_symm last)))
  have bound : C.card ≤ (M.topPortsAt n).card := Finset.card_le_card_of_injective injective
  simpa only [C, M.card_topPortsAt top n] using bound

/-- Lost original good crossings are charged to actual absent lower
atoms, with at most two crossings per atom. No algorithmic ordering or
assumed numerical loss bound enters this statement. -/
theorem p1218_mainud_lostLowerCrossings_card_le_twice_removed
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (S : Finset M.Atom) :
    (M.proposition1218MainudLostLowerCrossings U S).card ≤ 2 * (U.lower \ S).card := by
  classical
  let E := M.proposition1218GoodUDConnections U
  have connections (e : M.Edge) (member : e ∈ E) : M.proposition1217IsUDConnection U e :=
    (Finset.mem_filter.mp member).2.1
  have charged : M.proposition1218MainudLostLowerCrossings U S ⊆
      (U.lower \ S).biUnion (M.proposition1218UDConnectionsThrough E) := by
    intro e member
    obtain ⟨good, lost⟩ := Finset.mem_filter.mp member
    by_contra absent
    apply lost
    intro n onLower
    by_contra missing
    exact absent (Finset.mem_biUnion.mpr
      ⟨n, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp onLower).2, missing⟩,
        Finset.mem_filter.mpr ⟨good, (Finset.mem_inter.mp onLower).1⟩⟩)
  calc
    (M.proposition1218MainudLostLowerCrossings U S).card ≤
        ((U.lower \ S).biUnion (M.proposition1218UDConnectionsThrough E)).card :=
      Finset.card_le_card charged
    _ ≤ ∑ n ∈ U.lower \ S, (M.proposition1218UDConnectionsThrough E n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ U.lower \ S, 2 := Finset.sum_le_sum fun n member =>
      p1218_lower_udConnectionsThrough_card_le_two path top noReverse connections
        (Finset.mem_sdiff.mp member).1
    _ = 2 * (U.lower \ S).card := by simp [Nat.mul_comm]

end Boltzmann.Molecule.RawIncidence
