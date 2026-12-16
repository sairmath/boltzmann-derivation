module

public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Collision atoms at the outer boundaries of maximal oriented ov-segments

Paper Definition 3.1(4), printed page 26, uses maximal paths whose internal
atoms are O-atoms.  For the original nonempty, nodup, oriented edge-list
representation, any atom immediately below the first edge or immediately
above the last edge is therefore a C-atom.  The proofs derive this fact from
actual contiguous-path maximality and the certified particle-line traversal.

No boundary atom is postulated to exist: empty ends and open line ends remain
possible.  There are no time, phase, contact, or all-C assumptions.  The
existing maximal-oriented-segment equivalence supplies the maximality proof
when these results are applied to a maximal edge class.
-/

@[expose] public section

namespace Boltzmann.Molecule.RawIncidence.OvSegment

private theorem not_oSerialNext_to_firstEdge
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {segment : M.OvSegment} (hmax : segment.IsMaximal) (previous : M.Edge) :
    ¬ M.OSerialNext previous segment.firstEdge := by
  intro hprevious
  have hmem : previous ∈ segment.edges :=
    hmax.mem_of_oSerialNext_of_mem_rev hpath segment.firstEdge_mem hprevious
  have hreach : Relation.ReflTransGen M.OSerialNext segment.firstEdge previous :=
    List.IsChain.induction
      (fun edge => Relation.ReflTransGen M.OSerialNext segment.firstEdge edge)
      segment.edges segment.chain
      (fun {_ _} hnext hbefore => hbefore.tail hnext)
      (fun _ => Relation.ReflTransGen.refl) previous hmem
  exact LinePathWellFormed.oSerialNext_transGen_irrefl hpath previous
    (Relation.TransGen.head'_iff.mpr ⟨segment.firstEdge, hprevious, hreach⟩)

/-- Any actual top-side incidence at the first edge of a maximal oriented
ov-segment is a collision atom.  An O-atom there would give a serial
predecessor, contradicting maximality and the original line's acyclicity. -/
theorem IsMaximal.atomKind_eq_C_of_top_incidence_firstEdge
    {M : RawIncidence} {segment : M.OvSegment} (hmax : segment.IsMaximal)
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (hincidence : M.EdgeAtAtomOnSide atom .top segment.firstEdge) :
    M.atomKind atom = .C := by
  cases hkind : M.atomKind atom with
  | C => rfl
  | O =>
      obtain ⟨previous, hserial⟩ :=
        hpath.exists_serialAt_of_top_incidence hincidence
      exact False.elim
        (not_oSerialNext_to_firstEdge hpath hmax previous ⟨atom, hkind, hserial⟩)

/-- Any actual bottom-side incidence at the last edge of a maximal oriented
ov-segment is a collision atom.  The existing original-path no-successor
theorem rules out the O-atom case without adding any boundary hypothesis. -/
theorem IsMaximal.atomKind_eq_C_of_bottom_incidence_lastEdge
    {M : RawIncidence} {segment : M.OvSegment} (hmax : segment.IsMaximal)
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (hincidence : M.EdgeAtAtomOnSide atom .bottom segment.lastEdge) :
    M.atomKind atom = .C := by
  cases hkind : M.atomKind atom with
  | C => rfl
  | O =>
      obtain ⟨port, hportAtom, hportSide, hportEdge⟩ :=
        (M.edgeAtAtomOnSide_iff atom .bottom segment.lastEdge).mp hincidence
      obtain ⟨next, hserial⟩ := hpath.exists_serialAt_portEdge
        ((M.mem_bottomPortsAt atom port).mpr ⟨hportAtom, hportSide⟩)
      rw [hportEdge] at hserial
      exact False.elim
        (M.not_oSerialNext_lastEdge hpath hmax next ⟨atom, hkind, hserial⟩)

end Boltzmann.Molecule.RawIncidence.OvSegment
