module

public import Boltzmann.Molecule.Definition317RelativeLineSegment
public import Boltzmann.Molecule.SubmoleculeTraversalTransport
public import Boltzmann.Molecule.LineTraversalEndFibers
public import Boltzmann.Molecule.LineTraversalAtomOrder

/-!
# Exact relative transport of occupied original line segments

The derived original retained segment maps to an actual candidate traversal
with the same ordered retained edge/atom lists. Its mapped edges exhaust the
FULL candidate line owned by the retained original port. No target incident
edge is omitted and no empty edge is added to that occupied line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem edge_has_port_on_occupied_line
    {raw : RawIncidence} (path : raw.LinePathWellFormed)
    (port : raw.Port) (edge : raw.Edge)
    (owner : raw.lineOfEdge edge = raw.lineOfEdge (raw.portEdge port)) :
    ∃ other : raw.Port, raw.portEdge other = edge := by
  let line := raw.lineOfEdge (raw.portEdge port)
  have atomOn : raw.portAtom port ∈ raw.atomsOnLine line :=
    (raw.mem_atomsOnLine _ _).mpr ⟨port, rfl, rfl⟩
  have bottomNonempty : raw.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    rw [raw.atomsOnLine_eq_empty_of_bottom_emptyEnd path line empty] at atomOn
    exact Finset.notMem_empty _ atomOn
  obtain ⟨_, _, walk, _, _, exhaustive⟩ := path.exists_traversal_of_bottom_not_emptyEnd line bottomNonempty
  have member : edge ∈ walk.edges := by
    rw [← List.mem_toFinset, exhaustive, raw.mem_edgesOfLine]
    exact owner
  obtain ⟨_, _, other, _, otherEdge⟩ := walk.exists_atom_port_of_mem_edges member
  exact ⟨other, otherEdge⟩

private theorem full_edges_boundary_readback
    {raw : RawIncidence} (path : raw.LinePathWellFormed)
    {incoming top : raw.Edge} {start : raw.Atom}
    (walk : raw.LineTraversal incoming start top) (line : raw.Line)
    (exhaustive : walk.edges.toFinset = raw.edgesOfLine line) :
    incoming = (path.lineEnds.bottomEndOf line).1 ∧
      top = (path.lineEnds.topEndOf line).1 := by
  have bottomMember : (path.lineEnds.bottomEndOf line).1 ∈ walk.edges := by
    rw [← List.mem_toFinset, exhaustive, raw.mem_edgesOfLine]
    exact path.lineEnds.lineOfEdge_bottomEndOf line
  have topMember : (path.lineEnds.topEndOf line).1 ∈ walk.edges := by
    rw [← List.mem_toFinset, exhaustive, raw.mem_edgesOfLine]
    exact path.lineEnds.lineOfEdge_topEndOf line
  have bottomEnd := (path.lineEnds.bottomEndOf line).2
  have topEnd := (path.lineEnds.topEndOf line).2
  have bottomNotBond : raw.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .bond := by
    intro bond
    have member := ((raw.isBottomEnd_iff _).mp bottomEnd).1
    simp [bond] at member
  have topNotBond : raw.edgeForm (path.lineEnds.topEndOf line).1 ≠ .bond := by
    intro bond
    have member := ((raw.isTopEnd_iff _).mp topEnd).1
    simp [bond] at member
  constructor
  · rcases walk.eq_incoming_or_eq_top_or_bond_of_mem_edges bottomMember with equal | equal | bond
    · exact equal.symm
    · have incident : raw.EdgeAtAtomOnSide walk.lastAtom .top (path.lineEnds.bottomEndOf line).1 :=
        (congrArg (fun edge : raw.Edge => raw.EdgeAtAtomOnSide walk.lastAtom .top edge) equal).mpr
          walk.edgeAtAtomOnSide_top_lastAtom
      have notEmpty : raw.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
        intro empty
        exact path.not_edgeAtAtomOnSide_of_emptyEnd empty _ _ incident
      obtain ⟨port, _, side, edge⟩ := (raw.edgeAtAtomOnSide_iff _ _ _).mp incident
      have opposite : raw.IsTopEnd (path.lineEnds.bottomEndOf line).1 :=
        (raw.isTopEnd_iff _).mpr ⟨((raw.isBottomEnd_iff _).mp bottomEnd).1,
          Or.inr ⟨port, (raw.mem_portsOfEdge _ _).mpr edge, side⟩⟩
      exact False.elim (raw.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
        path.nonemptyEndArity notEmpty ⟨bottomEnd, opposite⟩)
    · exact False.elim (bottomNotBond bond)
  · rcases walk.eq_incoming_or_eq_top_or_bond_of_mem_edges topMember with equal | equal | bond
    · have incident := walk.edgeAtAtomOnSide_incoming
      rw [← equal] at incident
      have notEmpty : raw.edgeForm (path.lineEnds.topEndOf line).1 ≠ .emptyEnd := by
        intro empty
        exact path.not_edgeAtAtomOnSide_of_emptyEnd empty _ _ incident
      obtain ⟨port, _, side, edge⟩ := (raw.edgeAtAtomOnSide_iff _ _ _).mp incident
      have opposite : raw.IsBottomEnd (path.lineEnds.topEndOf line).1 :=
        (raw.isBottomEnd_iff _).mpr ⟨((raw.isTopEnd_iff _).mp topEnd).1,
          Or.inr ⟨port, (raw.mem_portsOfEdge _ _).mpr edge, side⟩⟩
      exact False.elim (raw.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
        path.nonemptyEndArity notEmpty ⟨opposite, topEnd⟩)
    · exact equal.symm
    · exact False.elim (topNotBond bond)

/-- The exact original retained segment on any occupied line maps to a
FULL actual candidate line traversal, with the literal ordered edge/atom
lists and nodup preserved. Original atom and edge exhaustion are included,
so the maps cannot discard a cut boundary or create an extra fragment. -/
theorem exists_mapped_full_line_segment
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (retainedPort : RetainedSubmoleculePort ambient completed) :
    let line := ambient.incidence.lineOfEdge (ambient.incidence.portEdge retainedPort.1)
    let targetLine := candidate.data.incidence.lineOfEdge
      (relative.submoleculeRealization.edgeEquiv retainedPort.edge).1
    ∃ (lower upper : ambient.incidence.Edge) (start : ambient.incidence.Atom)
        (segment : ambient.incidence.LineTraversal lower start upper)
        (atomMap : ambient.incidence.Atom → candidate.data.incidence.Atom)
        (edgeMap : ambient.incidence.Edge → candidate.data.incidence.Edge)
        (mapped : candidate.data.incidence.LineTraversal (edgeMap lower) (atomMap start) (edgeMap upper)),
      segment.atoms.toFinset = completed ∩ ambient.incidence.atomsOnLine line ∧
      segment.edges.toFinset = (ambient.incidence.edgesOfLine line).filter
        (EdgeMeetsAtomSubmolecule ambient completed) ∧
      (∀ (atom : ambient.incidence.Atom) (member : atom ∈ completed),
        atomMap atom = relative.submoleculeRealization.atomEquiv ⟨atom, member⟩) ∧
      (∀ (edge : ambient.incidence.Edge) (meets : EdgeMeetsAtomSubmolecule ambient completed edge),
        edgeMap edge = (relative.submoleculeRealization.edgeEquiv ⟨edge, meets⟩).1) ∧
      mapped.atoms = segment.atoms.map atomMap ∧ mapped.edges = segment.edges.map edgeMap ∧
      mapped.edges.toFinset = candidate.data.incidence.edgesOfLine targetLine ∧
      segment.edges.Nodup ∧ segment.atoms.Nodup ∧ mapped.edges.Nodup ∧ mapped.atoms.Nodup ∧
      edgeMap lower = (relative.submoleculeRealization.targetWellFormed.linePathWellFormed.lineEnds.bottomEndOf targetLine).1 ∧
      edgeMap upper = (relative.submoleculeRealization.targetWellFormed.linePathWellFormed.lineEnds.topEndOf targetLine).1 := by
  let realization := relative.submoleculeRealization
  let line := ambient.incidence.lineOfEdge (ambient.incidence.portEdge retainedPort.1)
  let targetLine := candidate.data.incidence.lineOfEdge (realization.edgeEquiv retainedPort.edge).1
  obtain ⟨lower, upper, start, segment, sourceAtoms, sourceEdges, edgesNodup, atomsNodup, _, _⟩ :=
    relative.exists_original_retained_line_segment retainedPort
  have allRetained : ∀ atom ∈ segment.atoms, atom ∈ completed := by
    intro atom member
    have finiteMember := List.mem_toFinset.mpr member
    rw [sourceAtoms] at finiteMember
    exact (Finset.mem_inter.mp finiteMember).1
  obtain ⟨atomMap, edgeMap, atomRead, edgeRead, mapped, mappedEdges, mappedAtoms, mappedEdgesNodup, mappedAtomsNodup⟩ :=
    realization.exists_mapped_traversal segment allRetained
  have targetPortOwner : candidate.data.incidence.lineOfEdge
      (candidate.data.incidence.portEdge (realization.portEquiv retainedPort)) = targetLine := by
    rw [realization.portEdge_map]
  have targetEdges : mapped.edges.toFinset = candidate.data.incidence.edgesOfLine targetLine := by
    ext targetEdge
    rw [List.mem_toFinset, mappedEdges, List.mem_map, candidate.data.incidence.mem_edgesOfLine]
    constructor
    · rintro ⟨edge, member, equal⟩
      have sourceMember := List.mem_toFinset.mpr member
      rw [sourceEdges, Finset.mem_filter, ambient.incidence.mem_edgesOfLine] at sourceMember
      have mappedOwner := (relative.mapped_line_eq_iff ⟨edge, sourceMember.2⟩ retainedPort.edge).mpr sourceMember.1
      rw [← equal, edgeRead edge sourceMember.2]
      exact mappedOwner
    · intro owner
      have incident : ∃ port : candidate.data.incidence.Port,
          candidate.data.incidence.portEdge port = targetEdge :=
        edge_has_port_on_occupied_line realization.targetWellFormed.linePathWellFormed
          (realization.portEquiv retainedPort) targetEdge (owner.trans targetPortOwner.symm)
      let source := realization.edgeEquiv.symm ⟨targetEdge, incident⟩
      have edgeEqual : (realization.edgeEquiv source).1 = targetEdge :=
        congrArg Subtype.val (realization.edgeEquiv.apply_symm_apply ⟨targetEdge, incident⟩)
      have sourceOwner : ambient.incidence.lineOfEdge source.1 = line := by
        apply (relative.mapped_line_eq_iff source retainedPort.edge).mp
        exact (congrArg candidate.data.incidence.lineOfEdge edgeEqual).trans owner
      have sourceMember : source.1 ∈ segment.edges := by
        rw [← List.mem_toFinset, sourceEdges, Finset.mem_filter, ambient.incidence.mem_edgesOfLine]
        exact ⟨sourceOwner, source.2⟩
      exact ⟨source.1, sourceMember, (edgeRead source.1 source.2).trans edgeEqual⟩
  have boundaries := full_edges_boundary_readback realization.targetWellFormed.linePathWellFormed
    mapped targetLine targetEdges
  exact ⟨lower, upper, start, segment, atomMap, edgeMap, mapped, sourceAtoms, sourceEdges,
    atomRead, edgeRead, mappedAtoms, mappedEdges, targetEdges, edgesNodup, atomsNodup,
    mappedEdgesNodup edgesNodup, mappedAtomsNodup atomsNodup, boundaries⟩

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
