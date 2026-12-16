module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixSourceTraversal
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixTraversalTransport
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixLineCarriers

/-!
# Complete literal particle-line fibers in the actual prefix traversal

The proved source prefix is mapped into the fixed raw incidence. Its
actual port coverage proves exact target edge exhaustion, and its atom
filter proves exact retained atom exhaustion. Decoding a synthetic vacant
edge on this line contradicts the actual retained-atom witness. No target
coverage, target path or boundary-end certificate is supplied as input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}
  {labels : NormalizedLineLabeling data.incidence}
  {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}

/-- Every particle with a retained atom has a genuine named target walk
exhausting exactly its complete edge fiber and all its retained atoms.
The two lists are duplicate-free; boundary end facts are derived later. -/
theorem exists_traversal_covering_fibers
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (line : data.incidence.Line)
    (intersects : ∃ atom ∈ completed, data.incidence.AtomOnLine atom line) :
    ∃ (lower upper : (incidence data completed).Edge) (start : (incidence data completed).Atom)
        (target : (incidence data completed).LineTraversal lower start upper),
      target.edges.Nodup ∧ target.atoms.Nodup ∧
      target.edges.toFinset = (incidence data completed).edgesOfLine line ∧
      (∀ atom : RetainedSubmoleculeAtom data completed,
        atomNaming data completed atom ∈ target.atoms ↔ data.incidence.AtomOnLine atom.1 line) := by
  obtain ⟨upper, start, walk, edgeNodup, atomNodup, _topOwner, atomFiber, edgeFiber⟩ :=
    exists_sourceTraversal parsed hpath line intersects
  have atomsInside : ∀ atom ∈ walk.atoms, atom ∈ completed :=
    fun atom member => ((atomFiber atom).mp member).1
  have edgesMeet := traversal_edges_meet_of_atoms walk atomsInside
  let atomFallback : RetainedSubmoleculeAtom data completed :=
    ⟨start, atomsInside start walk.current_mem_atoms⟩
  let edgeFallback : RetainedSubmoleculeEdge data completed :=
    ⟨(hpath.lineEnds.bottomEndOf line).1, edgesMeet _ walk.incoming_mem_edges⟩
  obtain ⟨target, targetEdges, targetAtoms, targetEdgeNodup, targetAtomNodup⟩ :=
    exists_mappedTraversal hpath.bondOrientation atomFallback edgeFallback walk atomsInside
      edgeNodup atomNodup
  refine ⟨_, _, _, target, targetEdgeNodup, targetAtomNodup, ?_, ?_⟩
  · ext namedEdge
    rw [List.mem_toFinset, (incidence data completed).mem_edgesOfLine line namedEdge]
    constructor
    · intro member
      rw [targetEdges] at member
      obtain ⟨edge, edgeMem, namedEq⟩ := List.mem_map.mp member
      have edgeData := (edgeFiber edge).mp edgeMem
      have naming := edgeNamingExtension_of_meets edgeFallback edge edgeData.2
      exact (congrArg (incidence data completed).lineOfEdge (namedEq.symm.trans naming)).trans
        ((lineOfEdge_retained ⟨edge, edgeData.2⟩).trans edgeData.1)
    · intro namedOwner
      obtain ⟨raw, namedEq⟩ := (edgeNaming data completed).surjective namedEdge
      have owner := (congrArg (incidence data completed).lineOfEdge namedEq).trans namedOwner
      cases raw with
      | inl retained =>
          have originalOwner := (lineOfEdge_retained retained).symm.trans owner
          have edgeMem := (edgeFiber retained.1).mpr ⟨originalOwner, retained.2⟩
          rw [targetEdges]
          exact List.mem_map.mpr ⟨retained.1, edgeMem,
            (edgeNamingExtension_of_meets edgeFallback retained.1 retained.2).trans namedEq⟩
      | inr vacant =>
          have originalOwner := (lineOfEdge_vacant vacant).symm.trans owner
          obtain ⟨atom, inside, onLine⟩ := intersects
          exact False.elim (vacant.2 atom (originalOwner.symm ▸ onLine) inside)
  · intro atom
    rw [targetAtoms]
    constructor
    · intro member
      obtain ⟨sourceAtom, sourceMem, namedEq⟩ := List.mem_map.mp member
      have sourceData := (atomFiber sourceAtom).mp sourceMem
      rw [atomNamingExtension_of_mem atomFallback sourceAtom sourceData.1] at namedEq
      have same : sourceAtom = atom.1 :=
        congrArg Subtype.val ((atomNaming data completed).injective namedEq)
      exact same ▸ sourceData.2
    · intro onLine
      exact List.mem_map.mpr ⟨atom.1, (atomFiber atom.1).mpr ⟨atom.2, onLine⟩,
        atomNamingExtension_of_mem atomFallback atom.1 atom.2⟩

end Boltzmann.Molecule.AlexanderPrescribedPrefix
