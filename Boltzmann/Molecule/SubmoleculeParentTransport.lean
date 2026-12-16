module

public import Boltzmann.Molecule.Submolecule

/-!
# Original parent bonds survive a genuine induced realization

When both original endpoint atoms are retained, the actual oriented bond
is internal and its mapped ports give the same parent relation in the
target. No descendant closure of the selected set is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AtomSubmoleculeRealization
open Classical
noncomputable section

/-- An original parent bond between two retained atoms is an internal
bond of the true induced realization, with its original orientation. -/
theorem parent_map
    {ambient target : MoleculeData} {completed : AtomSubmolecule ambient}
    (realization : AtomSubmoleculeRealization ambient target completed)
    (parent child : RetainedSubmoleculeAtom ambient completed)
    (related : ambient.incidence.Parent parent.1 child.1) :
    target.incidence.Parent (realization.atomEquiv parent) (realization.atomEquiv child) := by
  obtain ⟨edge, via⟩ := related
  obtain ⟨bottom, top, bottomAtom, bottomSide, bottomEdge, topAtom, topSide, topEdge⟩ :=
    ambient.incidence.exists_ports_of_parentVia via
  let retainedBottom : RetainedSubmoleculePort ambient completed := ⟨bottom, bottomAtom ▸ parent.2⟩
  let retainedTop : RetainedSubmoleculePort ambient completed := ⟨top, topAtom ▸ child.2⟩
  let retainedEdge : RetainedSubmoleculeEdge ambient completed :=
    ⟨edge, ⟨bottom, bottomEdge, retainedBottom.2⟩⟩
  have internal : BondInternalToAtomSubmolecule ambient completed edge := by
    refine ⟨via.1, ?_⟩
    intro port member
    have portEdge : ambient.incidence.portEdge port = edge :=
      (ambient.incidence.mem_portsOfEdge edge port).mp member
    cases side : ambient.incidence.portSide port with
    | bottom =>
      have unique := Finset.card_eq_one_iff_existsUnique.mp
        (realization.ambientWellFormed.bondOrientation.bottomPort_card edge via.1)
      have equal : port = bottom := unique.unique
        ((ambient.incidence.mem_portsOfEdgeOnSide edge .bottom port).mpr ⟨portEdge, side⟩)
        ((ambient.incidence.mem_portsOfEdgeOnSide edge .bottom bottom).mpr ⟨bottomEdge, bottomSide⟩)
      simpa only [equal, bottomAtom] using parent.2
    | top =>
      have unique := Finset.card_eq_one_iff_existsUnique.mp
        (realization.ambientWellFormed.bondOrientation.topPort_card edge via.1)
      have equal : port = top := unique.unique
        ((ambient.incidence.mem_portsOfEdgeOnSide edge .top port).mpr ⟨portEdge, side⟩)
        ((ambient.incidence.mem_portsOfEdgeOnSide edge .top top).mpr ⟨topEdge, topSide⟩)
      simpa only [equal, topAtom] using child.2
  have bottomRetainedEdge : retainedBottom.edge = retainedEdge := Subtype.ext bottomEdge
  have topRetainedEdge : retainedTop.edge = retainedEdge := Subtype.ext topEdge
  have bottomRetainedAtom : retainedBottom.atom = parent := Subtype.ext bottomAtom
  have topRetainedAtom : retainedTop.atom = child := Subtype.ext topAtom
  refine ⟨(realization.edgeEquiv retainedEdge).1,
    realization.internalBond_targetForm retainedEdge internal, ?_, ?_⟩
  · apply (target.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    refine ⟨realization.portEquiv retainedBottom, ?_, ?_, ?_⟩
    · exact (realization.portAtom_map retainedBottom).trans (congrArg realization.atomEquiv bottomRetainedAtom)
    · exact (realization.portSide_map retainedBottom).trans bottomSide
    · rw [realization.portEdge_map, bottomRetainedEdge]
  · apply (target.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    refine ⟨realization.portEquiv retainedTop, ?_, ?_, ?_⟩
    · exact (realization.portAtom_map retainedTop).trans (congrArg realization.atomEquiv topRetainedAtom)
    · exact (realization.portSide_map retainedTop).trans topSide
    · rw [realization.portEdge_map, topRetainedEdge]

end
end Boltzmann.Molecule.AtomSubmoleculeRealization
