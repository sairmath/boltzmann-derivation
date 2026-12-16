module

public import Boltzmann.Molecule.Submolecule

/-!
# Exact atom, port and incident-edge carriers of a further cut

A target atom selection is pulled back through the ACTUAL atom equivalence
of an existing induced submolecule. Restricting that realization then gives
exact equivalences of the cut atoms, all ports based there and all edges
meeting them. No line, link, layer or phase alignment is postulated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AtomSubmoleculeRealization
open Classical
noncomputable section

variable {ambient target : MoleculeData} {completed : AtomSubmolecule ambient}
variable (realization : AtomSubmoleculeRealization ambient target completed)

/-- Literal original identities of the chosen target atoms. -/
def cutAtoms (selected : AtomSubmolecule target) : AtomSubmolecule ambient :=
  selected.image (fun atom => (realization.atomEquiv.symm atom).1)

/-- Every pulled-back cut atom was retained by the original realization. -/
theorem cutAtoms_subset (selected : AtomSubmolecule target) :
    realization.cutAtoms selected ⊆ completed := by
  intro atom member
  obtain ⟨other, _, rfl⟩ := Finset.mem_image.mp member
  exact (realization.atomEquiv.symm other).2

/-- Cut membership is read through the given atom map, without renaming
the original atom carrier or assuming an equality of selected sets. -/
theorem mem_cutAtoms_iff (selected : AtomSubmolecule target)
    (atom : RetainedSubmoleculeAtom ambient completed) :
    atom.1 ∈ realization.cutAtoms selected ↔ realization.atomEquiv atom ∈ selected := by
  constructor
  · intro member
    obtain ⟨other, chosen, equal⟩ := Finset.mem_image.mp member
    have same : realization.atomEquiv.symm other = atom := Subtype.ext equal
    simpa only [← same, Equiv.apply_symm_apply] using chosen
  · intro member
    exact Finset.mem_image.mpr ⟨realization.atomEquiv atom, member,
      congrArg Subtype.val (realization.atomEquiv.symm_apply_apply atom)⟩

/-- Exact further-cut atom equivalence, using the original atom map. -/
def cutAtomEquiv (selected : AtomSubmolecule target) :
    RetainedSubmoleculeAtom ambient (realization.cutAtoms selected) ≃
      RetainedSubmoleculeAtom target selected where
  toFun atom := ⟨realization.atomEquiv ⟨atom.1, realization.cutAtoms_subset selected atom.2⟩,
    (realization.mem_cutAtoms_iff selected _).mp atom.2⟩
  invFun atom := ⟨(realization.atomEquiv.symm atom.1).1,
    (realization.mem_cutAtoms_iff selected _).mpr (by simpa only [Equiv.apply_symm_apply] using atom.2)⟩
  left_inv atom := by
    apply Subtype.ext
    exact congrArg (fun a : RetainedSubmoleculeAtom ambient completed => a.1)
      (realization.atomEquiv.symm_apply_apply ⟨atom.1, realization.cutAtoms_subset selected atom.2⟩)
  right_inv atom := by
    apply Subtype.ext
    exact realization.atomEquiv.apply_symm_apply _

private theorem cut_port_member (selected : AtomSubmolecule target)
    (port : RetainedSubmoleculePort ambient completed) :
    ambient.incidence.portAtom port.1 ∈ realization.cutAtoms selected ↔
      target.incidence.portAtom (realization.portEquiv port) ∈ selected := by
  rw [realization.portAtom_map]
  exact realization.mem_cutAtoms_iff selected port.atom

/-- ALL original ports based at cut atoms correspond to ALL target cut
ports, retaining actual multiplicity and the given original port map. -/
def cutPortEquiv (selected : AtomSubmolecule target) :
    RetainedSubmoleculePort ambient (realization.cutAtoms selected) ≃
      RetainedSubmoleculePort target selected where
  toFun port := ⟨realization.portEquiv ⟨port.1, realization.cutAtoms_subset selected port.2⟩,
    (realization.cut_port_member selected _).mp port.2⟩
  invFun port := ⟨(realization.portEquiv.symm port.1).1,
    (realization.cut_port_member selected _).mpr (by simpa only [Equiv.apply_symm_apply] using port.2)⟩
  left_inv port := by
    apply Subtype.ext
    exact congrArg (fun p : RetainedSubmoleculePort ambient completed => p.1)
      (realization.portEquiv.symm_apply_apply ⟨port.1, realization.cutAtoms_subset selected port.2⟩)
  right_inv port := by
    apply Subtype.ext
    exact realization.portEquiv.apply_symm_apply _

private theorem cut_edge_member (selected : AtomSubmolecule target)
    (edge : RetainedSubmoleculeEdge ambient completed) :
    EdgeMeetsAtomSubmolecule ambient (realization.cutAtoms selected) edge.1 ↔
      EdgeMeetsAtomSubmolecule target selected (realization.edgeEquiv edge).1 := by
  constructor
  · rintro ⟨port, atEdge, chosen⟩
    let retained : RetainedSubmoleculePort ambient completed :=
      ⟨port, realization.cutAtoms_subset selected chosen⟩
    have same : retained.edge = edge := Subtype.ext atEdge
    refine ⟨realization.portEquiv retained, ?_, (realization.cut_port_member selected retained).mp chosen⟩
    exact (realization.portEdge_map retained).trans (congrArg (fun e => (realization.edgeEquiv e).1) same)
  · rintro ⟨port, atEdge, chosen⟩
    let original := realization.portEquiv.symm port
    have same : original.edge = edge := by
      apply realization.edgeEquiv.injective
      apply Subtype.ext
      exact (realization.portEdge_map original).symm.trans
        ((congrArg target.incidence.portEdge (realization.portEquiv.apply_symm_apply port)).trans atEdge)
    refine ⟨original.1, congrArg Subtype.val same, ?_⟩
    apply (realization.cut_port_member selected original).mpr
    simpa only [original, Equiv.apply_symm_apply] using chosen

private def cutEdgeLift (selected : AtomSubmolecule target)
    (edge : RetainedSubmoleculeEdge ambient (realization.cutAtoms selected)) :
    RetainedSubmoleculeEdge ambient completed :=
  ⟨edge.1, by
    obtain ⟨port, atEdge, chosen⟩ := edge.2
    exact ⟨port, atEdge, realization.cutAtoms_subset selected chosen⟩⟩

/-- Exact cut incident-edge equivalence. Both boundary edges survive;
empty edges are outside both carriers, exactly as in the original relation. -/
def cutEdgeEquiv (selected : AtomSubmolecule target) :
    RetainedSubmoleculeEdge ambient (realization.cutAtoms selected) ≃
      RetainedSubmoleculeEdge target selected where
  toFun edge := ⟨(realization.edgeEquiv (realization.cutEdgeLift selected edge)).1,
    (realization.cut_edge_member selected _).mp edge.2⟩
  invFun edge :=
    let incident : AtomIncidentTargetEdge target := ⟨edge.1, by
      obtain ⟨port, atEdge, _⟩ := edge.2
      exact ⟨port, atEdge⟩⟩
    ⟨(realization.edgeEquiv.symm incident).1,
      (realization.cut_edge_member selected _).mpr (by simpa only [Equiv.apply_symm_apply] using edge.2)⟩
  left_inv edge := by
    apply Subtype.ext
    exact congrArg (fun e : RetainedSubmoleculeEdge ambient completed => e.1)
      (realization.edgeEquiv.symm_apply_apply (realization.cutEdgeLift selected edge))
  right_inv edge := by
    apply Subtype.ext
    let incident : AtomIncidentTargetEdge target := ⟨edge.1, by
      obtain ⟨port, atEdge, _⟩ := edge.2
      exact ⟨port, atEdge⟩⟩
    exact congrArg (fun e : AtomIncidentTargetEdge target => e.1)
      (realization.edgeEquiv.apply_symm_apply incident)

/-- Actual kind, port incidence and side readers all commute through the
constructed cut equivalences. No further incidence certificate is assumed. -/
theorem cut_incidence_readers (selected : AtomSubmolecule target) :
    (∀ atom, target.incidence.atomKind (realization.cutAtomEquiv selected atom).1 =
      ambient.incidence.atomKind atom.1) ∧
    (∀ port, (realization.cutPortEquiv selected port).atom =
      realization.cutAtomEquiv selected port.atom) ∧
    (∀ port, (realization.cutPortEquiv selected port).edge =
      realization.cutEdgeEquiv selected port.edge) ∧
    (∀ port, target.incidence.portSide (realization.cutPortEquiv selected port).1 =
      ambient.incidence.portSide port.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro atom
    exact realization.atomKind_map _
  · intro port
    apply Subtype.ext
    exact realization.portAtom_map _
  · intro port
    apply Subtype.ext
    exact realization.portEdge_map _
  · intro port
    exact realization.portSide_map _

end
end Boltzmann.Molecule.AtomSubmoleculeRealization
