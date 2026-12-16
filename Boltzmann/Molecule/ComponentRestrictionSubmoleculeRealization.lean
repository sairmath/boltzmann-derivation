module

public import Boltzmann.Molecule.ComponentRestrictionWellFormed
public import Boltzmann.Molecule.Submolecule

/-!
# A complete component restriction realizes its actual selected atom set

Convert the existing complete-component realization to the original
induced atom-submolecule relation. Its atom-incidence core uses exactly all
selected atoms, all their original ports and all edges meeting those atoms.
An original retained bond has all its ports in the same selected complete
component, so no crossing bond is introduced. Existing end forms persist.

Target empty lines and internal links stay in the actual complete-component
molecule; the atom-submolecule relation neither discards nor specifies them.
No target realization or completeness premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization
open Classical
noncomputable section

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

private def retainedComponentEdge
    (source : MoleculeData) (components : Finset source.incidence.MoleculeComponent)
    (edge : RetainedSubmoleculeEdge source (source.atomsInMoleculeComponents components)) :
    ComponentRestrictionEdge source components :=
  ⟨edge.1, by
    obtain ⟨port, atEdge, selected⟩ := edge.2
    let retained := ComponentRestrictionConstruction.portAtRetainedAtom components
      ⟨source.incidence.portAtom port, selected⟩ port rfl
    have member := retained.edge.2
    change source.incidence.portEdge port ∈ source.edgesInMoleculeComponents components at member
    exact atEdge ▸ member⟩

private def retainedComponentPortEquiv
    (source : MoleculeData) (components : Finset source.incidence.MoleculeComponent) :
    RetainedSubmoleculePort source (source.atomsInMoleculeComponents components) ≃
      ComponentRestrictionPort source components where
  toFun port := ComponentRestrictionConstruction.portAtRetainedAtom components
    ⟨source.incidence.portAtom port.1, port.2⟩ port.1 rfl
  invFun port := ⟨port.1, port.atom.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def retainedIncidentEdgeEquiv
    (restriction : ComponentRestrictionRealization source target components) :
    RetainedSubmoleculeEdge source (source.atomsInMoleculeComponents components) ≃
      AtomIncidentTargetEdge target := by
  let assign : RetainedSubmoleculeEdge source (source.atomsInMoleculeComponents components) →
      AtomIncidentTargetEdge target := fun edge =>
    ⟨restriction.edgeEquiv (retainedComponentEdge source components edge), by
      obtain ⟨port, atEdge, selected⟩ := edge.2
      let retained := ComponentRestrictionConstruction.portAtRetainedAtom components
        ⟨source.incidence.portAtom port, selected⟩ port rfl
      refine ⟨restriction.portEquiv retained, ?_⟩
      rw [restriction.portEdge_map]
      exact congrArg restriction.edgeEquiv (Subtype.ext atEdge)⟩
  apply Equiv.ofBijective assign
  constructor
  · intro first second equal
    exact Subtype.ext (congrArg (fun edge : ComponentRestrictionEdge source components => edge.1)
      (restriction.edgeEquiv.injective (congrArg Subtype.val equal)))
  · rintro ⟨edge, port, atEdge⟩
    let original := restriction.portEquiv.symm port
    let retained : RetainedSubmoleculeEdge source (source.atomsInMoleculeComponents components) :=
      ⟨source.incidence.portEdge original.1, ⟨original.1, rfl, original.atom.2⟩⟩
    refine ⟨retained, Subtype.ext ?_⟩
    have read := restriction.portEdge_map original
    rw [Equiv.apply_symm_apply, atEdge] at read
    exact read.symm

/-- The same actual complete-component target realizes exactly its
original selected atom subset, with all original incidence maps and end
statuses. No canonical renaming or target geometry is reconstructed. -/
def toAtomSubmoleculeRealization
    (restriction : ComponentRestrictionRealization source target components) :
    AtomSubmoleculeRealization source target (source.atomsInMoleculeComponents components) where
  ambientWellFormed := restriction.sourceWellFormed
  targetWellFormed := restriction.targetWellFormed
  atomEquiv := restriction.atomEquiv
  edgeEquiv := retainedIncidentEdgeEquiv restriction
  portEquiv := (retainedComponentPortEquiv source components).trans restriction.portEquiv
  lineSource line := (restriction.lineEquiv.symm line.1).1
  atomKind_map := restriction.atomKind_map
  edgeForm_map edge := by
    change AtomSubmoleculeInducedEdgeForm source (source.atomsInMoleculeComponents components)
      edge.1 (target.incidence.edgeForm
        (restriction.edgeEquiv (retainedComponentEdge source components edge)))
    rw [restriction.edgeForm_map]
    by_cases bond : source.incidence.edgeForm edge.1 = .bond
    · rw [show source.incidence.edgeForm
        (retainedComponentEdge source components edge).1 = .bond from bond]
      apply AtomSubmoleculeInducedEdgeForm.internalBond
      refine ⟨bond, ?_⟩
      intro port onEdge
      have atEdge := (source.incidence.mem_portsOfEdge edge.1 port).mp onEdge
      let retained : ComponentRestrictionPort source components := ⟨port, by
        apply (source.mem_portsInMoleculeComponents_iff components port).mpr
        change source.EdgeInMoleculeComponents components (source.incidence.portEdge port)
        rw [atEdge]
        exact (source.mem_edgesInMoleculeComponents_iff components edge.1).mp
          (retainedComponentEdge source components edge).2⟩
      exact retained.atom.2
    · exact AtomSubmoleculeInducedEdgeForm.inheritedEnd bond edge.2
  portEdge_map port := by
    exact restriction.portEdge_map ((retainedComponentPortEquiv source components) port)
  portAtom_map port := by
    exact restriction.portAtom_map ((retainedComponentPortEquiv source components) port)
  portSide_map port :=
    restriction.portSide_map ((retainedComponentPortEquiv source components) port)
  lineOfEdge_map edge := by
    change (restriction.lineEquiv.symm
      (target.incidence.lineOfEdge (restriction.edgeEquiv
        (retainedComponentEdge source components edge)))).1 = _
    rw [restriction.lineOfEdge_map, Equiv.symm_apply_apply]
    rfl
  serialAt_map_iff atom lower upper := restriction.serialAt_iff atom
    (retainedComponentEdge source components lower) (retainedComponentEdge source components upper)

end
end Boltzmann.Molecule.ComponentRestrictionRealization
