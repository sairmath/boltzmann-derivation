module

public import Boltzmann.Molecule.Section14DescendantIncidenceCoordinates
public import Boltzmann.Molecule.Section14DescendantRootedMolecule

/-!
# Proposition 14.4: inherited top ends and the actual child root line

An original top end meeting the descendant branch remains its literal top
end. The new root decodes to the original entering bond's particle line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)

/-- Every retained original top end is an actual top end of the child. -/
theorem topEnd_map (edge : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child))
    (isTop : source.incidence.IsTopEnd edge.1) :
    (molecule source hWF child).incidence.IsTopEnd (edgeEquiv source hWF child edge) := by
  let N := (molecule source hWF child).incidence
  have originalEnd := ((source.incidence.isTopEnd_iff _).mp isTop).1
  have notBond : source.incidence.edgeForm edge.1 ≠ .bond := by
    intro bond
    rcases (source.incidence.mem_endEdges _).mp originalEnd with form | form | form <;>
      rw [bond] at form <;> cases form
  have inherited := (edgeForm source hWF child edge).unique (.inheritedEnd notBond edge.2)
  obtain ⟨port, atEdge, below⟩ := edge.2
  have member : port ∈ source.incidence.portsOfEdge edge.1 :=
    (source.incidence.mem_portsOfEdge _ _).mpr atEdge
  have notEmpty : source.incidence.edgeForm edge.1 ≠ .emptyEnd := by
    intro empty
    exact source.incidence.portEdge_ne_emptyEnd hWF.linePathWellFormed port (atEdge ▸ empty)
  have arity : (source.incidence.portsOfEdge edge.1).card = 1 := by
    rcases (source.incidence.mem_endEdges _).mp originalEnd with form | form | form
    · exact hWF.nonemptyEndsHaveOnePort _ .free form
    · exact hWF.nonemptyEndsHaveOnePort _ .fixed form
    · exact False.elim (notEmpty form)
  have side : source.incidence.portSide port = .top := by
    rcases ((source.incidence.isTopEnd_iff _).mp isTop).2 with empty | ⟨top, topMember, topSide⟩
    · exact False.elim (notEmpty empty)
    · have equal := (Finset.card_eq_one_iff_existsUnique.mp arity).unique member topMember
      exact (congrArg source.incidence.portSide equal).trans topSide
  let retainedPort : RetainedSubmoleculePort source (source.incidence.descendantsOf child) := ⟨port, below⟩
  have readers := port_readers source hWF child retainedPort
  have edgeEqual : retainedPort.edge = edge := Subtype.ext atEdge
  apply (N.isTopEnd_iff _).mpr
  refine ⟨?_, Or.inr ⟨portEquiv source hWF child retainedPort, ?_, readers.2.2.trans side⟩⟩
  · apply (N.mem_endEdges _).mpr
    rw [inherited]
    exact (source.incidence.mem_endEdges _).mp originalEnd
  · apply (N.mem_portsOfEdge _ _).mpr
    exact readers.2.1.trans (congrArg (edgeEquiv source hWF child) edgeEqual)

end
end Boltzmann.Molecule.Section14DescendantSubmolecule

namespace Boltzmann.Molecule.Section14DescendantRootedMolecule
open Section14DescendantSubmolecule

/-- The actual rerooted child's root line decodes to the original entering
bond's particle line. No root-line correspondence is assumed. -/
theorem rootLine_original (source : MoleculeData) (hWF : source.WellFormed)
    (parent child : source.incidence.Atom) (edge : source.incidence.Edge)
    (via : source.incidence.ParentVia edge parent child) :
    ((lineEquiv source hWF child).symm (rootLine source hWF parent child edge via)).1 =
      source.incidence.lineOfEdge edge := by
  simp only [rootLine, rootEdge, edge_line, Equiv.symm_apply_apply]
  rfl

end Boltzmann.Molecule.Section14DescendantRootedMolecule
