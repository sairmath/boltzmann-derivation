module

public import Boltzmann.Molecule.Section14GraftRetainedCarriers
public import Boltzmann.Molecule.Section14RootChildMolecule
public import Boltzmann.Molecule.Section14DescendantIncidenceCoordinates

/-! # Proposition 14.4: the actual recovered child and its original incidence readers -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)
  (occupied : branches slot ≠ none)

local notation "S" => Section14GraftBranch.source (branches slot)
local notation "M" => molecule branches kind
local notation "C" => branchRoot branches kind slot occupied

/-- The actual original child cut from the graft, with its original root boundary convention. -/
def recoveredChild : LabeledMolecule :=
  (member branches kind).rootChildMolecule slot (C) (childAtSlot_occupied branches kind slot occupied)

/-- The recovered child belongs to the original paper tree family. -/
theorem recoveredChild_member : Section14DescendantTree ((incidence branches kind).descendantsOf (C)).card
    (recoveredChild branches kind slot occupied) :=
  (member branches kind).rootChildMolecule_member slot (C) (childAtSlot_occupied branches kind slot occupied)

/-- The actual recovered child's atom carrier is the original source carrier. -/
def childAtomEquiv : (S).Atom ≃ (recoveredChild branches kind slot occupied).data.incidence.Atom :=
  (retainedAtomEquiv branches kind slot occupied).trans
    (Section14DescendantSubmolecule.atomEquiv (M).data (M).wellFormed (C))

/-- The actual recovered child's edge carrier is the original source carrier. -/
def childEdgeEquiv : (S).Edge ≃ (recoveredChild branches kind slot occupied).data.incidence.Edge :=
  (retainedEdgeEquiv branches kind slot occupied).trans
    (Section14DescendantSubmolecule.edgeEquiv (M).data (M).wellFormed (C))

/-- The actual recovered child's port carrier is the original source carrier. -/
def childPortEquiv : (S).Port ≃ (recoveredChild branches kind slot occupied).data.incidence.Port :=
  (retainedPortEquiv branches kind slot occupied).trans
    (Section14DescendantSubmolecule.portEquiv (M).data (M).wellFormed (C))

/-- The actual recovered child's particle carrier is the original source carrier. -/
def childLineEquiv : (S).Line ≃ (recoveredChild branches kind slot occupied).data.incidence.Line :=
  (retainedLineEquiv branches kind slot occupied).trans
    (Section14DescendantSubmolecule.lineEquiv (M).data (M).wellFormed (C))

private theorem old_atomKind (atom : (S).Atom) :
    (incidence branches kind).atomKind (oldAtom branches kind slot atom) = (S).atomKind atom := by
  obtain ⟨atom, rfl⟩ := (Section14GraftBranch.sourceAtomEquiv (branches slot)).surjective atom
  simp only [oldAtom, Equiv.symm_apply_apply]
  exact (atomKind_read branches kind (.inr ⟨slot, atom⟩)).trans
    (Section14GraftBranch.source_atomKind (branches slot) atom).symm

/-- Recovering the branch keeps every original C/O atom kind. -/
theorem child_atomKind (atom : (S).Atom) :
    (recoveredChild branches kind slot occupied).data.incidence.atomKind
      (childAtomEquiv branches kind slot occupied atom) = (S).atomKind atom :=
  (Section14DescendantSubmolecule.atomKind (M).data (M).wellFormed (C)
    (retainedAtomEquiv branches kind slot occupied atom)).trans (old_atomKind branches kind slot atom)

/-- Recovering the branch keeps every original port's atom. -/
theorem child_portAtom (port : (S).Port) :
    (recoveredChild branches kind slot occupied).data.incidence.portAtom
      (childPortEquiv branches kind slot occupied port) =
        childAtomEquiv branches kind slot occupied ((S).portAtom port) := by
  have read := (Section14DescendantSubmolecule.port_readers (M).data (M).wellFormed (C)
    (retainedPortEquiv branches kind slot occupied port)).1
  exact read.trans (congrArg (Section14DescendantSubmolecule.atomEquiv (M).data (M).wellFormed (C))
    (Subtype.ext (old_portAtom branches kind slot port)))

/-- Recovering the branch keeps every original port's edge. -/
theorem child_portEdge (port : (S).Port) :
    (recoveredChild branches kind slot occupied).data.incidence.portEdge
      (childPortEquiv branches kind slot occupied port) =
        childEdgeEquiv branches kind slot occupied ((S).portEdge port) := by
  have read := (Section14DescendantSubmolecule.port_readers (M).data (M).wellFormed (C)
    (retainedPortEquiv branches kind slot occupied port)).2.1
  exact read.trans (congrArg (Section14DescendantSubmolecule.edgeEquiv (M).data (M).wellFormed (C))
    (Subtype.ext (old_portEdge branches kind slot port)))

/-- Recovering the branch keeps every original port's side. -/
theorem child_portSide (port : (S).Port) :
    (recoveredChild branches kind slot occupied).data.incidence.portSide
      (childPortEquiv branches kind slot occupied port) = (S).portSide port :=
  (Section14DescendantSubmolecule.port_readers (M).data (M).wellFormed (C)
    (retainedPortEquiv branches kind slot occupied port)).2.2.trans (old_portSide branches kind slot port)

/-- Recovering the branch keeps every original edge's particle owner. -/
theorem child_lineOfEdge (edge : (S).Edge) :
    (recoveredChild branches kind slot occupied).data.incidence.lineOfEdge
      (childEdgeEquiv branches kind slot occupied edge) =
        childLineEquiv branches kind slot occupied ((S).lineOfEdge edge) := by
  have read := Section14DescendantSubmolecule.edge_line (M).data (M).wellFormed (C)
    (retainedEdgeEquiv branches kind slot occupied edge)
  exact read.trans (congrArg (Section14DescendantSubmolecule.lineEquiv (M).data (M).wellFormed (C))
    (Subtype.ext (old_lineOfEdge branches kind slot edge)))

end
end Boltzmann.Molecule.Section14Graft
