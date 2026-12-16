module

public import Boltzmann.Molecule.Section14GraftBranchSource
public import Boltzmann.Molecule.Section14GraftRawIncidence

/-! # Proposition 14.4: the original source incidence embeds in the graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

/-- The actual original source atom retained in its branch. -/
def oldAtom (atom : (Section14GraftBranch.source (branches slot)).Atom) : (incidence branches kind).Atom :=
  atomEquiv branches (.inr ⟨slot, (Section14GraftBranch.sourceAtomEquiv (branches slot)).symm atom⟩)

/-- The actual original source edge retained in its branch. -/
def oldEdge (edge : (Section14GraftBranch.source (branches slot)).Edge) : (incidence branches kind).Edge :=
  edgeEquiv branches (.inr ⟨slot, (Section14GraftBranch.sourceEdgeEquiv (branches slot)).symm edge⟩)

/-- The actual original source port retained in its branch. -/
def oldPort (port : (Section14GraftBranch.source (branches slot)).Port) : (incidence branches kind).Port :=
  portEquiv branches (.inr ⟨slot, (Section14GraftBranch.sourcePortEquiv (branches slot)).symm port⟩)

/-- The actual original source particle retained in its branch. -/
def oldLine (line : (Section14GraftBranch.source (branches slot)).Line) : (incidence branches kind).Line :=
  lineEquiv branches ⟨slot, (Section14GraftBranch.sourceLineEquiv (branches slot)).symm line⟩

/-- Distinct original source atoms remain distinct. -/
theorem oldAtom_injective : Function.Injective (oldAtom branches kind slot) := by
  intro first second equal
  apply (Section14GraftBranch.sourceAtomEquiv (branches slot)).symm.injective
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((atomEquiv branches).injective equal))).2

/-- Distinct original source edges remain distinct. -/
theorem oldEdge_injective : Function.Injective (oldEdge branches kind slot) := by
  intro first second equal
  apply (Section14GraftBranch.sourceEdgeEquiv (branches slot)).symm.injective
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((edgeEquiv branches).injective equal))).2

/-- Actual source port-atom incidence is preserved. -/
theorem old_portAtom (port : (Section14GraftBranch.source (branches slot)).Port) :
    (incidence branches kind).portAtom (oldPort branches kind slot port) =
      oldAtom branches kind slot ((Section14GraftBranch.source (branches slot)).portAtom port) := by
  obtain ⟨port, rfl⟩ := (Section14GraftBranch.sourcePortEquiv (branches slot)).surjective port
  rw [Section14GraftBranch.source_portAtom]
  simp only [oldPort, oldAtom, Equiv.symm_apply_apply]
  exact portAtom_read _ _ _

/-- Actual source port-edge incidence is preserved. -/
theorem old_portEdge (port : (Section14GraftBranch.source (branches slot)).Port) :
    (incidence branches kind).portEdge (oldPort branches kind slot port) =
      oldEdge branches kind slot ((Section14GraftBranch.source (branches slot)).portEdge port) := by
  obtain ⟨port, rfl⟩ := (Section14GraftBranch.sourcePortEquiv (branches slot)).surjective port
  rw [Section14GraftBranch.source_portEdge]
  simp only [oldPort, oldEdge, Equiv.symm_apply_apply]
  exact portEdge_read _ _ _

/-- Actual source port sides are preserved. -/
theorem old_portSide (port : (Section14GraftBranch.source (branches slot)).Port) :
    (incidence branches kind).portSide (oldPort branches kind slot port) =
      (Section14GraftBranch.source (branches slot)).portSide port := by
  obtain ⟨port, rfl⟩ := (Section14GraftBranch.sourcePortEquiv (branches slot)).surjective port
  rw [Section14GraftBranch.source_portSide]
  simp only [oldPort, Equiv.symm_apply_apply]
  exact portSide_read _ _ _

/-- Actual source particle ownership is preserved. -/
theorem old_lineOfEdge (edge : (Section14GraftBranch.source (branches slot)).Edge) :
    (incidence branches kind).lineOfEdge (oldEdge branches kind slot edge) =
      oldLine branches kind slot ((Section14GraftBranch.source (branches slot)).lineOfEdge edge) := by
  obtain ⟨edge, rfl⟩ := (Section14GraftBranch.sourceEdgeEquiv (branches slot)).surjective edge
  rw [Section14GraftBranch.source_lineOfEdge]
  simp only [oldEdge, oldLine, Equiv.symm_apply_apply]
  exact lineOfEdge_read _ _ _

/-- An actual original bond remains a bond in the graft. -/
theorem old_bond (edge : (Section14GraftBranch.source (branches slot)).Edge)
    (bond : (Section14GraftBranch.source (branches slot)).edgeForm edge = .bond) :
    (incidence branches kind).edgeForm (oldEdge branches kind slot edge) = .bond := by
  obtain ⟨edge, rfl⟩ := (Section14GraftBranch.sourceEdgeEquiv (branches slot)).surjective edge
  change (incidence branches kind).edgeForm
    (edgeEquiv branches (.inr ⟨slot, (Section14GraftBranch.sourceEdgeEquiv (branches slot)).symm
      (Section14GraftBranch.sourceEdgeEquiv (branches slot) edge)⟩)) = .bond
  rw [Equiv.symm_apply_apply, edgeForm_read]
  exact Section14GraftBranch.source_bond _ _ bond

/-- Original atomic edge incidence is retained with its actual port witness. -/
theorem old_edgeAt {atom : (Section14GraftBranch.source (branches slot)).Atom}
    {edge : (Section14GraftBranch.source (branches slot)).Edge} {side : Side}
    (atAtom : (Section14GraftBranch.source (branches slot)).EdgeAtAtomOnSide atom side edge) :
    (incidence branches kind).EdgeAtAtomOnSide (oldAtom branches kind slot atom) side
      (oldEdge branches kind slot edge) := by
  obtain ⟨port, atomEq, sideEq, edgeEq⟩ := (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mp atAtom
  refine (RawIncidence.edgeAtAtomOnSide_iff _ _ _ _).mpr ⟨oldPort branches kind slot port, ?_, ?_, ?_⟩
  · exact (old_portAtom _ _ _ _).trans (congrArg (oldAtom branches kind slot) atomEq)
  · exact (old_portSide _ _ _ _).trans sideEq
  · exact (old_portEdge _ _ _ _).trans (congrArg (oldEdge branches kind slot) edgeEq)

/-- Every original serial pair remains serial on its original particle. -/
theorem old_serial {atom : (Section14GraftBranch.source (branches slot)).Atom}
    {bottom top : (Section14GraftBranch.source (branches slot)).Edge}
    (serial : (Section14GraftBranch.source (branches slot)).SerialAt atom bottom top) :
    (incidence branches kind).SerialAt (oldAtom branches kind slot atom)
      (oldEdge branches kind slot bottom) (oldEdge branches kind slot top) := by
  refine ⟨old_edgeAt _ _ _ serial.1, old_edgeAt _ _ _ serial.2.1, ?_⟩
  rw [old_lineOfEdge, old_lineOfEdge, serial.2.2]

/-- Every original parent bond remains the same actual parent bond. -/
theorem old_parentVia {parent child : (Section14GraftBranch.source (branches slot)).Atom}
    {edge : (Section14GraftBranch.source (branches slot)).Edge}
    (via : (Section14GraftBranch.source (branches slot)).ParentVia edge parent child) :
    (incidence branches kind).ParentVia (oldEdge branches kind slot edge)
      (oldAtom branches kind slot parent) (oldAtom branches kind slot child) :=
  ⟨old_bond _ _ _ _ via.1, old_edgeAt _ _ _ via.2.1, old_edgeAt _ _ _ via.2.2⟩

end
end Boltzmann.Molecule.Section14Graft
