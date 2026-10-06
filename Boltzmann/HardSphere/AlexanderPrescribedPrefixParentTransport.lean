module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixParentOrder
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixCutBonds

/-!
# Genuine parent bonds survive between retained endpoint atoms

The ambient one-port-per-side law exhausts each original bond's ports.
When its actual parent and child are retained, the bond is internal and
the existing induced-form relation forces its named target form to remain
bond. Actual side incidences then preserve and reflect ParentVia on this
same edge. No target path or prefix-validity certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}

/-- Both literal retained endpoint atoms retain every port of their
actual parent bond, by source side-port uniqueness. -/
theorem bondInternal_of_parentVia (orientation : data.incidence.BondOrientationWellFormed)
    {edge : data.incidence.Edge} (parent child : RetainedSubmoleculeAtom data completed)
    (step : data.incidence.ParentVia edge parent.1 child.1) :
    BondInternalToAtomSubmolecule data completed edge := by
  refine ⟨step.1, ?_⟩
  intro port member
  have same := bondPort_eq_portOnSide orientation ⟨edge, step.1⟩
    ((data.incidence.mem_portsOfEdge edge port).mp member)
  rw [same]
  cases data.incidence.portSide port with
  | bottom =>
      change orientation.parentAtom ⟨edge, step.1⟩ ∈ completed
      rw [← orientation.eq_parentAtom_of_parentVia step]
      exact parent.2
  | top =>
      change orientation.childAtom ⟨edge, step.1⟩ ∈ completed
      rw [← orientation.eq_childAtom_of_parentVia step]
      exact child.2

/-- The actual induced-form relation keeps an internal original bond
as that same bond, without a target form premise. -/
theorem edgeForm_eq_bond_of_internal (edge : RetainedSubmoleculeEdge data completed)
    (internal : BondInternalToAtomSubmolecule data completed edge.1) :
    (incidence data completed).edgeForm (edgeNaming data completed (.inl edge)) = .bond :=
  (edgeForm_retained edge).unique (.internalBond internal)

/-- Literal retained parent steps are preserved and reflected, with the
same bond identity and unchanged parent-bottom and child-top incidences. -/
theorem parentVia_naming_iff (orientation : data.incidence.BondOrientationWellFormed)
    (edge : RetainedSubmoleculeEdge data completed)
    (parent child : RetainedSubmoleculeAtom data completed) :
    (incidence data completed).ParentVia (edgeNaming data completed (.inl edge))
        (atomNaming data completed parent) (atomNaming data completed child) ↔
      data.incidence.ParentVia edge.1 parent.1 child.1 := by
  constructor
  · exact parentVia_reflects edge parent child
  · intro step
    exact ⟨edgeForm_eq_bond_of_internal edge (bondInternal_of_parentVia orientation parent child step),
      (edgeAtAtomOnSide_retained_iff parent .bottom edge).mpr step.2.1,
      (edgeAtAtomOnSide_retained_iff child .top edge).mpr step.2.2⟩

end Boltzmann.Molecule.AlexanderPrescribedPrefix
