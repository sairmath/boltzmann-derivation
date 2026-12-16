module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixIncidenceLaws

/-!
# Parent order of the constructed raw prefix

Every target parent step is a literal retained source bond with both
temporal side incidences preserved. Projecting an actual target parent
cycle would therefore produce an actual source parent cycle. Thus source
parent acyclicity gives target acyclicity without a target order certificate,
a numerical layer argument, or a cardinality shortcut. No nonempty line-path
or layered physical realization is claimed by this separate order theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}

private theorem source_bond_of_induced_bond {edge : data.incidence.Edge} {form : EdgeForm}
    (induced : AtomSubmoleculeInducedEdgeForm data completed edge form) (bond : form = .bond) :
    data.incidence.edgeForm edge = .bond := by
  cases induced with
  | internalBond internal => exact internal.1
  | crossingBond => cases bond
  | inheritedEnd => exact bond

/-- An actual target parent bond reflects to the very same source bond
and its unchanged parent-bottom and child-top incidences. -/
theorem parentVia_reflects (edge : RetainedSubmoleculeEdge data completed)
    (parent child : RetainedSubmoleculeAtom data completed)
    (step : (incidence data completed).ParentVia (edgeNaming data completed (.inl edge))
      (atomNaming data completed parent) (atomNaming data completed child)) :
    data.incidence.ParentVia edge.1 parent.1 child.1 :=
  ⟨source_bond_of_induced_bond (edgeForm_retained edge) step.1,
    (edgeAtAtomOnSide_retained_iff parent .bottom edge).mp step.2.1,
    (edgeAtAtomOnSide_retained_iff child .top edge).mp step.2.2⟩

/-- Projecting actual target atom identities reflects every parent step. -/
theorem parent_reflects {parent child : (incidence data completed).Atom}
    (step : (incidence data completed).Parent parent child) :
    data.incidence.Parent ((atomNaming data completed).symm parent).1
      ((atomNaming data completed).symm child).1 := by
  obtain ⟨sourceParent, rfl⟩ := (atomNaming data completed).surjective parent
  obtain ⟨sourceChild, rfl⟩ := (atomNaming data completed).surjective child
  obtain ⟨edge, step⟩ := step
  obtain ⟨raw, rfl⟩ := (edgeNaming data completed).surjective edge
  cases raw with
  | inr vacant =>
      have impossible := (edgeForm_vacant vacant).symm.trans step.1
      cases impossible
  | inl retained =>
      simpa only [Equiv.symm_apply_apply] using
        (show data.incidence.Parent sourceParent.1 sourceChild.1 from
          ⟨retained.1, parentVia_reflects retained sourceParent sourceChild step⟩)

/-- No parent cycle is created by the concrete prefix incidence. The
source acyclicity assumption remains explicit and is not replaced by layers. -/
theorem parentAcyclic (source : data.incidence.ParentAcyclic) :
    (incidence data completed).ParentAcyclic := by
  intro atom cycle
  exact source ((atomNaming data completed).symm atom).1
    (cycle.lift (fun value => ((atomNaming data completed).symm value).1)
      (fun _ _ step => parent_reflects step))

end Boltzmann.Molecule.AlexanderPrescribedPrefix
