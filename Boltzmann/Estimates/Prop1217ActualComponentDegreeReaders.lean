module

public import Boltzmann.Estimates.Prop1217ActualNativeFreeSingletonShapes
public import Boltzmann.Molecule.ComponentRestrictionBranchPresentation

/-!
# Exact owned-port and degree readers on actual complete components

An actual complete-component restriction retains every port at every
retained atom. Literal incidence equivalences therefore identify the
whole-state nonfixed degree and each original fixed-port predicate.
These are producer facts for the native component analytic APIs, including
components selected from outputs which still contain isolated empty edges.
No shape, degree equality or empty-edge deletion is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The actual inverse port reader preserves its literal atom, side and
incident edge form on a complete-component restriction. -/
theorem q1217_actual_component_port_readers
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) (p : target.incidence.Port) :
    source.incidence.portAtom (R.portEquiv.symm p).val =
        (R.atomEquiv.symm (target.incidence.portAtom p)).val ∧
      target.incidence.portSide p = source.incidence.portSide (R.portEquiv.symm p).val ∧
      target.incidence.edgeForm (target.incidence.portEdge p) =
        source.incidence.edgeForm (source.incidence.portEdge (R.portEquiv.symm p).val) := by
  have owner : (R.portEquiv.symm p).atom = R.atomEquiv.symm (target.incidence.portAtom p) := by
    apply R.atomEquiv.injective
    rw [← R.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have edge : target.incidence.portEdge p = R.edgeEquiv (R.portEquiv.symm p).edge := by
    rw [← R.portEdge_map, Equiv.apply_symm_apply]
  refine ⟨congrArg Subtype.val owner, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using R.portSide_map (R.portEquiv.symm p)
  · rw [edge, R.edgeForm_map]
    rfl

/-- Whole-state degree is preserved by the actual component restriction;
the port bijection is onto because every port of its retained owner stays. -/
theorem q1217_actual_component_whole_degree
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) (a : target.incidence.Atom) :
    target.incidence.degreeIn Finset.univ a =
      source.incidence.degreeIn Finset.univ (R.atomEquiv.symm a).val := by
  have member (p : target.incidence.Port) :
      p ∈ target.incidence.nonFixedPortsIn Finset.univ a ↔
        (R.portEquiv.symm p).val ∈ source.incidence.nonFixedPortsIn Finset.univ
          (R.atomEquiv.symm a).val := by
    rw [target.incidence.mem_nonFixedPortsIn, source.incidence.mem_nonFixedPortsIn,
      target.incidence.portForm_univ, source.incidence.portForm_univ]
    obtain ⟨owner, _, form⟩ := q1217_actual_component_port_readers R p
    rw [form, owner]
    have same : target.incidence.portAtom p = a ↔
        (R.atomEquiv.symm (target.incidence.portAtom p)).val = (R.atomEquiv.symm a).val := by
      constructor
      · exact fun equal => congrArg (fun atom => (R.atomEquiv.symm atom).val) equal
      · exact fun equal => R.atomEquiv.symm.injective (Subtype.ext equal)
    rw [same]
  unfold degreeIn
  apply Finset.card_bij (fun p _ => (R.portEquiv.symm p).val)
  · exact fun p belongs => (member p).mp belongs
  · exact fun p _ q _ equal => R.portEquiv.symm.injective (Subtype.ext equal)
  · intro q belongs
    have owner := ((source.incidence.mem_nonFixedPortsIn _ _ _).mp belongs).1
    let retained := ComponentRestrictionConstruction.portAtRetainedAtom components
      (R.atomEquiv.symm a) q owner
    let p := R.portEquiv retained
    have decoded : (R.portEquiv.symm p).val = q :=
      congrArg Subtype.val (R.portEquiv.symm_apply_apply retained)
    refine ⟨p, (member p).mpr ?_, decoded⟩
    rwa [decoded]

end Boltzmann.HardSphere
