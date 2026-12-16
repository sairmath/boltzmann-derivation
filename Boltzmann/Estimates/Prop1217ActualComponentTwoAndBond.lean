module

public import Boltzmann.Estimates.Prop1217ActualComponentVisibility

/-!
# Construct component Two tests and bonds from the original witnesses

The actual complete-component port, degree and visibility readers lift
both the later-state Two condition and the literal two-port bond. These
are the two structural ingredients of a component ThirtyThreeA shape.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open GeneralCutOutputRegular

/-- The original singleton Two test after an arbitrary deletion produces
the native Two test in the pulled-back component state. -/
theorem q1217_actual_component_state_twoAt
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular) (S : Finset source.incidence.Atom)
    (a : target.incidence.Atom) (survives : (R.atomEquiv.symm a).val ∈ S)
    (shape : source.incidence.PieceIsTwoAt S {(R.atomEquiv.symm a).val} (R.atomEquiv.symm a).val) :
    target.incidence.PieceIsTwoAt (Finset.univ.filter (fun b => (R.atomEquiv.symm b).val ∈ S)) {a} a := by
  let V := Finset.univ.filter (fun b => (R.atomEquiv.symm b).val ∈ S)
  have nativeRegular := isRegular_of_componentRestriction R regular
  have degree : target.incidence.degreeIn V a = 2 := by
    rw [q1217_actual_component_state_degree R S a,
      ← source.incidence.pieceDegree_eq_degreeIn R.sourceWellFormed.linePathWellFormed regular
        (Finset.mem_singleton_self _)]
    exact shape.1
  apply target.incidence.pieceIsTwoAt_of_degreeIn_two R.targetWellFormed.linePathWellFormed
    R.targetWellFormed.parentAcyclic nativeRegular (Finset.mem_filter.mpr ⟨Finset.mem_univ _, survives⟩) degree
  intro isC
  have kind : source.incidence.atomKind (R.atomEquiv.symm a).val = .C := by
    have same := R.atomKind_map (R.atomEquiv.symm a)
    rw [Equiv.apply_symm_apply] at same
    exact same.symm.trans isC
  have fixed (p : target.incidence.Port) (owner : target.incidence.portAtom p = a)
      (form : target.incidence.portForm V p = .nonemptyEnd .fixed) :
      (R.portEquiv.symm p).val ∈ source.incidence.fixedPiecePortsAt S {(R.atomEquiv.symm a).val}
        (R.atomEquiv.symm a).val := by
    rw [source.incidence.fixedPiecePortsAt_eq R.sourceWellFormed.linePathWellFormed regular
      (Finset.mem_singleton_self _)]
    apply (source.incidence.mem_fixedPortsIn _ _ _).mpr
    refine ⟨(q1217_actual_component_port_readers R p).1.trans
      (congrArg (fun b => (R.atomEquiv.symm b).val) owner), ?_⟩
    exact (q1217_actual_component_state_portForm R S p).symm.trans form
  rcases shape.2.1 kind with top | bottom
  · exact ⟨.top, fun p owner form => (q1217_actual_component_port_readers R p).2.1.trans
      (top _ (fixed p owner form))⟩
  · exact ⟨.bottom, fun p owner form => (q1217_actual_component_port_readers R p).2.1.trans
      (bottom _ (fixed p owner form))⟩

/-- A whole-source bond between retained atoms constructs the actual
whole-component bond from the same two original port witnesses. -/
theorem q1217_actual_component_whole_bond
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (m n : target.incidence.Atom) (different : m ≠ n)
    (bond : source.incidence.PieceBondBetween Finset.univ Finset.univ
      (R.atomEquiv.symm m).val (R.atomEquiv.symm n).val) :
    target.incidence.PieceBondBetween Finset.univ Finset.univ m n := by
  obtain ⟨p, q, pOwner, qOwner, _, _, pSees, qSees⟩ := bond
  have lift (r : source.incidence.Port) (a : target.incidence.Atom)
      (owner : source.incidence.portAtom r = (R.atomEquiv.symm a).val) :
      ∃ s : target.incidence.Port, (R.portEquiv.symm s).val = r ∧ target.incidence.portAtom s = a := by
    let retained := ComponentRestrictionConstruction.portAtRetainedAtom components (R.atomEquiv.symm a) r owner
    let s := R.portEquiv retained
    have decoded : (R.portEquiv.symm s).val = r := congrArg Subtype.val (R.portEquiv.symm_apply_apply retained)
    refine ⟨s, decoded, ?_⟩
    apply R.atomEquiv.symm.injective
    apply Subtype.ext
    exact (q1217_actual_component_port_readers R s).1.symm.trans
      ((congrArg source.incidence.portAtom decoded).trans owner)
  obtain ⟨p', pDecoded, pOwner'⟩ := lift p m pOwner
  obtain ⟨q', qDecoded, qOwner'⟩ := lift q n qOwner
  have pSees' : target.incidence.SeesAtom p' n := by
    apply (q1217_actual_component_sees_iff R p' n).mpr
    rwa [pDecoded]
  have qSees' : target.incidence.SeesAtom q' m := by
    apply (q1217_actual_component_sees_iff R q' m).mpr
    rwa [qDecoded]
  refine ⟨p', q', pOwner', qOwner', ?_, ?_, pSees', qSees'⟩
  · exact target.incidence.piecePortForm_eq_bond_of_seesAtom R.targetWellFormed.linePathWellFormed
      (fun _ _ => Finset.mem_univ _) (Finset.mem_univ n)
      (by rw [pOwner']; exact Ne.symm different) pSees'
  · exact target.incidence.piecePortForm_eq_bond_of_seesAtom R.targetWellFormed.linePathWellFormed
      (fun _ _ => Finset.mem_univ _) (Finset.mem_univ m)
      (by rw [qOwner']; exact different) qSees'

end Boltzmann.HardSphere
