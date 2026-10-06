module

public import Boltzmann.Estimates.Prop1217ActualComponentDegreeReaders
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Produce canonical actual singleton-component shapes

A singleton whole-atom shape determines its actual atom-bearing complete
component. Restricting to this component retains the sole atom and every
owned port, and preserves its Two/Three/Four shape. Other complete
components, especially isolated empty edges, stay in the original data;
no no-empty condition or all-C assumption is used. The canonical native
shape is exactly the input required by the actual component analytic APIs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ComponentRestrictionConstruction GeneralCutOutputRegular

/-- Every actual atom belongs to its literal complete component. -/
theorem q1217_actual_atom_mem_own_component (data : MoleculeData) (wf : data.WellFormed)
    (n : data.incidence.Atom) :
    n ∈ data.atomsInMoleculeComponents {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n} := by
  rw [data.mem_atomsInMoleculeComponents_iff]
  let port := (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts n).first
  refine ⟨data.incidence.portEdge port, .bottom, ?_, ?_⟩
  · change data.incidence.moleculeComponentOfEdge (data.incidence.portEdge port) ∈ _
    exact Finset.mem_singleton.mpr rfl
  · exact data.incidence.edgeAtAtomOnBottom_portEdge
      (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts n).first_mem

/-- Restricting a whole-singleton molecule to its actual atom component
constructs the SAME native singleton shapes while leaving empty components
outside this selected component in the original source. -/
theorem q1217_actual_component_singleton_shapes (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (n : data.incidence.Atom)
    (whole : (Finset.univ : Finset data.incidence.Atom) = {n}) :
    let component := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts n
    let target := componentRestrictionData data wf {component}
    (data.incidence.PieceIsTwo Finset.univ Finset.univ → target.incidence.PieceIsTwo Finset.univ Finset.univ) ∧
      (data.incidence.PieceIsThree Finset.univ Finset.univ → target.incidence.PieceIsThree Finset.univ Finset.univ) ∧
      (data.incidence.PieceIsFour Finset.univ Finset.univ → target.incidence.PieceIsFour Finset.univ Finset.univ) := by
  intro component target
  let R := canonicalComponentRestrictionRealization wf {component}
  let a := R.atomEquiv ⟨n, q1217_actual_atom_mem_own_component data wf n⟩
  have decoded : (R.atomEquiv.symm a).val = n := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
  have sourceOnly (b : data.incidence.Atom) : b = n :=
    Finset.mem_singleton.mp (whole ▸ Finset.mem_univ b)
  have targetWhole : (Finset.univ : Finset target.incidence.Atom) = {a} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply R.atomEquiv.symm.injective
    exact Subtype.ext ((sourceOnly _).trans decoded.symm)
  have nativeRegular := isRegular_of_componentRestriction R regular
  have degree : target.incidence.pieceDegree Finset.univ Finset.univ a =
      data.incidence.pieceDegree Finset.univ Finset.univ n := by
    rw [target.incidence.pieceDegree_eq_degreeIn R.targetWellFormed.linePathWellFormed
      nativeRegular (Finset.mem_univ a), data.incidence.pieceDegree_eq_degreeIn
      wf.linePathWellFormed regular (Finset.mem_univ n), q1217_actual_component_whole_degree R a, decoded]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨original, _, shape⟩
    have shape : data.incidence.PieceIsTwoAt Finset.univ Finset.univ n := sourceOnly original ▸ shape
    refine ⟨a, targetWhole, ?_⟩
    have actualDegree : target.incidence.degreeIn Finset.univ a = 2 := by
      rw [← target.incidence.pieceDegree_eq_degreeIn R.targetWellFormed.linePathWellFormed
        nativeRegular (Finset.mem_univ a), degree]
      exact shape.1
    have two : target.incidence.PieceIsTwoAt Finset.univ {a} a := by
      apply target.incidence.pieceIsTwoAt_of_degreeIn_two R.targetWellFormed.linePathWellFormed
        R.targetWellFormed.parentAcyclic nativeRegular (Finset.mem_univ a) actualDegree
      intro isC
      have originalC : data.incidence.atomKind n = .C := by
        have kind := R.atomKind_map (R.atomEquiv.symm a)
        rw [Equiv.apply_symm_apply, decoded] at kind
        exact kind.symm.trans isC
      have fixed (p : target.incidence.Port) (owner : target.incidence.portAtom p = a)
          (form : target.incidence.portForm Finset.univ p = .nonemptyEnd .fixed) :
          (R.portEquiv.symm p).val ∈ data.incidence.fixedPiecePortsAt Finset.univ Finset.univ n := by
        rw [data.incidence.fixedPiecePortsAt_eq wf.linePathWellFormed regular (Finset.mem_univ n)]
        obtain ⟨sameOwner, _, sameForm⟩ := q1217_actual_component_port_readers R p
        refine (data.incidence.mem_fixedPortsIn _ _ _).mpr ⟨?_, ?_⟩
        · rw [sameOwner, owner, decoded]
        · rw [data.incidence.portForm_univ, ← sameForm, ← target.incidence.portForm_univ]
          exact form
      rcases shape.2.1 originalC with top | bottom
      · exact ⟨.top, fun p owner form => (q1217_actual_component_port_readers R p).2.1.trans
          (top _ (fixed p owner form))⟩
      · exact ⟨.bottom, fun p owner form => (q1217_actual_component_port_readers R p).2.1.trans
          (bottom _ (fixed p owner form))⟩
    simpa only [← targetWhole] using two
  · rintro ⟨original, _, three⟩
    refine ⟨a, targetWhole, ?_⟩
    rw [degree]
    exact sourceOnly original ▸ three
  · rintro ⟨original, _, four⟩
    refine ⟨a, targetWhole, ?_⟩
    rw [degree]
    exact sourceOnly original ▸ four

end Boltzmann.HardSphere
