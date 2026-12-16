module

public import Boltzmann.Estimates.Prop1217ActualComponentTwoAndBond
public import Boltzmann.Estimates.Prop1217ActualComponentSingletonShapes

/-!
# Construct the actual complete component of a ThirtyThreeA leaf

The original paired shape places both atoms in the first atom's actual
complete component: its bond gives literal visibility to the second.
Every original atom is one of these two, so the canonical restriction
retains them all. Its whole paired shape, including the intermediate Two
erase, is then constructed from exact component readers. Empty source
components remain untouched outside that chosen atom-bearing component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open GeneralCutOutputRegular ComponentRestrictionConstruction

/-- When a complete-component restriction retains all original atoms, an
original whole ThirtyThreeA shape constructs its native whole shape. -/
theorem q1217_actual_component_thirtyThreeA
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular)
    (allAtoms : ∀ a : source.incidence.Atom, a ∈ source.atomsInMoleculeComponents components)
    (shape : source.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    target.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  let decode := fun a : target.incidence.Atom => (R.atomEquiv.symm a).val
  have injective : Function.Injective decode := fun _ _ h => R.atomEquiv.symm.injective (Subtype.ext h)
  have image : (Finset.univ.image decode : Finset source.incidence.Atom) = Finset.univ := by
    ext x
    constructor
    · exact fun _ => Finset.mem_univ _
    · intro _
      exact Finset.mem_image.mpr ⟨R.atomEquiv ⟨x, allAtoms x⟩, Finset.mem_univ _,
        congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)⟩
  have liftPair (x y : source.incidence.Atom) (different : x ≠ y)
      (pair : (Finset.univ : Finset source.incidence.Atom) = {x, y}) :
      ∃ m n : target.incidence.Atom, m ≠ n ∧ Finset.univ = {m, n} ∧ decode m = x ∧ decode n = y := by
    let m := R.atomEquiv ⟨x, allAtoms x⟩
    let n := R.atomEquiv ⟨y, allAtoms y⟩
    have mDecoded : decode m = x := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
    have nDecoded : decode n = y := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
    refine ⟨m, n, ?_, ?_, mDecoded, nDecoded⟩
    · intro same
      exact different (mDecoded.symm.trans ((congrArg decode same).trans nDecoded))
    · apply Finset.image_injective injective
      rw [image, pair, Finset.image_insert, Finset.image_singleton, mDecoded, nDecoded]
  have nativeRegular := isRegular_of_componentRestriction R regular
  have degree (a : target.incidence.Atom) :
      target.incidence.pieceDegree Finset.univ Finset.univ a =
        source.incidence.pieceDegree Finset.univ Finset.univ (decode a) := by
    rw [target.incidence.pieceDegree_eq_degreeIn R.targetWellFormed.linePathWellFormed nativeRegular (Finset.mem_univ _),
      source.incidence.pieceDegree_eq_degreeIn R.sourceWellFormed.linePathWellFormed regular (Finset.mem_univ _)]
    exact q1217_actual_component_whole_degree R a
  have thirty : target.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
    obtain ⟨x, y, different, pair, bond, xDegree, yDegree⟩ := shape.1
    obtain ⟨m, n, nativeDifferent, nativePair, mDecoded, nDecoded⟩ := liftPair x y different pair
    refine ⟨m, n, nativeDifferent, nativePair, ?_, ?_, ?_⟩
    · apply q1217_actual_component_whole_bond R m n nativeDifferent
      change source.incidence.PieceBondBetween Finset.univ Finset.univ (decode m) (decode n)
      rwa [mDecoded, nDecoded]
    · rw [degree, mDecoded]
      exact xDegree
    · rw [degree, nDecoded]
      exact yDegree
  obtain ⟨x, y, different, pair, two⟩ := shape.2
  obtain ⟨m, n, nativeDifferent, nativePair, mDecoded, nDecoded⟩ := liftPair x y different pair
  have state : (Finset.univ.filter (fun b : target.incidence.Atom => decode b ∈ Finset.univ.erase x)) = Finset.univ.erase m := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      ← mDecoded]
    exact not_congr injective.eq_iff
  have survives : decode n ∈ Finset.univ.erase x := by
    rw [nDecoded]
    exact Finset.mem_erase.mpr ⟨Ne.symm different, Finset.mem_univ _⟩
  have oldTwo : source.incidence.PieceIsTwoAt (Finset.univ.erase x) {decode n} (decode n) := by
    rwa [nDecoded]
  have newTwo := q1217_actual_component_state_twoAt R regular (Finset.univ.erase x) n survives oldTwo
  change target.incidence.PieceIsTwoAt (Finset.univ.filter (fun b => decode b ∈ Finset.univ.erase x)) {n} n at newTwo
  rw [state] at newTwo
  exact ⟨thirty, m, n, nativeDifferent, nativePair, newTwo⟩

/-- The atom-bearing canonical component and its ThirtyThreeA shape are
produced by the original whole paired shape, including both atoms. -/
theorem q1217_actual_pair_component_shape
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    ∃ atom : data.incidence.Atom,
      let component := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom
      (∀ a : data.incidence.Atom, a ∈ data.atomsInMoleculeComponents {component}) ∧
      (componentRestrictionData data wf {component}).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  obtain ⟨m, n, _, pair, bond, _, _⟩ := shape.1
  let component := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts m
  have mRetained : m ∈ data.atomsInMoleculeComponents {component} := q1217_actual_atom_mem_own_component data wf m
  obtain ⟨p, _, pOwner, _, _, _, sees, _⟩ := bond
  have nRetained : n ∈ data.atomsInMoleculeComponents {component} :=
    q1217_actual_component_sees_retained data {component} p n (pOwner.symm ▸ mRetained) sees
  have allAtoms : ∀ a : data.incidence.Atom, a ∈ data.atomsInMoleculeComponents {component} := by
    intro a
    have member : a ∈ ({m, n} : Finset data.incidence.Atom) := pair ▸ Finset.mem_univ a
    rcases Finset.mem_insert.mp member with rfl | member
    · exact mRetained
    · exact (Finset.mem_singleton.mp member) ▸ nRetained
  exact ⟨m, allAtoms, q1217_actual_component_thirtyThreeA
    (canonicalComponentRestrictionRealization wf {component}) regular allAtoms shape⟩

end Boltzmann.HardSphere
