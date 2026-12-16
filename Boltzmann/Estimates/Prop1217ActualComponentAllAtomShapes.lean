module

public import Boltzmann.Estimates.Prop1217ActualComponentPairShapes

/-!
# Construct singleton shapes on any atom-retaining complete restriction

All original atoms being retained gives the literal native singleton,
without identifying or deleting any other original empty components.
The native degree and later-state Two readers then construct the whole
Two/Three/Four shape required at the actual terminal component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open GeneralCutOutputRegular

/-- A complete restriction retaining all original atoms preserves each
whole singleton shape, including the C fixed-side and O conditions. -/
theorem q1217_actual_component_all_atom_singleton_shapes
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular)
    (allAtoms : ∀ a : source.incidence.Atom, a ∈ source.atomsInMoleculeComponents components) :
    (source.incidence.PieceIsTwo Finset.univ Finset.univ → target.incidence.PieceIsTwo Finset.univ Finset.univ) ∧
    (source.incidence.PieceIsThree Finset.univ Finset.univ → target.incidence.PieceIsThree Finset.univ Finset.univ) ∧
    (source.incidence.PieceIsFour Finset.univ Finset.univ → target.incidence.PieceIsFour Finset.univ Finset.univ) := by
  let decode := fun a : target.incidence.Atom => (R.atomEquiv.symm a).val
  have injective : Function.Injective decode := fun _ _ h => R.atomEquiv.symm.injective (Subtype.ext h)
  have singleton (n : source.incidence.Atom) (one : (Finset.univ : Finset source.incidence.Atom) = {n}) :
      ∃ a : target.incidence.Atom, Finset.univ = {a} ∧ decode a = n := by
    let a := R.atomEquiv ⟨n, allAtoms n⟩
    have decoded : decode a = n := congrArg Subtype.val (R.atomEquiv.symm_apply_apply _)
    refine ⟨a, ?_, decoded⟩
    ext b
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply injective
    exact (Finset.mem_singleton.mp (one ▸ Finset.mem_univ (decode b))).trans decoded.symm
  have nativeRegular := isRegular_of_componentRestriction R regular
  have degree (a : target.incidence.Atom) : target.incidence.pieceDegree Finset.univ Finset.univ a =
      source.incidence.pieceDegree Finset.univ Finset.univ (decode a) := by
    rw [target.incidence.pieceDegree_eq_degreeIn R.targetWellFormed.linePathWellFormed nativeRegular (Finset.mem_univ _),
      source.incidence.pieceDegree_eq_degreeIn R.sourceWellFormed.linePathWellFormed regular (Finset.mem_univ _)]
    exact q1217_actual_component_whole_degree R a
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, one, two⟩
    obtain ⟨a, whole, decoded⟩ := singleton n one
    have original : source.incidence.PieceIsTwoAt Finset.univ {decode a} (decode a) := by
      rw [decoded, ← one]
      exact two
    have native := q1217_actual_component_state_twoAt R regular Finset.univ a (Finset.mem_univ _) original
    simp only [Finset.mem_univ, Finset.filter_true] at native
    refine ⟨a, whole, ?_⟩
    simpa only [← whole] using native
  · rintro ⟨n, one, three⟩
    obtain ⟨a, whole, decoded⟩ := singleton n one
    refine ⟨a, whole, ?_⟩
    rw [degree, decoded]
    exact three
  · rintro ⟨n, one, four⟩
    obtain ⟨a, whole, decoded⟩ := singleton n one
    refine ⟨a, whole, ?_⟩
    rw [degree, decoded]
    exact four

end Boltzmann.HardSphere
