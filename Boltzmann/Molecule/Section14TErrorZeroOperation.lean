module

public import Boltzmann.Molecule.Section14TErrorGeometry
public import Boltzmann.Molecule.Section14RegularizedGoodTree

/-!
# The zero-source-rho error case of Section 14.3 Point 5

A genuine exact TError creation over rho-zero T has rho one, as proved
from its actual carriers. Apply the existing complete physical DOWN tree
on that very error molecule and obtain (14.30) in both subcases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ExactDefinition320TErrorGeneration
open Classical HardSphere RawIncidence
open scoped NNReal
noncomputable section

private theorem unit_gain (cap : ℕ) : (1 : ℝ) / (10 * (cap : ℝ)) ≤ 1 := by
  by_cases zero : cap = 0
  · simp [zero]
  have one : (1 : ℝ) ≤ cap := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  apply (div_le_iff₀ (by positivity : 0 < 10 * (cap : ℝ))).mpr
  nlinarith

/-- The actual rho-zero-source error input has a legal two-case operation
with elementary, nonexceptional outputs and the printed (14.30) gain. -/
theorem section14_physical_zero_source_operation
    {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration p M)
    (sourceZero : generation.source.data.incidence.recollisionNumber
      generation.source.wellFormed.bondOrientation Finset.univ = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let uniqueRoot := generation.section14_unique_root
    let connected := generation.section14_connected
    let hasAtom := generation.section14_data.1
    let noLinks := generation.section14_data.2.1
    let data := M.section14RegularizedData uniqueRoot connected hasAtom noLinks
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases = 2 ∧ ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState data.incidence support) ∧
        (∀ X ∈ (branch.run (baseState data.incidence support)).molecule,
          X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
        (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ) /
          (10 * (p.recollisionCap : ℝ)) ≤
          ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
            data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℝ) := by
  intro uniqueRoot connected hasAtom noLinks data boundary root original support
  have rho : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 1 := by
    rw [generation.section14_data.2.2.2, sourceZero, zero_add]
  obtain ⟨R, first, second, _, _, good⟩ :=
    M.section14RegularizedData_physical_good_tree uniqueRoot connected hasAtom noLinks
      reduction presentations contacts (rho ▸ (by decide : (0 : ℤ) < 1))
  let tree := prop122FourTree d data.incidence epsilon first second (R.steps.map Prod.snd)
  obtain ⟨cases, branches⟩ := good data.links data.layers
  refine ⟨tree, cases, fun branch => ?_⟩
  obtain ⟨legal, _, shapes, count⟩ := branches branch
  refine ⟨legal, shapes, ?_⟩
  have realCount : (1 : ℝ) ≤ ((GoodnessContext.mk epsilon
      (branch.run (baseState data.incidence support)).restriction data.links data.layers).goodCount
      (branch.run (baseState data.incidence support)).molecule : ℝ) := by exact_mod_cast count
  rw [rho, Int.cast_one]
  exact (unit_gain p.recollisionCap).trans realCount

end
end Boltzmann.Molecule.ExactDefinition320TErrorGeneration
