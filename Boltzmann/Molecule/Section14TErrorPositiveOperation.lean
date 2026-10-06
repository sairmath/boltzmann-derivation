module

public import Boltzmann.Molecule.Section14ErrorDeletionContact
public import Boltzmann.Molecule.Section14TErrorGeometry
public import Boltzmann.Molecule.Section14ChoiceTwoOperation

/-!
# Actual positive-source-rho error reduction to the supplied T tree

The supplied error O is deleted on the same physical trajectory. Its
retained contacts feed the existing counted Choice 2 tree on that exact
T source. The original error rho is source rho plus one, so the stronger
cyclic-cluster count still pays the printed error rho/(10 Gamma).
This is the operation AFTER deletion; comparison of the error integral
with that retained source integral is a separate analytic requirement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ExactDefinition320TErrorGeneration
open Classical HardSphere RawIncidence LabeledMolecule
open scoped NNReal
noncomputable section

private theorem positive_source_nonempty
    {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (g : ExactDefinition320TErrorGeneration p M)
    (positive : 0 < g.source.data.incidence.recollisionNumber g.source.wellFormed.bondOrientation Finset.univ) :
    Nonempty g.source.data.incidence.Atom := by
  have rho := section14_connected_rho_card g.source _ (section14_exact_T_connected g.source_isExactT)
  have lines : 0 < Fintype.card g.source.data.incidence.Line :=
    Fintype.card_pos_iff.mpr ⟨g.source.section14RootLine g.source_isExactT.2.2.2.1⟩
  have atoms : 0 < g.source.data.incidence.atomCount := by
    simp only [Identity.card] at lines
    omega
  apply Fintype.card_pos_iff.mp
  simpa only [Identity.card] using atoms

private theorem error_gain (rho : ℤ) (cap count : ℕ)
    (positive : 0 < rho) (bound : rho ≤ (cap : ℤ) * count) :
    ((rho + 1 : ℤ) : ℝ) / (10 * (cap : ℝ)) ≤ count := by
  by_cases zero : cap = 0
  · simp [zero]
  have capPositive : 0 < (cap : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  have one : (1 : ℝ) ≤ rho := by exact_mod_cast positive
  have upper : (rho : ℝ) ≤ (cap : ℝ) * count := by exact_mod_cast bound
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) capPositive)).mpr
  push_cast
  nlinarith

/-- The actual error reduction supplies a legal tree on the original
T source, with gain measured by the ORIGINAL ERROR recollision number. -/
theorem section14_positive_source_operation_after_deletion
    {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (g : ExactDefinition320TErrorGeneration p M)
    (positive : 0 < g.source.data.incidence.recollisionNumber g.source.wellFormed.bondOrientation Finset.univ)
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom, (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (sourcePresentations : g.source.data.incidence.Definition73AtomBranchPresentationFamily) :
    let S := g.source
    let member := g.source_isExactT
    let hasAtom := positive_source_nonempty g positive
    let data := S.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := S.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := S.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => S.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (sourcePresentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases ≤ 2 ^ Fintype.card S.data.incidence.Atom ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState data.incidence support) ∧
        (∀ X ∈ (branch.run (baseState data.incidence support)).molecule,
          X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
        (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ) /
          (10 * (p.recollisionCap : ℝ)) ≤
          ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
            data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℝ) := by
  intro S member hasAtom data boundary root original support
  let Q := {cluster : S.data.ExactLayerCluster S.data.layers.bounds.top //
    0 < S.data.exactLayerClusterRecollisionNumber S.wellFormed S.data.layers.bounds.top cluster}
  obtain ⟨tree, cases, branches⟩ := Section14ClusterPieces.physical_choice_two_counted_operation S member hasAtom
    (g.created.creation.section14Reduction reduction) sourcePresentations
    (g.created.creation.section14Reduction_regularContact reduction presentations sourcePresentations contacts)
  refine ⟨tree, cases, fun branch => ?_⟩
  obtain ⟨legal, shapes, count⟩ := branches branch
  refine ⟨legal, shapes, ?_⟩
  have rhoBound := section14_exactT_rho_le_cap_mul_cyclic_clusters S member
  have card : Fintype.card Q = (Finset.univ.filter fun cluster : S.data.ExactLayerCluster S.data.layers.bounds.top =>
      0 < S.data.exactLayerClusterRecollisionNumber S.wellFormed S.data.layers.bounds.top cluster).card :=
    Fintype.card_subtype _
  rw [← card] at rhoBound
  have castCount : (Fintype.card Q : ℤ) ≤
      ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
        data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℤ) := by
    exact_mod_cast count
  rw [g.section14_data.2.2.2]
  exact error_gain _ _ _ positive (rhoBound.trans (mul_le_mul_of_nonneg_left castCount (by positivity)))

end
end Boltzmann.Molecule.ExactDefinition320TErrorGeneration
