module

public import Boltzmann.Molecule.Section14ClusterGoodBlocks
public import Boltzmann.Molecule.Section14ClusterGoodTree

/-!
# Section 14.3 Choice 2: the actual original operation sequence and gain

Every positive original exact cluster contributes one original good
piece at a distinct rank. The existing rho decomposition and cluster cap
turn their total into the printed rho/(10 Gamma) gain. The legal nested
near/far tree has at most 2^|M| cases and no 33B, Four or 44 output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
open scoped NNReal
noncomputable section

private theorem positive_count_le_atoms {p : MoleculeData.Definition320TParameters}
    (M : LabeledMolecule) (member : MoleculeData.ExactIsTRepresentative p M)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    Fintype.card {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster} ≤
        Fintype.card M.data.incidence.Atom := by
  obtain ⟨anchor, _, owns⟩ := cyclic_cluster_rank_embedding M member presentations
  apply Fintype.card_le_of_injective (fun q => (anchor q).val.val)
  intro a b equal
  have same : anchor a = anchor b := Subtype.ext (Subtype.ext equal)
  apply Subtype.ext
  exact (owns a).1.symm.trans ((congrArg
    (M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top) same).trans (owns b).1)

private theorem ratio_of_count (rho : ℤ) (cap count : ℕ)
    (bound : rho ≤ (cap : ℤ) * count) : (rho : ℝ) / (10 * (cap : ℝ)) ≤ count := by
  by_cases zero : cap = 0
  · simp [zero]
  have positive : 0 < (cap : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) positive)).mpr
  have realBound : (rho : ℝ) ≤ (cap : ℝ) * count := by exact_mod_cast bound
  have nonnegative : (0 : ℝ) ≤ (cap : ℝ) * count := by positivity
  nlinarith

private theorem output_shapes {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (R : M.proposition1217Run) (four : R.fourCount = 0)
    (shapes : ∀ entry ∈ R.steps, M.PieceIsTwo entry.1 entry.2 ∨ M.PieceIsThree entry.1 entry.2 ∨
      M.PieceIsThirtyThreeA entry.1 entry.2) :
    ∀ X ∈ M.section14RecordedPieces R.steps, X.IsElementary ∧
      ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour := by
  rintro X member
  obtain ⟨entry, inSteps, rfl⟩ := List.mem_map.mp member
  have shape : M.PieceIsTwo entry.1 entry.2 ∨ M.PieceIsThree entry.1 entry.2 ∨
      M.PieceIsFour entry.1 entry.2 ∨ M.PieceIsThirtyThreeA entry.1 entry.2 := by
    rcases shapes entry inSteps with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  have excluded := p1218_lower_finish_noExceptional shape
  rw [CutComponent.piece_remainderOf_isElementary_iff M path acyclic regular,
    CutComponent.piece_remainderOf_isThirtyThreeB_iff M path acyclic regular,
    CutComponent.piece_remainderOf_isFour_iff M path acyclic regular,
    CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular]
  exact ⟨R.elementary entry inSteps, excluded.1,
    fun bad => List.countP_eq_zero.mp four entry inSteps (decide_eq_true bad), excluded.2⟩

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The actual Choice 2 tree counts every cyclic original cluster. This
stronger count is also consumed after deleting the extra error O. -/
theorem physical_choice_two_counted_operation
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases ≤ 2 ^ Fintype.card M.data.incidence.Atom ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState data.incidence support) ∧
        (∀ X ∈ (branch.run (baseState data.incidence support)).molecule,
          X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
        Fintype.card {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
          0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster} ≤
          (GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
            data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule := by
  intro data boundary root original support
  obtain ⟨blocks, index, pairs, R, start, finish, record, four, shapes, good⟩ :=
    physical_cluster_good_blocks M member hasAtom reduction presentations contacts
  have nonempty : (Finset.univ : Finset data.incidence.Atom).Nonempty := by
    obtain ⟨atom⟩ := hasAtom
    exact ⟨atom, Finset.mem_univ _⟩
  obtain ⟨tree, cases, branches⟩ := data.incidence.section14_cluster_good_tree R start finish nonempty
    blocks record index pairs epsilon support data.links data.layers
    (fun q j => good q data.links data.layers j)
  have cardinal := positive_count_le_atoms M member presentations
  refine ⟨tree, cases.trans_le (Nat.pow_le_pow_right (by decide) cardinal), ?_⟩
  intro branch
  obtain ⟨legal, output, count⟩ := branches branch
  let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
    hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  refine ⟨legal, output.symm ▸ output_shapes wf.linePathWellFormed wf.parentAcyclic regular R four shapes, ?_⟩
  exact count

/-- The actual physical T input satisfies Choice 2's operation-sequence
requirement (14.30), on its original copied regular-contact support. -/
theorem physical_choice_two_operation
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases ≤ 2 ^ Fintype.card M.data.incidence.Atom ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState data.incidence support) ∧
        (∀ X ∈ (branch.run (baseState data.incidence support)).molecule,
          X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
        (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ) /
          (10 * (p.recollisionCap : ℝ)) ≤
          ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
            data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℝ) := by
  intro data boundary root original support
  let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
    0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
  obtain ⟨tree, cases, branches⟩ :=
    physical_choice_two_counted_operation M member hasAtom reduction presentations contacts
  refine ⟨tree, cases, fun branch => ?_⟩
  obtain ⟨legal, shapes, count⟩ := branches branch
  refine ⟨legal, shapes, ?_⟩
  have rhoBound := section14_exactT_rho_le_cap_mul_cyclic_clusters M member
  have card : Fintype.card Q = (Finset.univ.filter fun cluster : M.data.ExactLayerCluster M.data.layers.bounds.top =>
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster).card :=
    Fintype.card_subtype _
  rw [← card] at rhoBound
  have castCount : (Fintype.card Q : ℤ) ≤
      ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
        data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℤ) := by
    exact_mod_cast count
  exact ratio_of_count _ _ _ (rhoBound.trans (mul_le_mul_of_nonneg_left castCount (by positivity)))

end
end Boltzmann.Molecule.Section14ClusterPieces
