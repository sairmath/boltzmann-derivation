module

public import Boltzmann.Molecule.Section14RegularizedGoodCount
public import Boltzmann.Molecule.Section14RecordedOperation

/-!
# The actual Section 14 first-pair two-branch operation tree

The original positive-rho physical input supplies a legal operation tree
with exactly two subcases, only elementary outputs, no 33B/4/44, and at
least one good output on each branch. The tree replays the same complete
record used by the reference and good-count proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

private theorem recorded_shapes {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (R : M.proposition1217Run)
    (excluded : ∀ entry ∈ R.steps, ¬ M.PieceIsThirtyThreeB entry.1 entry.2 ∧
      ¬ M.PieceIsFour entry.1 entry.2 ∧ ¬ M.PieceIsFortyFour entry.1 entry.2) :
    ∀ X ∈ M.section14RecordedPieces R.steps, X.IsElementary ∧
      ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour := by
  rintro X member
  change X ∈ R.steps.map (fun entry =>
    (RawIncidence.CutComponent.remainderOf M entry.1).piece entry.2) at member
  obtain ⟨entry, inSteps, rfl⟩ := List.mem_map.mp member
  have forbidden := excluded entry inSteps
  rw [RawIncidence.CutComponent.piece_remainderOf_isElementary_iff M path acyclic regular,
    RawIncidence.CutComponent.piece_remainderOf_isThirtyThreeB_iff M path acyclic regular,
    RawIncidence.CutComponent.piece_remainderOf_isFour_iff M path acyclic regular,
    RawIncidence.CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular]
  exact ⟨R.elementary entry inSteps, forbidden⟩

/-- The original positive-rho physical source yields the actual legal
Definition 8.10 operation tree, including elementary shapes and good count
on every subcase of its copied regular-contact support. -/
theorem section14RegularizedData_physical_good_tree
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    let support : Set (RawIncidence.Definition94Variables d output) :=
      Section14RootSegment.stateCopy root ''
        {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
          ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ (R : output.proposition1217Run) (first second : output.Edge),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      ∀ (links : InitialLinkData output) (layers : LayerData output),
        let tree := RawIncidence.prop122FourTree d output epsilon first second (R.steps.map Prod.snd)
        tree.subCases = 2 ∧ ∀ branch : RawIncidence.OperationTree.Branch tree,
          branch.Legal (RawIncidence.baseState output support) ∧
          (branch.run (RawIncidence.baseState output support)).molecule = output.section14RecordedPieces R.steps ∧
          (∀ X ∈ (branch.run (RawIncidence.baseState output support)).molecule,
            X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
          1 ≤ (RawIncidence.GoodnessContext.mk epsilon
            (branch.run (RawIncidence.baseState output support)).restriction links layers).goodCount
            (branch.run (RawIncidence.baseState output support)).molecule := by
  intro output boundary root original support
  obtain ⟨R, first, second, start, finish, excluded, good⟩ :=
    M.section14RegularizedData_physical_good_count uniqueRoot connected hasAtom noLinks
      reduction presentations contacts positive
  have nonempty : (Finset.univ : Finset output.Atom).Nonempty := by
    obtain ⟨atom⟩ := hasAtom
    exact ⟨atom, Finset.mem_univ _⟩
  have shapes := recorded_shapes
    (Section14RootSegment.incidence_linePathWellFormed root
      boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic)
    (Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic)
    (M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks) R excluded
  refine ⟨R, first, second, start, finish, ?_⟩
  intro links layers tree
  obtain ⟨cases, branches⟩ := output.section14_recorded_split_operation R start finish nonempty
    epsilon support first second links layers (good links layers)
  refine ⟨cases, fun branch => ?_⟩
  obtain ⟨legal, exactRecord, count⟩ := branches branch
  exact ⟨legal, exactRecord, exactRecord.symm ▸ shapes, count⟩

end
end Boltzmann.Molecule.LabeledMolecule
