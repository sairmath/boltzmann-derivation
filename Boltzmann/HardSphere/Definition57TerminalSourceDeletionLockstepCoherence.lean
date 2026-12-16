module

public import Boltzmann.HardSphere.Definition57DisjointUnionTerminalReconstruction

/-!
# Lockstep terminal source-deletion coherence

The legacy combined deletion and its terminal target isomorphism are separate
dependent recursions.  Comparing those recursions after construction leads to
incompatible indexed equality motives.  This module instead constructs a
parallel certificate whose exact deletion result, canonical-terminal target
isomorphism, and pointwise raw edge and line laws share one dependent result.

The bridge back to the legacy target is deliberately only an ambient target
isomorphism through the canonical terminal union.  This module asserts no
equality between the lockstep and legacy results or deletion sequences, no
deletion-map naturality across that bridge, and no inhabitant of the
pre-existing legacy source-deletion coherence propositions
`Definition57LeftTerminalSummandSourceDeletionCoherence` and
`Definition57RightTerminalSummandSourceDeletionCoherence`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletion

/-! ## One-step right-summand line laws -/

/-- A line in the deleted right source summand is carried by the original
one-step deletion and placed in the left side of the explicitly swapped
target. -/
@[simp]
theorem disjointUnionInrToSwappedTarget_lineEquiv_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (left : MoleculeData) (leftWellFormed : left.WellFormed)
    (boundsEq : left.layers.bounds = source.layers.bounds)
    (line : source.incidence.Line) :
    (deletion.disjointUnionInrToSwappedTarget left leftWellFormed boundsEq
      ).lineEquiv
        (RawIncidence.inrLine left.incidence source.incidence line) =
      RawIncidence.inlLine target.incidence left.incidence
        (deletion.lineEquiv line) := by
  change deletion.disjointUnionInlLineEquiv left
      ((RawIncidence.disjointUnionCommLineEquiv source.incidence
        left.incidence).symm
          (RawIncidence.inrLine left.incidence source.incidence line)) = _
  have exchangeLine :
      (RawIncidence.disjointUnionCommLineEquiv source.incidence
        left.incidence).symm
          (RawIncidence.inrLine left.incidence source.incidence line) =
        RawIncidence.inlLine source.incidence left.incidence line := by
    apply (RawIncidence.disjointUnionCommLineEquiv source.incidence
      left.incidence).injective
    rw [Equiv.apply_symm_apply,
      RawIncidence.disjointUnionCommLineEquiv_inl]
  rw [exchangeLine, disjointUnionInlLineEquiv_inl]

/-- A line in the unchanged left source summand is only moved to the right
side of the explicitly swapped target. -/
@[simp]
theorem disjointUnionInrToSwappedTarget_lineEquiv_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (left : MoleculeData) (leftWellFormed : left.WellFormed)
    (boundsEq : left.layers.bounds = source.layers.bounds)
    (line : left.incidence.Line) :
    (deletion.disjointUnionInrToSwappedTarget left leftWellFormed boundsEq
      ).lineEquiv
        (RawIncidence.inlLine left.incidence source.incidence line) =
      RawIncidence.inrLine target.incidence left.incidence line := by
  change deletion.disjointUnionInlLineEquiv left
      ((RawIncidence.disjointUnionCommLineEquiv source.incidence
        left.incidence).symm
          (RawIncidence.inlLine left.incidence source.incidence line)) = _
  have exchangeLine :
      (RawIncidence.disjointUnionCommLineEquiv source.incidence
        left.incidence).symm
          (RawIncidence.inlLine left.incidence source.incidence line) =
        RawIncidence.inrLine source.incidence left.incidence line := by
    apply (RawIncidence.disjointUnionCommLineEquiv source.incidence
      left.incidence).injective
    rw [Equiv.apply_symm_apply,
      RawIncidence.disjointUnionCommLineEquiv_inr]
  rw [exchangeLine, disjointUnionInlLineEquiv_inr]

end ODeletion

namespace AllODeletion

open Boltzmann.HardSphere

/-! ## Private exact fixed-right recursion -/

/-- Internal package for a complete deletion lifted through a fixed right
C-molecule.  Its literal target and four raw computation laws are constructed
together. -/
private structure FixedRightLift
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (right : MoleculeData) (rightWellFormed : right.WellFormed)
    (rightC : right.IsCMolecule)
    (boundsEq : source.layers.bounds = right.layers.bounds) where
  lifted : AllODeletion
    (MoleculeData.disjointUnionData source right boundsEq)
    (MoleculeData.disjointUnionData target right
      (deletion.bounds_eq.symm.trans boundsEq))
  edgeMap_inl : ∀ edge : source.incidence.Edge,
    definition57AllODeletionEdgeMap lifted
        (RawIncidence.inlEdge source.incidence right.incidence edge) =
      RawIncidence.inlEdge target.incidence right.incidence
        (definition57AllODeletionEdgeMap deletion edge)
  edgeMap_inr : ∀ edge : right.incidence.Edge,
    definition57AllODeletionEdgeMap lifted
        (RawIncidence.inrEdge source.incidence right.incidence edge) =
      RawIncidence.inrEdge target.incidence right.incidence edge
  lineMap_inl : ∀ line : source.incidence.Line,
    lifted.lineEquiv
        (RawIncidence.inlLine source.incidence right.incidence line) =
      RawIncidence.inlLine target.incidence right.incidence
        (deletion.lineEquiv line)
  lineMap_inr : ∀ line : right.incidence.Line,
    lifted.lineEquiv
        (RawIncidence.inrLine source.incidence right.incidence line) =
      RawIncidence.inrLine target.incidence right.incidence line

/-- Internal recursion producing the fixed-right deletion and its raw laws in
lockstep. -/
private def fixedRightLift
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (right : MoleculeData) (rightWellFormed : right.WellFormed)
    (rightC : right.IsCMolecule)
    (boundsEq : source.layers.bounds = right.layers.bounds) :
    FixedRightLift deletion right rightWellFormed rightC boundsEq := by
  induction deletion with
  | done data wellFormed isCMolecule =>
      refine {
        lifted := .done _
          (MoleculeData.disjointUnionData_wellFormed data right boundsEq
            wellFormed rightWellFormed)
          (MoleculeData.disjointUnionData_isCMolecule data right boundsEq
            isCMolecule rightC)
        edgeMap_inl := ?_
        edgeMap_inr := ?_
        lineMap_inl := ?_
        lineMap_inr := ?_ }
      · intro edge
        rfl
      · intro edge
        rfl
      · intro line
        rfl
      · intro line
        rfl
  | @step source middle target first rest ih =>
      let firstLift := first.disjointUnionInl right rightWellFormed boundsEq
      let recursive := ih (first.bounds_eq.symm.trans boundsEq)
      refine {
        lifted := .step firstLift recursive.lifted
        edgeMap_inl := ?_
        edgeMap_inr := ?_
        lineMap_inl := ?_
        lineMap_inr := ?_ }
      · intro edge
        dsimp only [MoleculeData.disjointUnionData]
        change definition57AllODeletionEdgeMap recursive.lifted
            (first.disjointUnionInlEdgeMap right
              (RawIncidence.inlEdge source.incidence right.incidence edge)) =
          RawIncidence.inlEdge target.incidence right.incidence
            (definition57AllODeletionEdgeMap rest (first.edgeMap edge))
        rw [ODeletion.disjointUnionInlEdgeMap_inl,
          recursive.edgeMap_inl]
      · intro edge
        dsimp only [MoleculeData.disjointUnionData]
        change definition57AllODeletionEdgeMap recursive.lifted
            (first.disjointUnionInlEdgeMap right
              (RawIncidence.inrEdge source.incidence right.incidence edge)) =
          RawIncidence.inrEdge target.incidence right.incidence edge
        rw [ODeletion.disjointUnionInlEdgeMap_inr,
          recursive.edgeMap_inr]
      · intro line
        dsimp only [MoleculeData.disjointUnionData]
        change recursive.lifted.lineEquiv
            (first.disjointUnionInlLineEquiv right
              (RawIncidence.inlLine source.incidence right.incidence line)) =
          RawIncidence.inlLine target.incidence right.incidence
            (rest.lineEquiv (first.lineEquiv line))
        rw [ODeletion.disjointUnionInlLineEquiv_inl,
          recursive.lineMap_inl]
      · intro line
        dsimp only [MoleculeData.disjointUnionData]
        change recursive.lifted.lineEquiv
            (first.disjointUnionInlLineEquiv right
              (RawIncidence.inrLine source.incidence right.incidence line)) =
          RawIncidence.inrLine target.incidence right.incidence line
        rw [ODeletion.disjointUnionInlLineEquiv_inr,
          recursive.lineMap_inr]

/-! ## Public terminal lockstep bundle -/

/-- One dependent terminal certificate containing an exact combined deletion
result, the canonical-terminal target isomorphism, and pointwise raw edge and
line laws for both source summands.  All laws mention the same `result` field.
-/
structure DisjointUnionToCMoleculeLockstep
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds) where
  result : AllODeletedCMolecule
    (MoleculeData.disjointUnionData leftSource rightSource boundsEq)
  targetIso : MoleculeDataIso
    (MoleculeData.disjointUnionData leftTarget rightTarget
      (terminalDisjointBoundsEq leftDeletion rightDeletion boundsEq))
    result.target
  edgeMap_inl : ∀ edge : leftSource.incidence.Edge,
    targetIso.incidenceIso.edgeEquiv
        (RawIncidence.inlEdge leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionEdgeMap leftDeletion edge)) =
      definition57AllODeletionEdgeMap result.deletion
        (RawIncidence.inlEdge leftSource.incidence rightSource.incidence edge)
  edgeMap_inr : ∀ edge : rightSource.incidence.Edge,
    targetIso.incidenceIso.edgeEquiv
        (RawIncidence.inrEdge leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionEdgeMap rightDeletion edge)) =
      definition57AllODeletionEdgeMap result.deletion
        (RawIncidence.inrEdge leftSource.incidence rightSource.incidence edge)
  lineMap_inl : ∀ line : leftSource.incidence.Line,
    targetIso.incidenceIso.lineEquiv
        (RawIncidence.inlLine leftTarget.incidence rightTarget.incidence
          (leftDeletion.lineEquiv line)) =
      result.deletion.lineEquiv
        (RawIncidence.inlLine leftSource.incidence rightSource.incidence line)
  lineMap_inr : ∀ line : rightSource.incidence.Line,
    targetIso.incidenceIso.lineEquiv
        (RawIncidence.inrLine leftTarget.incidence rightTarget.incidence
          (rightDeletion.lineEquiv line)) =
      result.deletion.lineEquiv
        (RawIncidence.inrLine leftSource.incidence rightSource.incidence line)

/-- Direct two-phase construction of the terminal lockstep certificate.  Left
steps retain summand order.  At the terminal left case, a genuine first right
step performs the explicit one-step swap and the remaining right tail is
lifted through the fixed terminal left C-molecule. -/
def disjointUnionToCMoleculeLockstep
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds) :
    DisjointUnionToCMoleculeLockstep leftDeletion rightDeletion boundsEq := by
  induction leftDeletion with
  | done left leftWellFormed leftC =>
      cases rightDeletion with
      | done _ rightWellFormed rightC =>
          refine {
            result := ⟨_, .done _
              (MoleculeData.disjointUnionData_wellFormed left rightSource
                boundsEq leftWellFormed rightWellFormed)
              (MoleculeData.disjointUnionData_isCMolecule left rightSource
                boundsEq leftC rightC)⟩
            targetIso := MoleculeDataIso.refl _
            edgeMap_inl := ?_
            edgeMap_inr := ?_
            lineMap_inl := ?_
            lineMap_inr := ?_ }
          · intro edge
            rfl
          · intro edge
            rfl
          · intro line
            rfl
          · intro line
            rfl
      | @step _ middle _ first rest =>
          let firstLift := first.disjointUnionInrToSwappedTarget left
            leftWellFormed boundsEq
          let recursive := fixedRightLift rest left leftWellFormed leftC
            (first.bounds_eq.symm.trans boundsEq.symm)
          let result : AllODeletedCMolecule
              (MoleculeData.disjointUnionData left rightSource boundsEq) :=
            ⟨_, .step firstLift recursive.lifted⟩
          let targetIso := MoleculeDataIso.disjointUnionComm left rightTarget
            (terminalDisjointBoundsEq
              (.done left leftWellFormed leftC) (.step first rest) boundsEq)
          refine {
            result := result
            targetIso := targetIso
            edgeMap_inl := ?_
            edgeMap_inr := ?_
            lineMap_inl := ?_
            lineMap_inr := ?_ }
          · intro edge
            dsimp only [MoleculeData.disjointUnionData]
            change RawIncidence.disjointUnionCommEdgeEquiv
                left.incidence rightTarget.incidence
                (RawIncidence.inlEdge left.incidence rightTarget.incidence
                  edge) =
              definition57AllODeletionEdgeMap recursive.lifted
                ((first.disjointUnionInrToSwappedTarget left
                  leftWellFormed boundsEq).edgeMap
                  (RawIncidence.inlEdge left.incidence
                    rightSource.incidence edge))
            rw [RawIncidence.disjointUnionCommEdgeEquiv_inl,
              ODeletion.disjointUnionInrToSwappedTarget_edgeMap_inl,
              recursive.edgeMap_inr]
          · intro edge
            dsimp only [MoleculeData.disjointUnionData]
            change RawIncidence.disjointUnionCommEdgeEquiv
                left.incidence rightTarget.incidence
                (RawIncidence.inrEdge left.incidence rightTarget.incidence
                  (definition57AllODeletionEdgeMap rest
                    (first.edgeMap edge))) =
              definition57AllODeletionEdgeMap recursive.lifted
                ((first.disjointUnionInrToSwappedTarget left
                  leftWellFormed boundsEq).edgeMap
                  (RawIncidence.inrEdge left.incidence
                    rightSource.incidence edge))
            rw [RawIncidence.disjointUnionCommEdgeEquiv_inr,
              ODeletion.disjointUnionInrToSwappedTarget_edgeMap_inr,
              recursive.edgeMap_inl]
          · intro line
            dsimp only [MoleculeData.disjointUnionData]
            change RawIncidence.disjointUnionCommLineEquiv
                left.incidence rightTarget.incidence
                (RawIncidence.inlLine left.incidence rightTarget.incidence
                  line) =
              recursive.lifted.lineEquiv
                ((first.disjointUnionInrToSwappedTarget left
                  leftWellFormed boundsEq).lineEquiv
                  (RawIncidence.inlLine left.incidence
                    rightSource.incidence line))
            rw [RawIncidence.disjointUnionCommLineEquiv_inl,
              ODeletion.disjointUnionInrToSwappedTarget_lineEquiv_inl,
              recursive.lineMap_inr]
          · intro line
            dsimp only [MoleculeData.disjointUnionData]
            change RawIncidence.disjointUnionCommLineEquiv
                left.incidence rightTarget.incidence
                (RawIncidence.inrLine left.incidence rightTarget.incidence
                  (rest.lineEquiv (first.lineEquiv line))) =
              recursive.lifted.lineEquiv
                ((first.disjointUnionInrToSwappedTarget left
                  leftWellFormed boundsEq).lineEquiv
                  (RawIncidence.inrLine left.incidence
                    rightSource.incidence line))
            rw [RawIncidence.disjointUnionCommLineEquiv_inr,
              ODeletion.disjointUnionInrToSwappedTarget_lineEquiv_inr,
              recursive.lineMap_inl]
  | @step left middle target first rest ih =>
      let firstLift := first.disjointUnionInl rightSource
        rightDeletion.source_wellFormed boundsEq
      let recursive := ih (first.bounds_eq.symm.trans boundsEq)
      let result : AllODeletedCMolecule
          (MoleculeData.disjointUnionData left rightSource boundsEq) :=
        ⟨recursive.result.target, .step firstLift recursive.result.deletion⟩
      refine {
        result := result
        targetIso := recursive.targetIso
        edgeMap_inl := ?_
        edgeMap_inr := ?_
        lineMap_inl := ?_
        lineMap_inr := ?_ }
      · intro edge
        dsimp only [MoleculeData.disjointUnionData]
        change recursive.targetIso.incidenceIso.edgeEquiv
            (RawIncidence.inlEdge target.incidence rightTarget.incidence
              (definition57AllODeletionEdgeMap rest (first.edgeMap edge))) =
          definition57AllODeletionEdgeMap recursive.result.deletion
            (first.disjointUnionInlEdgeMap rightSource
              (RawIncidence.inlEdge left.incidence
                rightSource.incidence edge))
        rw [ODeletion.disjointUnionInlEdgeMap_inl,
          recursive.edgeMap_inl]
      · intro edge
        dsimp only [MoleculeData.disjointUnionData]
        change recursive.targetIso.incidenceIso.edgeEquiv
            (RawIncidence.inrEdge target.incidence rightTarget.incidence
              (definition57AllODeletionEdgeMap rightDeletion edge)) =
          definition57AllODeletionEdgeMap recursive.result.deletion
            (first.disjointUnionInlEdgeMap rightSource
              (RawIncidence.inrEdge left.incidence
                rightSource.incidence edge))
        rw [ODeletion.disjointUnionInlEdgeMap_inr,
          recursive.edgeMap_inr]
      · intro line
        dsimp only [MoleculeData.disjointUnionData]
        change recursive.targetIso.incidenceIso.lineEquiv
            (RawIncidence.inlLine target.incidence rightTarget.incidence
              (rest.lineEquiv (first.lineEquiv line))) =
          recursive.result.deletion.lineEquiv
            (first.disjointUnionInlLineEquiv rightSource
              (RawIncidence.inlLine left.incidence
                rightSource.incidence line))
        rw [ODeletion.disjointUnionInlLineEquiv_inl,
          recursive.lineMap_inl]
      · intro line
        dsimp only [MoleculeData.disjointUnionData]
        change recursive.targetIso.incidenceIso.lineEquiv
            (RawIncidence.inrLine target.incidence rightTarget.incidence
              (rightDeletion.lineEquiv line)) =
          recursive.result.deletion.lineEquiv
            (first.disjointUnionInlLineEquiv rightSource
              (RawIncidence.inrLine left.incidence
                rightSource.incidence line))
        rw [ODeletion.disjointUnionInlLineEquiv_inr,
          recursive.lineMap_inr]

/-! ## The deliberately weak bridge to the legacy target -/

/-- Compare only the two selected target presentations through their shared
canonical terminal union.  No compatibility with either deletion map is part
of this ambient isomorphism. -/
def DisjointUnionToCMoleculeLockstep.legacyTargetIso
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    {leftDeletion : AllODeletion leftSource leftTarget}
    {rightDeletion : AllODeletion rightSource rightTarget}
    {boundsEq : leftSource.layers.bounds = rightSource.layers.bounds}
    (lockstep : DisjointUnionToCMoleculeLockstep leftDeletion rightDeletion
      boundsEq) :
    MoleculeDataIso lockstep.result.target
      (disjointUnionToCMolecule leftDeletion rightDeletion boundsEq).target := by
  let legacyTargetIso := disjointUnionToCMoleculeTargetIso leftDeletion
    rightDeletion boundsEq
  exact lockstep.targetIso.symm.trans legacyTargetIso

end AllODeletion

end


end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Exact cluster images for the lockstep result -/

/-- The left injected source cluster has the exact image under the deletion
and target isomorphism stored in one lockstep certificate. -/
theorem definition57DisjointUnionLockstepTargetCluster_inl
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    {leftDeletion : AllODeletion leftSource leftTarget}
    {rightDeletion : AllODeletion rightSource rightTarget}
    {boundsEq : leftSource.layers.bounds = rightSource.layers.bounds}
    (lockstep : AllODeletion.DisjointUnionToCMoleculeLockstep leftDeletion
      rightDeletion boundsEq)
    (cluster : leftSource.incidence.DeletedCluster) :
    lockstep.targetIso.incidenceIso.deletedClusterEquiv
        (RawIncidence.disjointUnionDeletedClusterInl
          leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionCluster leftDeletion cluster)) =
      definition57AllODeletionCluster lockstep.result.deletion
        (RawIncidence.disjointUnionDeletedClusterInl
          leftSource.incidence rightSource.incidence cluster) := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  have leftClusterMap :
      definition57AllODeletionCluster leftDeletion
          (leftSource.incidence.deletedClusterOfEdge edge) =
        leftTarget.incidence.deletedClusterOfEdge
          (definition57AllODeletionEdgeMap leftDeletion edge) := by
    simpa only [definition57AllODeletionCluster] using
      (definition57AllODeletion_deletedClusterOfEdge_map leftDeletion
        edge).symm
  have result :
      lockstep.targetIso.incidenceIso.deletedClusterEquiv
          (RawIncidence.disjointUnionDeletedClusterInl
            leftTarget.incidence rightTarget.incidence
            (definition57AllODeletionCluster leftDeletion
              (leftSource.incidence.deletedClusterOfEdge edge))) =
        definition57AllODeletionCluster lockstep.result.deletion
          (RawIncidence.disjointUnionDeletedClusterInl
            leftSource.incidence rightSource.incidence
            (leftSource.incidence.deletedClusterOfEdge edge)) := by
    calc
      _ = lockstep.targetIso.incidenceIso.deletedClusterEquiv
          (RawIncidence.disjointUnionDeletedClusterInl
            leftTarget.incidence rightTarget.incidence
            (leftTarget.incidence.deletedClusterOfEdge
              (definition57AllODeletionEdgeMap leftDeletion edge))) := by
          exact congrArg lockstep.targetIso.incidenceIso.deletedClusterEquiv
            (congrArg
              (RawIncidence.disjointUnionDeletedClusterInl
                leftTarget.incidence rightTarget.incidence)
              leftClusterMap)
      _ = lockstep.result.target.incidence.deletedClusterOfEdge
          (lockstep.targetIso.incidenceIso.edgeEquiv
            (RawIncidence.inlEdge leftTarget.incidence
              rightTarget.incidence
              (definition57AllODeletionEdgeMap leftDeletion edge))) :=
          lockstep.targetIso.incidenceIso.deletedClusterEquiv_clusterOfEdge _
      _ = lockstep.result.target.incidence.deletedClusterOfEdge
          (definition57AllODeletionEdgeMap lockstep.result.deletion
            (RawIncidence.inlEdge leftSource.incidence
              rightSource.incidence edge)) := by
          exact congrArg
            lockstep.result.target.incidence.deletedClusterOfEdge
            (lockstep.edgeMap_inl edge)
      _ = definition57AllODeletionCluster lockstep.result.deletion
          ((MoleculeData.disjointUnionData leftSource rightSource boundsEq
            ).incidence.deletedClusterOfEdge
            (RawIncidence.inlEdge leftSource.incidence
              rightSource.incidence edge)) := by
          simpa only [definition57AllODeletionCluster] using
            (definition57AllODeletion_deletedClusterOfEdge_map
              lockstep.result.deletion
              (RawIncidence.inlEdge leftSource.incidence
                rightSource.incidence edge))
      _ = _ := by
          exact congrArg
            (definition57AllODeletionCluster lockstep.result.deletion)
            (RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge
              leftSource.incidence rightSource.incidence edge).symm
  simpa only [RawIncidence.deletedClusterOfEdge] using result

/-- Right injected source-cluster counterpart of
`definition57DisjointUnionLockstepTargetCluster_inl`. -/
theorem definition57DisjointUnionLockstepTargetCluster_inr
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    {leftDeletion : AllODeletion leftSource leftTarget}
    {rightDeletion : AllODeletion rightSource rightTarget}
    {boundsEq : leftSource.layers.bounds = rightSource.layers.bounds}
    (lockstep : AllODeletion.DisjointUnionToCMoleculeLockstep leftDeletion
      rightDeletion boundsEq)
    (cluster : rightSource.incidence.DeletedCluster) :
    lockstep.targetIso.incidenceIso.deletedClusterEquiv
        (RawIncidence.disjointUnionDeletedClusterInr
          leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionCluster rightDeletion cluster)) =
      definition57AllODeletionCluster lockstep.result.deletion
        (RawIncidence.disjointUnionDeletedClusterInr
          leftSource.incidence rightSource.incidence cluster) := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  have rightClusterMap :
      definition57AllODeletionCluster rightDeletion
          (rightSource.incidence.deletedClusterOfEdge edge) =
        rightTarget.incidence.deletedClusterOfEdge
          (definition57AllODeletionEdgeMap rightDeletion edge) := by
    simpa only [definition57AllODeletionCluster] using
      (definition57AllODeletion_deletedClusterOfEdge_map rightDeletion
        edge).symm
  have result :
      lockstep.targetIso.incidenceIso.deletedClusterEquiv
          (RawIncidence.disjointUnionDeletedClusterInr
            leftTarget.incidence rightTarget.incidence
            (definition57AllODeletionCluster rightDeletion
              (rightSource.incidence.deletedClusterOfEdge edge))) =
        definition57AllODeletionCluster lockstep.result.deletion
          (RawIncidence.disjointUnionDeletedClusterInr
            leftSource.incidence rightSource.incidence
            (rightSource.incidence.deletedClusterOfEdge edge)) := by
    calc
      _ = lockstep.targetIso.incidenceIso.deletedClusterEquiv
          (RawIncidence.disjointUnionDeletedClusterInr
            leftTarget.incidence rightTarget.incidence
            (rightTarget.incidence.deletedClusterOfEdge
              (definition57AllODeletionEdgeMap rightDeletion edge))) := by
          exact congrArg lockstep.targetIso.incidenceIso.deletedClusterEquiv
            (congrArg
              (RawIncidence.disjointUnionDeletedClusterInr
                leftTarget.incidence rightTarget.incidence)
              rightClusterMap)
      _ = lockstep.result.target.incidence.deletedClusterOfEdge
          (lockstep.targetIso.incidenceIso.edgeEquiv
            (RawIncidence.inrEdge leftTarget.incidence
              rightTarget.incidence
              (definition57AllODeletionEdgeMap rightDeletion edge))) :=
          lockstep.targetIso.incidenceIso.deletedClusterEquiv_clusterOfEdge _
      _ = lockstep.result.target.incidence.deletedClusterOfEdge
          (definition57AllODeletionEdgeMap lockstep.result.deletion
            (RawIncidence.inrEdge leftSource.incidence
              rightSource.incidence edge)) := by
          exact congrArg
            lockstep.result.target.incidence.deletedClusterOfEdge
            (lockstep.edgeMap_inr edge)
      _ = definition57AllODeletionCluster lockstep.result.deletion
          ((MoleculeData.disjointUnionData leftSource rightSource boundsEq
            ).incidence.deletedClusterOfEdge
            (RawIncidence.inrEdge leftSource.incidence
              rightSource.incidence edge)) := by
          simpa only [definition57AllODeletionCluster] using
            (definition57AllODeletion_deletedClusterOfEdge_map
              lockstep.result.deletion
              (RawIncidence.inrEdge leftSource.incidence
                rightSource.incidence edge))
      _ = _ := by
          exact congrArg
            (definition57AllODeletionCluster lockstep.result.deletion)
            (RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge
              leftSource.incidence rightSource.incidence edge).symm
  simpa only [RawIncidence.deletedClusterOfEdge] using result

/-! ## Selected-cluster lockstep coherence -/

/-- Exact source-to-terminal obligations for one selected left source cluster,
stated only for the parallel lockstep result.  This is intentionally distinct
from the pre-existing legacy left source-deletion coherence proposition. -/
structure Definition57LeftTerminalSummandSourceDeletionLockstepCoherence
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    {leftDeletion : AllODeletion leftSource leftTarget}
    {rightDeletion : AllODeletion rightSource rightTarget}
    {boundsEq : leftSource.layers.bounds = rightSource.layers.bounds}
    (lockstep : AllODeletion.DisjointUnionToCMoleculeLockstep leftDeletion
      rightDeletion boundsEq)
    (sourceCluster : leftSource.incidence.DeletedCluster) : Prop where
  recursiveTargetCluster_eq :
    lockstep.targetIso.incidenceIso.deletedClusterEquiv
        (RawIncidence.disjointUnionDeletedClusterInl
          leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionCluster leftDeletion sourceCluster)) =
      definition57AllODeletionCluster lockstep.result.deletion
        (RawIncidence.disjointUnionDeletedClusterInl
          leftSource.incidence rightSource.incidence sourceCluster)
  edgeMap_eq : ∀ edge :
      Definition57DeletedTargetClusterEdge leftSource sourceCluster,
    lockstep.targetIso.incidenceIso.edgeEquiv
        (RawIncidence.inlEdge leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionEdgeMap leftDeletion edge.1)) =
      definition57AllODeletionEdgeMap lockstep.result.deletion
        (RawIncidence.inlEdge leftSource.incidence rightSource.incidence edge.1)
  lineMap_eq : ∀ line : Definition57DeletedTargetClusterLine leftSource
      leftDeletion.source_wellFormed sourceCluster,
    lockstep.targetIso.incidenceIso.lineEquiv
        (RawIncidence.inlLine leftTarget.incidence rightTarget.incidence
          (leftDeletion.lineEquiv line.1)) =
      lockstep.result.deletion.lineEquiv
        (RawIncidence.inlLine leftSource.incidence rightSource.incidence line.1)

/-- Exact right selected-cluster counterpart, again scoped only to the
parallel lockstep result. -/
structure Definition57RightTerminalSummandSourceDeletionLockstepCoherence
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    {leftDeletion : AllODeletion leftSource leftTarget}
    {rightDeletion : AllODeletion rightSource rightTarget}
    {boundsEq : leftSource.layers.bounds = rightSource.layers.bounds}
    (lockstep : AllODeletion.DisjointUnionToCMoleculeLockstep leftDeletion
      rightDeletion boundsEq)
    (sourceCluster : rightSource.incidence.DeletedCluster) : Prop where
  recursiveTargetCluster_eq :
    lockstep.targetIso.incidenceIso.deletedClusterEquiv
        (RawIncidence.disjointUnionDeletedClusterInr
          leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionCluster rightDeletion sourceCluster)) =
      definition57AllODeletionCluster lockstep.result.deletion
        (RawIncidence.disjointUnionDeletedClusterInr
          leftSource.incidence rightSource.incidence sourceCluster)
  edgeMap_eq : ∀ edge :
      Definition57DeletedTargetClusterEdge rightSource sourceCluster,
    lockstep.targetIso.incidenceIso.edgeEquiv
        (RawIncidence.inrEdge leftTarget.incidence rightTarget.incidence
          (definition57AllODeletionEdgeMap rightDeletion edge.1)) =
      definition57AllODeletionEdgeMap lockstep.result.deletion
        (RawIncidence.inrEdge leftSource.incidence rightSource.incidence edge.1)
  lineMap_eq : ∀ line : Definition57DeletedTargetClusterLine rightSource
      rightDeletion.source_wellFormed sourceCluster,
    lockstep.targetIso.incidenceIso.lineEquiv
        (RawIncidence.inrLine leftTarget.incidence rightTarget.incidence
          (rightDeletion.lineEquiv line.1)) =
      lockstep.result.deletion.lineEquiv
        (RawIncidence.inrLine leftSource.incidence rightSource.incidence line.1)

end


end Boltzmann.HardSphere

namespace Boltzmann.Molecule.AllODeletion.DisjointUnionToCMoleculeLockstep

open Boltzmann.HardSphere

noncomputable section

/-! ## Selected-cluster methods on the lockstep bundle -/

/-- Specialize the universal lockstep laws without changing the selected
left-cluster carriers. -/
theorem leftSourceDeletionCoherence
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    {leftDeletion : AllODeletion leftSource leftTarget}
    {rightDeletion : AllODeletion rightSource rightTarget}
    {boundsEq : leftSource.layers.bounds = rightSource.layers.bounds}
    (lockstep : DisjointUnionToCMoleculeLockstep leftDeletion rightDeletion
      boundsEq)
    (sourceCluster : leftSource.incidence.DeletedCluster) :
    Definition57LeftTerminalSummandSourceDeletionLockstepCoherence lockstep
      sourceCluster where
  recursiveTargetCluster_eq :=
    definition57DisjointUnionLockstepTargetCluster_inl lockstep sourceCluster
  edgeMap_eq edge := lockstep.edgeMap_inl edge.1
  lineMap_eq line := lockstep.lineMap_inl line.1

/-- Specialize the universal lockstep laws without changing the selected
right-cluster carriers. -/
theorem rightSourceDeletionCoherence
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    {leftDeletion : AllODeletion leftSource leftTarget}
    {rightDeletion : AllODeletion rightSource rightTarget}
    {boundsEq : leftSource.layers.bounds = rightSource.layers.bounds}
    (lockstep : DisjointUnionToCMoleculeLockstep leftDeletion rightDeletion
      boundsEq)
    (sourceCluster : rightSource.incidence.DeletedCluster) :
    Definition57RightTerminalSummandSourceDeletionLockstepCoherence lockstep
      sourceCluster where
  recursiveTargetCluster_eq :=
    definition57DisjointUnionLockstepTargetCluster_inr lockstep sourceCluster
  edgeMap_eq edge := lockstep.edgeMap_inr edge.1
  lineMap_eq line := lockstep.lineMap_inr line.1

end

end Boltzmann.Molecule.AllODeletion.DisjointUnionToCMoleculeLockstep
