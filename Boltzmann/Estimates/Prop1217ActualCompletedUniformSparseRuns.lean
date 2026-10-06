module

public import Boltzmann.Estimates.Prop1217ActualCompletedUniformExceptionRuns
public import Boltzmann.Estimates.Prop1217ActualSameBranchSparseBudget

/-!
# Sparse charges and completed uniform Runs on one actual final branch

Choose the actual completed uniform exception tree once. On each SAME
final output, consume its real Sound proof, charge survival and retained
good-position callback with the original initial sparse witness cell.
The original physical source intersections, selected-layer Choice1/3
Runs, NEW bad indices and completed-layer Gamma coefficient are retained.

No additional refinement tree or final sparse-count budget is supplied.
The large initial good count and small raw union both reach this final
corrected-good count, and its own ordinary good count plus the SAME gain
ends, through the already proved same-branch consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The actual completed uniform producer and the actual initial sparse
cell share one tree, final molecule, restriction and NEW exception count. -/
theorem q1217_actual_completed_uniform_sparse_runs
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    (forest : ∀ layer, N.data.ExactLayerClusterGraphIsForest N.wellFormed layer)
    (A : Finset N.data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen N.data.incidence.Parent a c →
      Relation.TransGen N.data.incidence.Parent c b → c ∈ A)
    (ownedLayers : ∀ a ∈ A, ∃ layer : AtomLayer M.data.layers.bounds, layer ∈ chosen ∧
      N.data.layers.atomLayer a = AtomLayer.cast trace.bounds_eq layer)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (lowest : N.data.layers.bounds.ellLo = 1)
    (highest : N.data.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let reader := q1217ActualOutputState N.data N.wellFormed A true d
    ∀ (S : Set (Definition94Variables d N.data.incidence))
      (_constant : N.data.incidence.SegmentConstant S)
      (R : Set (Definition94Variables d F.incidence)) (_initialSource : S ⊆ reader ⁻¹' R)
      (_measurable : MeasurableSet R) (gain : InitialGainSet F)
      (_phase : ∀ z ∈ R, ∀ e f, F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence R)
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, R, F.links, F.layers⟩
    ∀ (_links : ∀ p q : F.incidence.Port,
        nativeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
          LinksEdges ctx.links (F.incidence.portEdge p) (F.incidence.portEdge q))
      (_layers : ∀ n : F.incidence.Atom, nativeD.layer n = (ctx.layers.atomLayer n).val)
      (_shapes : ∀ sa ∈ T.steps,
        F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
        F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting nativeD T k).numCases)
      (point : Definition73AllEdgeRealAssociatedVariables d F.incidence)
      (_pointMember : point ∈ R)
      (_sparseCell : ∀ z ∈ R, (q1217ActualSparseWitnessSplitting nativeD T k).Part index z),
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        let output := branch.run ⟨q1217TallyComponents T, R⟩
        let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
        let bad : Finset (Fin output.molecule.length) := q1217FinalBadIndices F gain outputCtx output.molecule
        let support := S ∩ reader ⁻¹' output.restriction
        let finalCorrected := (q1217ActualRefinementGoodPositions gain ctx output).card
        let initialCharge := (q1217ActualRefinementChargedPositions gain ctx
          ⟨q1217TallyComponents T, R⟩).card
        let rawUnion := T.steps.countP (fun sa => decide
          (F.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217PhysicalStateData nativeD point) T) ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
        output.molecule.Sound ∧ output.restriction ⊆ R ∧ MeasurableSet output.restriction ∧
        (∀ Y : F.incidence.CutComponent, Y ∈ output.molecule → Y.IsElementary) ∧
        GoodnessContext.fourCount output.molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx output).card ∧
        support ⊆ S ∧ reader '' support ⊆ output.restriction ∧ reader '' support ⊆ R ∧
        (∃ position : ℕ → ℕ, StrictMono position ∧ ∀ (j : ℕ) (Y : F.incidence.CutComponent),
          (q1217TallyComponents T)[j]? = some Y →
          InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
            ∃ Z : F.incidence.CutComponent, output.molecule[position j]? = some Z ∧
              InitialGainGoodness.Component.IsGood gain outputCtx
                (output.molecule.take (position j)) Z) ∧
        ctx.goodCount (q1217TallyComponents T) ≤ finalCorrected ∧
        finalCorrected ≤ outputCtx.goodCount output.molecule + gain.ends.card ∧
        ((k ≤ ctx.goodCount (q1217TallyComponents T) ∧ k ≤ finalCorrected ∧
          k ≤ outputCtx.goodCount output.molecule + gain.ends.card) ∨
          (rawUnion ≤ initialCharge ∧ rawUnion ≤ finalCorrected + bad.card ∧
            rawUnion ≤ outputCtx.goodCount output.molecule + gain.ends.card + bad.card)) ∧
        (support = ∅ ∨ bad.card = 0 ∨
          ∃ layer : AtomLayer M.data.layers.bounds, layer ∈ chosen ∧ ∃ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ pr : N.data.incidence.Atom × N.data.incidence.Atom, pr ∈ family → pr.1 ∈ A ∧ pr.2 ∈ A ∧
              N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer ∧
              N.data.layers.atomLayer pr.2 = AtomLayer.cast trace.bounds_eq layer ∧
              N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
              N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
              ∀ z ∈ support, N.data.incidence.definition124IsStronglyDegenerate N.data.layers
                (q1217PhysicalStateData D z) pr.1 pr.2) ∧
            (∀ pr : N.data.incidence.Atom × N.data.incidence.Atom, pr ∈ family → ∀ pr' : N.data.incidence.Atom × N.data.incidence.Atom, pr' ∈ family → pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr')) ∧
            ∃ result : ActualUniformOriginalChoice13Runs N.data
              (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
              D support family parameters.recollisionCap,
              upsilon d ^ (2 : ℕ) /
                (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) *
                  (bad.card : ℝ) ≤
                max (upsilon d / 2 * (result.selected.card : ℝ))
                  (proposition1217Gain d
                    ((GoodnessContext.mk D.eps support N.data.links N.data.layers :
                      GoodnessContext d N.data.incidence).goodCount (result.three.steps.map
                        (fun sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom =>
                          (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)))
                    result.three.fourCount)) := by
  intro F nativeD reader S constant R initialSource measurable gain phase monotone T whole ctx
    links layers shapes k index point pointMember sparseCell
  obtain ⟨tree, cost, certified, branches⟩ :=
    q1217_actual_completed_uniform_exception_runs M N member chosen trace completed regular full
      noTwo forest A convex ownedLayers D L lowest highest S constant R initialSource
      measurable gain phase monotone T whole
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  refine ⟨tree, cost, certified, ?_⟩
  intro branch output outputCtx bad support finalCorrected initialCharge rawUnion
  obtain ⟨legal, sound, subset, outputMeasurable, elementary, four, charge,
    sourceSubset, imageCell, imageInitial, kept, choices⟩ := branches branch
  obtain ⟨transported, corrected, sparse⟩ :=
    q1217_actual_same_branch_sparse_budget wfF regularF gain nativeD T ctx rfl
      links layers shapes k index point pointMember sparseCell output sound charge kept
  exact ⟨legal, sound, subset, outputMeasurable, elementary, four, charge,
    sourceSubset, imageCell, imageInitial, kept, transported, corrected, sparse, choices⟩

end
end Boltzmann.HardSphere
