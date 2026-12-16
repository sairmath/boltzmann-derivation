module

public import Boltzmann.Estimates.Prop97ActualSomeFinalCellWord
public import Boltzmann.Estimates.Prop97C12CertifiedOutput

/-!
The kept active slot reads the same coarse source, completed tally, sparse
program and selected native branch. Its forced replay has the same cuts as
the final parent replay. Native lower data comes from the original whole
coarse-cell atom and pair exclusions, before any parent lower export.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem active_cutting_cells {incidence : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree incidence V} (branch : tree.Branch),
      tree.IsCuttingSequence → Branch.cells branch = Set.univ
  | .leaf, .leaf, _ => rfl
  | .cut _ _ _, .cut branch, cutting => active_cutting_cells branch cutting
  | .split _ _ _, .split _ _, impossible => False.elim impossible

private theorem active_assembled_point_source
    {M N : LabeledMolecule} (gain : InitialGainSet M.data) {family : Family}
    {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d epsilon)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition94Variables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin splitting.numCases) (branch : (CutStaged.normalize (phases code)).Branch)
    (point : Definition94Variables d N.data.incidence)
    (member : point ∈ (goodnessContext input
      (actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases)
      (actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch)).restriction) :
    ∃ sourceState, splitting.Part code
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) ∧
      point = trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) := by
  obtain ⟨middle, ⟨sourceState, ⟨_support, inCell⟩, middleRead⟩, parentRead⟩ := member
  change stageMap trace input.full sourceState = middle at middleRead
  change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (trace.target_isFull input.full) middle = point at parentRead
  have chartRead : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full) (stageMap trace input.full sourceState) =
      trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full)).apply_symm_apply _
  refine ⟨sourceState, inCell.1.1, ?_⟩
  exact parentRead.symm.trans
    ((congrArg (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full)) middleRead).symm.trans chartRead)

/-- The actual kept active slot has its selected native source on the same
returned Word. The supplied facts identify this slot; they contain no wanted
native lower bound, source or certificate. -/
theorem q97_actual_some_kept_active_native_leaf_source
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    {gain : InitialGainSet M.data} {d : ℕ} {K : LayerSelectionConstants}
    {cTwo cThree cFour cEight : ℝ} {constants : CombinationConstants}
    {facts : q97ActualSomeFinalCellSource parameters M N gain d K cTwo cThree cFour cEight constants}
    {family : Family} {D : M.data.incidence.SplittingData d}
    {input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) family d D.eps} {k : ℕ}
    {TW TE : N.data.incidence.proposition1217Tally}
    (result : q97ActualSomeFinalCellResult facts D input k TW TE) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N facts.trace
      (facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU) (q97ActualFreeSparseSourceData M.data D)
    let oldWord := actualNonweakProfileAssembledWord gain input.full facts.trace splitting
      result.coarse.measurable result.coarse.phases
    ∀ (code : Fin splitting.numCases)
      (branch : (CutStaged.normalize (result.coarse.phases code)).Branch)
      (_produced : q97ActualSomeSparseProducedAtPhase M N gain facts.trace facts.R facts.sel facts.lower
        facts.full facts.lowerLayer D input.presentations input.tau cTwo cThree cFour k
        code (result.coarse.phases code))
      (leaf : Leaf result.word)
      (_sameOld : actualSomeMixedLeafProgramOldLeaf input oldWord D result.weak result.replacements leaf =
        actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
          result.coarse.measurable result.coarse.phases code branch)
      (_kept : result.replacements (actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
        result.coarse.measurable result.coarse.phases code branch) = none),
      Nonempty (C12LeafThirtyThreeBSource input result.word leaf) := by
  intro splitting oldWord code branch produced leaf sameOld kept
  let old := actualNonweakProfileAssembledLeaf gain input.full facts.trace splitting
    result.coarse.measurable result.coarse.phases code branch
  have cutting : result.weak (actualSomeMixedLeafProgramOldLeaf input oldWord D
      result.weak result.replacements leaf) ≠ true := by
    rw [sameOld, result.cuttingActive code produced branch]
    decide
  let other := actualSomeMixedLeafProgramCuttingLeaf input oldWord D
    result.weak result.replacements leaf cutting
  have mixed := actual_some_mixed_leaf_program_cutting_readback input oldWord D
    result.weak result.replacements leaf cutting
  have otherOld : actualLeafReplacementWordOldLeaf input oldWord result.replacements other = old :=
    mixed.1.trans sameOld
  have context : goodnessContext input result.word leaf = goodnessContext input oldWord old := by
    let ctx : Leaf oldWord → GoodnessContext d N.data.incidence := fun x => goodnessContext input oldWord x
    exact mixed.2.2.1.trans ((actual_leaf_replacement_word_context input oldWord result.replacements other).trans
      (congrArg ctx otherOld))
  obtain ⟨_legal, _paid, _context, _card, actual⟩ :=
    actual_leaf_replacement_word_readback input oldWord result.replacements
      result.coarse.legal result.whole other
  have atOther : result.replacements
      (actualLeafReplacementWordOldLeaf input oldWord result.replacements other) = none := by
    rw [otherOld]
    exact kept
  rw [atOther] at actual
  have parentOutput : outputMolecule result.word leaf =
      (branch.run (initialState (d := d) N.data)).molecule := by
    let out : Leaf oldWord → N.data.incidence.CutMolecule := fun x => outputMolecule oldWord x
    exact mixed.2.2.2.1.trans (actual.trans (congrArg out otherOld))
  have finalCells : Branch.cells leaf.2 = Set.univ :=
    active_cutting_cells leaf.2
      (actual_some_mixed_cutting_program_isCuttingSequence input oldWord D
        result.weak result.replacements _ cutting)
  let sourceD := q97ActualFreeSparseSourceData M.data D
  let prefixD := q1218_actual_prefix_splittingData facts.trace sourceD
  let A := facts.R.atomsThinIcc facts.lowerLayer facts.sel.zetaU
  let F := q97ActualNonweakProfileNative N A
  let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true prefixD
  let reader := q1217ActualOutputState N.data N.wellFormed A true d
  let support := q97ActualNonweakProfileSupport N A prefixD input.tau code
  dsimp only [q97ActualSomeSparseProducedAtPhase] at produced
  obtain ⟨_reference, _qualifiedReference, _referencePart, _prefixRun, _tail, complete,
    _prefixStart, _tailStart, _completeStart, _steps, _four, _prefixFour, _prefixShapes, no44,
    _referenceGoodB, _referenceUnionGain, _referenceStaticGain, _certificate, _epsilon, _clocks,
    _referenceLayers, _phases, _portPhases, _referenceLinks, _history, _portHistory, _operation,
    _physicalReaders, wholePart, _pointUnionGain, _phaseBound, execution⟩ := produced
  obtain ⟨execution⟩ := execution
  obtain ⟨_parentLegal, native, nativeLegal, _nativeCells, history, valid, nativeSame, parentSame⟩ :=
    execution.phaseRead branch
  obtain ⟨index, refined, outputSame⟩ := execution.programRead native
  obtain ⟨_refinedLegal, _sound, _subset, _measurable, elementary, _fourCount, _charge,
    _profile, origins⟩ := execution.refinerOutputs index refined
  let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf F.incidence sa.1).piece sa.2
  let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf N.data.incidence
      (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N.data N.wellFormed A true)))).piece
      (sa.2.map (outputAtomEmbedding N.data N.wellFormed A true))
  let molecule := CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ)
  let start := reader '' (goodnessContext input result.word leaf).restriction
  have nativeOutput : (native.forcedBranch.run ⟨molecule, start⟩).molecule =
      (native.run ⟨molecule, support⟩).molecule := by
    rw [Branch.forcedBranch_run, Branch.run_molecule, Branch.run_molecule]
  have inRefined : ∀ sa ∈ history,
      nativePiece sa ∈ (refined.run ⟨q1217TallyComponents complete,
        q97ActualSomeSparseCell N A prefixD support complete k index⟩).molecule := by
    intro sa member
    rw [← outputSame, nativeSame]
    exact List.mem_map.mpr ⟨sa, member, rfl⟩
  have regularF := generalCutOutputData_isRegular N.data N.wellFormed A facts.regular true
  have wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have noFortyFour : ∀ sa ∈ complete.steps, ¬ F.incidence.PieceIsFortyFour sa.1 sa.2 := by
    intro sa recorded bad
    exact (List.countP_eq_zero.mp no44 sa recorded) (decide_eq_true bad)
  have nativeNo44 : ∀ sa ∈ history, ¬ (nativePiece sa).IsFortyFour := by
    intro sa recorded shape
    obtain ⟨m, n, different, atoms, _bond, _degrees⟩ := shape
    have size : 2 ≤ (nativePiece sa).atoms.card := by rw [atoms, Finset.card_pair different]
    obtain ⟨before, inT, equal⟩ := List.mem_map.mp (origins _ (inRefined sa recorded) size)
    have raw : F.incidence.PieceIsFortyFour before.1 before.2 := by
      apply (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
        wfF.linePathWellFormed wfF.parentAcyclic regularF before.1 before.2).mp
      rw [equal]
      exact ⟨m, n, different, atoms, _bond, _degrees⟩
    exact noFortyFour before inT raw
  have fixedNoB : ∀ X ∈ q1217TallyComponents execution.fixedT, ¬ X.IsThirtyThreeB := by
    intro X member shape
    change X ∈ execution.fixedT.steps.map
      (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) at member
    obtain ⟨sa, recorded, equal⟩ := List.mem_map.mp member
    subst X
    have raw := (CutComponent.piece_remainderOf_isThirtyThreeB_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic facts.regular sa.1 sa.2).mp shape
    exact (p1218_lower_finish_noExceptional (execution.fixedShapes sa recorded)).1 raw
  refine ⟨.native
    { freeSet := A
      program := native.forcedProgram
      native := native.forcedBranch
      start := start
      legal := native.forcedBranch_legal molecule support start nativeLegal
      cells := ?_
      restriction := ?_
      thirtyThreeB := ?_
      nativeLower := ?_ }⟩
  · erw [Branch.forcedBranch_cells native, Set.preimage_univ]
    exact finalCells
  · erw [Branch.run_restriction, Branch.forcedBranch_cells native, Set.inter_univ]
    rfl
  · intro i X atX shape
    rw [parentOutput, parentSame] at atX
    have prefixIndex : i < history.length := by
      by_contra notPrefix
      have after : (q1217TallyComponents execution.fixedT)[i - history.length]? = some X := by
        erw [List.getElem?_append_right (l₁ := history.map parentPiece)
          (l₂ := q1217TallyComponents execution.fixedT) (i := i)
          (by simpa only [List.length_map] using Nat.le_of_not_gt notPrefix)] at atX
        simp only [List.length_map] at atX
        exact atX
      exact fixedNoB X (List.mem_of_getElem? after) shape
    have before : (history.map parentPiece)[i]? = some X := by
      erw [List.getElem?_append_left (l₁ := history.map parentPiece)
        (l₂ := q1217TallyComponents execution.fixedT) (i := i)
        (by simpa only [List.length_map] using prefixIndex)] at atX
      exact atX
    rw [List.getElem?_map] at before
    cases atStep : history[i]? with
    | none =>
      rw [atStep] at before
      simp at before
    | some sa =>
      rw [atStep] at before
      have hX : parentPiece sa = X := Option.some.inj before
      subst hX
      have recorded : sa ∈ history := List.mem_of_getElem? atStep
      have nativeShape := q97_actual_native_profile_parent_thirtyThreeB_reflect
        N.data N.wellFormed facts.regular A sa.1 sa.2 (valid sa recorded).1
        (elementary _ (inRefined sa recorded)) (nativeNo44 sa recorded) shape
      refine ⟨nativePiece sa, ?_, nativeShape, rfl⟩
      erw [nativeOutput, nativeSame, List.getElem?_map, atStep]
      rfl
  · intro j Y atY shape state inside
    erw [nativeOutput] at atY
    have member : Y ∈ (refined.run ⟨q1217TallyComponents complete,
        q97ActualSomeSparseCell N A prefixD support complete k index⟩).molecule := by
      rw [← outputSame]
      exact List.mem_of_getElem? atY
    obtain ⟨m, n, different, atoms, _bond, _degrees⟩ := shape.1
    have size : 2 ≤ Y.atoms.card := by rw [atoms, Finset.card_pair different]
    obtain ⟨sa, recorded, equal⟩ := List.mem_map.mp (origins Y member size)
    have raw : F.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
      apply (CutComponent.piece_remainderOf_isThirtyThreeB_iff F.incidence
        wfF.linePathWellFormed wfF.parentAcyclic regularF sa.1 sa.2).mp
      rw [equal]
      exact shape
    have inStart : state ∈ start := by
      erw [Branch.run_restriction, Branch.forcedBranch_cells native, Set.inter_univ] at inside
      exact inside
    obtain ⟨parent, inParent, readerAt⟩ := inStart
    rw [context] at inParent
    obtain ⟨sourceState, part, parentRead⟩ := active_assembled_point_source gain input facts.trace
      splitting result.coarse.measurable result.coarse.phases code branch parent inParent
    have literalState : reader (facts.trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState)) = state :=
      (congrArg reader parentRead).symm.trans readerAt
    obtain ⟨noAtom, noPair⟩ := wholePart
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState)
      part sa recorded raw
    change (∀ a ∈ sa.2, ¬ F.incidence.definition1216WeaklyDegenerateAtom
      (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD
        (reader (facts.trace.stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState)))) complete) a) at noAtom
    change (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ F.incidence.definition1216WeaklyDegeneratePair
      (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD
        (reader (facts.trace.stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState)))) complete) a b) at noPair
    rw [literalState] at noAtom noPair
    let pointD := q1217_actual_tally_splittingData (q1217PhysicalStateData freeD state) complete
    have zero : F.incidence.definition1216WeakDegeneracyCount pointD sa.2 = 0 :=
      q97_actual_profile_weak_count_eq_zero pointD sa.2 noAtom noPair
    refine ⟨sa.2, ?_, pointD, rfl, fun _ => rfl, rfl, zero⟩
    rw [← equal]
    exact Finset.Subset.refl _

end
end Boltzmann.HardSphere.Proposition97Qualified
