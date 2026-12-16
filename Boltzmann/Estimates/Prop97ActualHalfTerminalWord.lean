module

public import Boltzmann.Estimates.Prop97ActualHalfCompletedPhase
public import Boltzmann.Estimates.Prop97ActualProfileOwnerFamily
public import Boltzmann.Estimates.Prop97ActualFreeOldGoodReflection
public import Boltzmann.Estimates.Prop97ActualProfileNoneExceptionBudget
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudget
public import Boltzmann.Estimates.Prop97QualifiedGainLedger
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification
public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeShapes
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualFixedTallySparseStoppingSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafExceptionFamilyReflectionSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualProfileNoneExceptionBudgetSourceClauses

/-!
# The same half-band terminal word

Keep the actual E word and its supplied half-band tally. Complete each
free/refinement/profile execution and its fixed UP continuation once,
then assemble those same phases on the original support cells. The final
CF history reads every free good index and Four count on the original
leaf. The fixed Four/EMPTY ledger uses the same deletion prefix, and the
original E NONE code pays only the same profile's residual 33A charges.

This produces the classified, once-paid terminal packet needed by the
shared small-root gain consumer. It assumes no terminal numerical gain,
root budget, exception bound, classification or successful execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular ActualGeneralFreeFullness
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private abbrev Free (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom) := generalCutOutputData N wf A true

private def freeData {source : InitialGainMolecule} {d : ℕ}
    (word : Word source d) (old : Leaf word)
    (D : source.molecule.data.incidence.SplittingData d)
    (A : Finset (word.target old.1).incidence.Atom) :=
  p1218_actual_output_splittingData (word.target old.1) (word.trace old.1).target_wellFormed A true
    (q1218_actual_prefix_splittingData (word.trace old.1)
      (q97ActualFreeSparseSourceData source.molecule.data D))

private def sparseCaseCost (F : MoleculeData)
    (T : F.incidence.proposition1217Tally) (k : ℕ) : ℕ :=
  (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ k

private def componentAt (M : RawIncidence) (mol : M.CutMolecule) (i : ℕ) :
    Option M.CutComponent := mol[i]?

private def phaseLeafCuts {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (E : Word source d)
    (phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed))
    (leaf : Leaf (leafPhaseWord input E phases)) :
    List (ℕ × Finset (E.target (leafPhaseWordBranchEquiv input E phases leaf.1).1).incidence.Atom) :=
  Branch.cutList leaf.2

private def phaseLeafRestriction {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (E : Word source d)
    (phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed))
    (leaf : Leaf (leafPhaseWord input E phases)) :
    Set (Definition94Variables d (E.target (leafPhaseWordBranchEquiv input E phases leaf.1).1).incidence) :=
  (goodnessContext input (leafPhaseWord input E phases) leaf).restriction

private def freeRestriction {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (old : Leaf word)
    (A : Finset (word.target old.1).incidence.Atom) :=
  (q1217ActualOutputState (word.target old.1) (word.trace old.1).target_wellFormed A true d ∘
    (word.trace old.1).stateTransport) ''
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
        (input.support ∩ originalCell input word old))

private def sparseCell {F : MoleculeData} {d : ℕ}
    (D : F.incidence.SplittingData d) (T : F.incidence.proposition1217Tally)
    (k : ℕ) (R : Set (Definition94Variables d F.incidence))
    (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases) :=
  R ∩ {state | (q1217ActualSparseWitnessSplitting D T k).Part index state}

private def nativeContext (F : MoleculeData) (d : ℕ) (epsilon : ℝ)
    (R : Set (Definition94Variables d F.incidence)) : GoodnessContext d F.incidence :=
  ⟨epsilon, R, F.links, F.layers⟩

private def nativeInitial (F : MoleculeData) (d : ℕ)
    (R : Set (Definition94Variables d F.incidence)) :
    OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
  ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩

private def sparseProgram (F : MoleculeData) (wf : F.WellFormed) {d : ℕ}
    (D : F.incidence.SplittingData d) (T : F.incidence.proposition1217Tally)
    (k : ℕ) (epsilon : ℝ) (R : Set (Definition94Variables d F.incidence))
    (refiner : Fin (q1217ActualSparseWitnessSplitting D T k).numCases →
      OperationTree F.incidence (Definition94Variables d F.incidence)) :=
  q1217RefinementTreeCompose
    (OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
      (T.steps.map Prod.snd) 0)
    (fun _ => OperationTree.split (q1217ActualSparseWitnessSplitting D T k).numCases
      (fun index => {state | (q1217ActualSparseWitnessSplitting D T k).Part index state})
      (fun index => q1217RefinementTreeCompose (refiner index) (fun branch =>
        let output := branch.run ⟨q1217TallyComponents T, sparseCell D T k R index⟩
        OperationTree.split
          (q1217ActualPrimitivePortCellSplitting F wf output.molecule d epsilon).numCases
          (fun profile => {state |
            (q1217ActualPrimitivePortCellSplitting F wf output.molecule d epsilon).Part profile state})
          (fun _ => .leaf))))

private def nativePiece {F : MoleculeData}
    (sa : Finset F.incidence.Atom × Finset F.incidence.Atom) :=
  (CutComponent.remainderOf F.incidence sa.1).piece sa.2

private def parentPiece (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom)
    (sa : Finset (Free N wf A).incidence.Atom × Finset (Free N wf A).incidence.Atom) :=
  (CutComponent.remainderOf N.incidence
    (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
      (sa.2.map (outputAtomEmbedding N wf A true))

private structure HalfWitness (N : MoleculeData) (wf : N.WellFormed) (full : N.IsFull)
    (A : Finset N.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (D : (Free N wf A).incidence.SplittingData d)
    (T : (Free N wf A).incidence.proposition1217Tally)
    (R : Set (Definition94Variables d (Free N wf A).incidence))
    (gain : InitialGainSet (Free N wf A)) (k originalAtoms : ℕ) (threshold : ℝ) where
  epsilonRead : D.eps = epsilon
  sparseBound : (q1217ActualSparseWitnessSplitting D T k).numCases ≤
    (T.start.card * (30 * (Free N wf A).incidence.atomCount ^ 3 *
      (Free N wf A).incidence.portCount ^ 3) + 1) ^ k
  refiner : Fin (q1217ActualSparseWitnessSplitting D T k).numCases →
    OperationTree (Free N wf A).incidence (Definition94Variables d (Free N wf A).incidence)
  refinerOutputs : ∀ index, ∀ branch : (refiner index).Branch,
    let cell := sparseCell D T k R index
    let ctx := nativeContext (Free N wf A) d epsilon cell
    let output := branch.run ⟨q1217TallyComponents T, cell⟩
    let outputCtx : GoodnessContext d (Free N wf A).incidence :=
      { ctx with restriction := output.restriction }
    branch.Legal ⟨q1217TallyComponents T, cell⟩ ∧ output.molecule.Sound ∧
    output.restriction ⊆ cell ∧ (∀ X ∈ output.molecule, X.IsElementary) ∧
    GoodnessContext.fourCount output.molecule = T.fourCount ∧
    (q1217ActualRefinementChargedPositions gain ctx
      ⟨q1217TallyComponents T, cell⟩).card ≤
        (q1217ActualRefinementChargedPositions gain ctx output).card ∧
    (∀ i X, output.molecule[i]? = some X → X.IsThirtyThreeA →
      ∀ n n', X.atoms = {n, n'} → (Free N wf A).incidence.OvParent n n' →
        ¬ (Free N wf A).incidence.PrimitivePair (Free N wf A).layers n n' →
        InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
    (∃ position : ℕ → ℕ, StrictMono position ∧ ∀ j Y,
      (q1217TallyComponents T)[j]? = some Y →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
        ∃ Z, output.molecule[position j]? = some Z ∧
          InitialGainGoodness.Component.IsGood gain outputCtx
            (output.molecule.take (position j)) Z)
  decoded : ∀ native : (sparseProgram (Free N wf A)
      (generalCutOutputData_wellFormed N wf A true) D T k epsilon R refiner).Branch,
    ∃ index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases,
    ∃ refined : (refiner index).Branch,
      let refinedOutput := refined.run ⟨q1217TallyComponents T, sparseCell D T k R index⟩
      ∃ profile : Fin (q1217ActualPrimitivePortCellSplitting (Free N wf A)
          (generalCutOutputData_wellFormed N wf A true) refinedOutput.molecule d epsilon).numCases,
      native.run (nativeInitial (Free N wf A) d R) =
        ⟨refinedOutput.molecule, refinedOutput.restriction ∩
          {state | (q1217ActualPrimitivePortCellSplitting (Free N wf A)
            (generalCutOutputData_wellFormed N wf A true)
            refinedOutput.molecule d epsilon).Part profile state}⟩ ∧
      (native.run (nativeInitial (Free N wf A) d R)).restriction ⊆ sparseCell D T k R index ∧
      (∀ X ∈ (native.run (nativeInitial (Free N wf A) d R)).molecule,
        X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour) ∧
      (∀ X ∈ (native.run (nativeInitial (Free N wf A) d R)).molecule,
        X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) ∧
      ((native.run (nativeInitial (Free N wf A) d R)).restriction.Nonempty →
        q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) = k →
        threshold < ((q1217ActualRefinementGoodPositions gain
          (nativeContext (Free N wf A) d epsilon R)
          (native.run (nativeInitial (Free N wf A) d R))).card : ℝ))
  fixedSteps : List (UpState N.incidence × Finset N.incidence.Atom)
  fixedFin : UpState N.incidence
  fixedT : N.incidence.proposition1217Tally
  fixedTrace : N.incidence.ToyUpRun (⟨Aᶜ, ∅, ∅⟩ : UpState N.incidence) fixedSteps fixedFin
  fixedTerminal : fixedFin.remaining = ∅
  fixedStart : fixedT.start = Aᶜ
  fixedRecorded : fixedT.steps = N.incidence.proposition1218UpCutSteps fixedSteps
  fixedFour : fixedT.fourCount ≤ (Finset.univ.filter
    (fun c : N.incidence.BondComponent Finset.univ =>
      (∀ a ∈ N.incidence.toyBondComponentAtoms Finset.univ c,
        N.incidence.degreeIn Finset.univ a = 4) ∧
      N.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card
  fixedShapes : ∀ sa ∈ fixedT.steps, N.incidence.PieceIsTwo sa.1 sa.2 ∨
    N.incidence.PieceIsThree sa.1 sa.2 ∨ N.incidence.PieceIsFour sa.1 sa.2 ∨
    N.incidence.PieceIsThirtyThreeA sa.1 sa.2
  phase : CutStaged d (.leaf N wf)
  caseBound : (CutStaged.normalize phase).subCases ≤
    (q1217ActualSparseWitnessSplitting D T k).numCases * 8 ^ originalAtoms
  branches : ∀ branch : (CutStaged.normalize phase).Branch,
    branch.Legal (initialState (d := d) N) ∧
    ∃ native : (sparseProgram (Free N wf A)
        (generalCutOutputData_wellFormed N wf A true) D T k epsilon R refiner).Branch,
      native.Legal (nativeInitial (Free N wf A) d R) ∧
      Branch.cells branch =
        (q1217ActualOutputState N wf A true d ∘
          definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹' Branch.cells native ∧
      ∃ history : List (Finset (Free N wf A).incidence.Atom × Finset (Free N wf A).incidence.Atom),
        (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
        (native.run (nativeInitial (Free N wf A) d R)).molecule = history.map nativePiece ∧
        (branch.run (initialState (d := d) N)).molecule =
          history.map (parentPiece N wf A) ++ q1217TallyComponents fixedT ∧
        Branch.cutList branch =
          ((@ite (List (ℕ × Finset N.incidence.Atom))
            ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
            (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
            [(0, A)] []) ++
          (@Branch.cutList (Free N wf A).incidence
            (Definition94Variables d (Free N wf A).incidence)
            (sparseProgram (Free N wf A) (generalCutOutputData_wellFormed N wf A true)
              D T k epsilon R refiner) native).map
            (fun cut : ℕ × Finset (Free N wf A).incidence.Atom =>
              (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) ++
          Branch.cutList (OperationTree.branchOfCuts N.incidence
            (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd)
            (history.map (parentPiece N wf A)).length) ∧
        ∀ i : ℕ, i ≤ history.length →
          (branch.run (initialState (d := d) N)).molecule.take i =
            (history.take i).map (parentPiece N wf A)

private abbrev LeafWitness {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (old : Leaf word)
    (D : source.molecule.data.incidence.SplittingData d)
    (A : Finset (word.target old.1).incidence.Atom) (k : ℕ) (reward : ℝ)
    (T : (Free (word.target old.1) (word.trace old.1).target_wellFormed A).incidence.proposition1217Tally) :=
  HalfWitness (word.target old.1) (word.trace old.1).target_wellFormed
    ((word.trace old.1).target_isFull input.full) A d epsilon (freeData word old D A) T
    (freeRestriction input word old A)
    (q1217ActualOutputGain (word.target old.1) (word.trace old.1).target_wellFormed A
      (inheritedGain word old) true)
    k (Fintype.card source.molecule.data.incidence.Atom) reward

private theorem leafWitness_exists {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceForests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (old : Leaf word)
    (D : source.molecule.data.incidence.SplittingData d) (epsilonRead : D.eps = epsilon)
    (thinR : (word.target old.1).layers.Refinement) (empty : thinR.deleted = ∅)
    (ordered : ∀ a b, (word.target old.1).incidence.Parent a b →
      (thinR.thinLayer b).Le (thinR.thinLayer a))
    (upper : ThinLayer (word.target old.1).layers.bounds)
    (A : Finset (word.target old.1).incidence.Atom)
    (sameBand : A = thinR.atomsThinIcc
      (layerSelectionLowestThin (word.target old.1).layers.bounds) upper)
    (k : ℕ) (reward : ℝ) (reward_lt_k : reward < (k : ℝ))
    (T : (Free (word.target old.1) (word.trace old.1).target_wellFormed A).incidence.proposition1217Tally)
    (whole : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps,
      (Free (word.target old.1) (word.trace old.1).target_wellFormed A).incidence.PieceIsTwo sa.1 sa.2 ∨
      (Free (word.target old.1) (word.trace old.1).target_wellFormed A).incidence.PieceIsThree sa.1 sa.2 ∨
      (Free (word.target old.1) (word.trace old.1).target_wellFormed A).incidence.PieceIsFour sa.1 sa.2 ∨
      (Free (word.target old.1) (word.trace old.1).target_wellFormed A).incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    Nonempty (LeafWitness input word old D A k reward T) := by
  have produced := actual_half_completed_phase_of_source_clauses sourceForests sourceNoTwo
    input word old D epsilonRead thinR empty ordered upper A sameBand
    k reward reward_lt_k T whole shapes
  dsimp only at produced
  obtain ⟨eps, _noB, _no44, sparseBound, _underfilled, refiner, refinerRead,
    nativeRead, freePhase, _freeCases, freeBound, _freeCertified, _freeRead,
    fixedSteps, fixedFin, fixedT, fixedTrace, fixedTerminal, fixedStart, fixedRecorded,
    _fixedNoB, _fixedNo44, fixedFour, fixedShapes, phase, phaseCases, _certified, branches⟩ := produced
  refine ⟨{
    epsilonRead := eps
    sparseBound := sparseBound
    refiner := refiner
    refinerOutputs := fun index branch => (refinerRead index).2.2 branch
    decoded := ?_
    fixedSteps := fixedSteps
    fixedFin := fixedFin
    fixedT := fixedT
    fixedTrace := fixedTrace
    fixedTerminal := fixedTerminal
    fixedStart := fixedStart
    fixedRecorded := fixedRecorded
    fixedFour := fixedFour
    fixedShapes := fixedShapes
    phase := phase
    caseBound := by rw [phaseCases]; exact freeBound
    branches := ?_ }⟩
  · intro native
    obtain ⟨index, refined, profile, same, subset, inventory, allowed, filled⟩ := nativeRead native
    exact ⟨index, refined, profile, same, subset, inventory, allowed, filled⟩
  · intro branch
    obtain ⟨legal, earlier, cellsSame, _restrictionSame, _originalCellSame,
      native, nativeLegal, cells, cuts, history, valid,
      nativeSame, _freeSame, originalSame, finalCuts, _graft, takes, _kept⟩ := branches branch
    refine ⟨legal, native, nativeLegal, cellsSame.trans cells, history, valid,
      nativeSame, originalSame, ?_, fun i bound => (takes i bound).1⟩
    rw [finalCuts, cuts]
    rfl

private theorem freeRestriction_image {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (A : Finset (word.target old.1).incidence.Atom) :
    freeRestriction input word old A =
      q1217ActualOutputState (word.target old.1) (word.trace old.1).target_wellFormed A true d ''
        (goodnessContext input word old).restriction := by
  simp only [freeRestriction, goodnessContext, stageMap, Set.image_image,
    Function.comp_def, MeasurableEquiv.apply_symm_apply]

private theorem piece_readback (N : MoleculeData) (wf : N.WellFormed)
    (regular : N.incidence.IsRegular) (A : Finset N.incidence.Atom)
    (V B : Finset (Free N wf A).incidence.Atom) (inside : B ⊆ V) :
    ((nativePiece (F := Free N wf A) (V, B)).IsFour ↔
      (parentPiece N wf A (V, B)).IsFour) ∧
    ((nativePiece (F := Free N wf A) (V, B)).IsTwo ∨
      (nativePiece (F := Free N wf A) (V, B)).IsThree ∨
      (nativePiece (F := Free N wf A) (V, B)).IsFour ∨
      (nativePiece (F := Free N wf A) (V, B)).IsThirtyThreeA →
      (parentPiece N wf A (V, B)).IsTwo ∨ (parentPiece N wf A (V, B)).IsThree ∨
      (parentPiece N wf A (V, B)).IsFour ∨ (parentPiece N wf A (V, B)).IsThirtyThreeA) := by
  let F := Free N wf A
  let atoms := generalCutOutputAtomEquiv N wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let D := A \ V.image decode
  let S := Finset.univ \ D
  let wfF := generalCutOutputData_wellFormed N wf A true
  have regularF := generalCutOutputData_isRegular N wf A regular true
  have injective : Function.Injective decode :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : F.incidence.Atom) : decode a ∈ A := of_decide_eq_true (atoms a).property
  have state : (Finset.univ.filter fun a : F.incidence.Atom => decode a ∉ D) = V := by
    ext a
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have four := (p1218_lower_actual_free_piece_shapes N wf regular A D
    Finset.sdiff_subset B (by rwa [state])).1
  change F.incidence.PieceIsFour
    (Finset.univ.filter fun a => decode a ∉ D) B ↔ N.incidence.PieceIsFour S (B.image decode) at four
  rw [state] at four
  have parentRead : parentPiece N wf A (V, B) =
      (CutComponent.remainderOf N.incidence S).piece (B.image decode) := by
    simp only [parentPiece, Finset.map_eq_image]; rfl
  rw [parentRead]
  constructor
  · exact (CutComponent.piece_remainderOf_isFour_iff F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regularF V B).trans
        (four.trans (CutComponent.piece_remainderOf_isFour_iff N.incidence
          wf.linePathWellFormed wf.parentAcyclic regular S (B.image decode)).symm)
  · intro allowed
    change ((CutComponent.remainderOf F.incidence V).piece B).IsTwo ∨
      ((CutComponent.remainderOf F.incidence V).piece B).IsThree ∨
      ((CutComponent.remainderOf F.incidence V).piece B).IsFour ∨
      ((CutComponent.remainderOf F.incidence V).piece B).IsThirtyThreeA at allowed
    rw [CutComponent.piece_remainderOf_isTwo_iff F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic regularF V B,
      CutComponent.piece_remainderOf_isThree_iff F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic regularF V B,
      CutComponent.piece_remainderOf_isFour_iff F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic regularF V B,
      CutComponent.piece_remainderOf_isThirtyThreeA_iff F.incidence wfF.linePathWellFormed
        wfF.parentAcyclic regularF V B] at allowed
    rw [CutComponent.piece_remainderOf_isTwo_iff N.incidence wf.linePathWellFormed
        wf.parentAcyclic regular S _,
      CutComponent.piece_remainderOf_isThree_iff N.incidence wf.linePathWellFormed
        wf.parentAcyclic regular S _,
      CutComponent.piece_remainderOf_isFour_iff N.incidence wf.linePathWellFormed
        wf.parentAcyclic regular S _,
      CutComponent.piece_remainderOf_isThirtyThreeA_iff N.incidence wf.linePathWellFormed
        wf.parentAcyclic regular S _]
    rcases allowed with two | three | atFour | pairA
    · obtain ⟨a, single, atTwo⟩ := two
      have inV : a ∈ V := inside (by rw [single]; simp)
      have survives : decode a ∉ D :=
        fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨a, inV, rfl⟩)
      have pulled := p1218_actual_free_twoAt N wf regular A D Finset.sdiff_subset a
        survives (by rw [state]; simpa only [single] using atTwo)
      exact Or.inl ⟨decode a, by rw [single, Finset.image_singleton],
        by simpa only [single, Finset.image_singleton] using pulled⟩
    · obtain ⟨a, single, degree⟩ := three
      have inB : a ∈ B := by rw [single]; simp
      have degrees := p1218_actual_free_output_degree_sdiff N wf A D Finset.sdiff_subset a
      change F.incidence.degreeIn (Finset.univ.filter fun b => decode b ∉ D) a =
        N.incidence.degreeIn S (decode a) at degrees
      rw [state] at degrees
      have pieceDegree : F.incidence.pieceDegree V B a =
          N.incidence.pieceDegree S (B.image decode) (decode a) := by
        rw [F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regularF inB,
          N.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
            (Finset.mem_image.mpr ⟨a, inB, rfl⟩)]
        exact degrees
      exact Or.inr (Or.inl ⟨decode a, by rw [single, Finset.image_singleton],
        pieceDegree.symm.trans degree⟩)
    · exact Or.inr (Or.inr (Or.inl (four.mp atFour)))
    · exact Or.inr (Or.inr (Or.inr
        (p1218_actual_free_thirtyThreeA N wf regular A D Finset.sdiff_subset B
          (by rwa [state]) (by rwa [state]))))

private theorem marked_piece_readback (N : MoleculeData) (wf : N.WellFormed)
    (regular : N.incidence.IsRegular) (A : Finset N.incidence.Atom)
    (originalGain : InitialGainSet N)
    (sa : Finset (Free N wf A).incidence.Atom × Finset (Free N wf A).incidence.Atom)
    (shape : (nativePiece (F := Free N wf A) sa).IsThree ∨
      (nativePiece (F := Free N wf A) sa).IsFour)
    (marked : InitialGainGoodness.HasGainAt
      (q1217ActualOutputGain N wf A originalGain true) sa.2) :
    let decode := fun a : (Free N wf A).incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let imagePiece := (CutComponent.remainderOf N.incidence
      (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode)
    (imagePiece.IsThree ∨ imagePiece.IsFour) ∧
      InitialGainGoodness.HasGainAt originalGain imagePiece.atoms := by
  intro decode imagePiece
  let F := Free N wf A
  let nativeMap := fun pair : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    nativePiece (F := F) pair
  have wfF := generalCutOutputData_wellFormed N wf A true
  have originalShape : imagePiece.IsThree ∨ imagePiece.IsFour := by
    have regularF := generalCutOutputData_isRegular N wf A regular true
    have degreeRead (a : F.incidence.Atom) (memberA : a ∈ sa.2) :
        imagePiece.degree (decode a) = (nativeMap sa).degree a := by
      have originalMember : decode a ∈ sa.2.image decode :=
        Finset.mem_image_of_mem decode memberA
      change ((CutComponent.remainderOf N.incidence
          (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode)).degree (decode a) =
        ((CutComponent.remainderOf F.incidence sa.1).piece sa.2).degree a
      rw [CutComponent.piece_remainderOf_degree N.incidence wf.linePathWellFormed
          wf.parentAcyclic regular _ _ originalMember,
        CutComponent.piece_remainderOf_degree F.incidence wfF.linePathWellFormed
          wfF.parentAcyclic regularF sa.1 sa.2 memberA,
        N.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular originalMember,
        F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regularF memberA]
      have injective : Function.Injective decode := fun _ _ same =>
        (generalCutOutputAtomEquiv N wf A true).injective (Subtype.ext same)
      have state : (Finset.univ.filter fun b : F.incidence.Atom =>
          decode b ∉ A \ sa.1.image decode) = sa.1 := by
        ext b
        have selected : decode b ∈ A :=
          of_decide_eq_true (generalCutOutputAtomEquiv N wf A true b).property
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          selected, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
      have read := p1218_actual_free_output_degree_sdiff N wf A
        (A \ sa.1.image decode) Finset.sdiff_subset a
      change F.incidence.degreeIn
          (Finset.univ.filter fun b => decode b ∉ A \ sa.1.image decode) a =
        N.incidence.degreeIn (Finset.univ \ (A \ sa.1.image decode)) (decode a) at read
      rw [state] at read
      exact read.symm
    rcases shape with ⟨a, singleton, atThree⟩ | ⟨a, singleton, atFour⟩
    · have memberA : a ∈ sa.2 := by
        change sa.2 = {a} at singleton
        rw [singleton]
        exact Finset.mem_singleton_self a
      refine Or.inl ⟨decode a, ?_, (degreeRead a memberA).trans atThree⟩
      change sa.2.image decode = {decode a}
      change sa.2 = {a} at singleton
      rw [singleton, Finset.image_singleton]
    · have memberA : a ∈ sa.2 := by
        change sa.2 = {a} at singleton
        rw [singleton]
        exact Finset.mem_singleton_self a
      refine Or.inr ⟨decode a, ?_, (degreeRead a memberA).trans atFour⟩
      change sa.2.image decode = {decode a}
      change sa.2 = {a} at singleton
      rw [singleton, Finset.image_singleton]
  have originalMarked : InitialGainGoodness.HasGainAt originalGain imagePiece.atoms :=
    (q97_actual_free_output_hasGainAt_iff N wf A originalGain sa.2).mp marked
  exact ⟨originalShape, originalMarked⟩

private theorem corrected_class_of_allowed {N : MoleculeData} {d : ℕ}
    (gain : InitialGainSet N) (ctx : GoodnessContext d N.incidence)
    (earlier : N.incidence.CutMolecule) (X : N.incidence.CutComponent)
    (allowed : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X := by
  have old : ctx.IsGood earlier X ∨ ctx.IsNormal earlier X ∨ GoodnessContext.IsBad X := by
    rcases allowed with two | three | four | pairA
    · exact Or.inr (Or.inl (Or.inl two))
    · by_cases good : ctx.IsGoodThree earlier X
      · exact Or.inl (Or.inl good)
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨three, good⟩)))
    · exact Or.inr (Or.inr four)
    · by_cases good : ctx.IsGoodThirtyThreeA X
      · exact Or.inl (Or.inr (Or.inl good))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨pairA, good⟩)))
  rcases old with good | normal | bad
  · exact Or.inl (InitialGainGoodness.Component.good_of_old gain ctx good)
  · rcases InitialGainGoodness.Component.old_normal_good_or_normal gain ctx normal with good | normal
    · exact Or.inl good
    · exact Or.inr (Or.inl normal)
  · exact Or.inr (Or.inr bad)

private theorem count_good_indices_le {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (leaf : Leaf word) {F : MoleculeData} (gain : InitialGainSet F)
    (ctx : GoodnessContext d F.incidence)
    (output : OperationTree.State F.incidence (Definition94Variables d F.incidence))
    (positions : ∀ i X, output.molecule[i]? = some X →
      InitialGainGoodness.Component.IsGood gain
        ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
        (output.molecule.take i) X →
      ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) :
    (q1217ActualRefinementGoodPositions gain ctx output).card ≤ goodComponentCount input word leaf := by
  let indices := (List.range (outputMolecule word leaf).length).filter fun i =>
    decide (∃ X, (outputMolecule word leaf)[i]? = some X ∧
      InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X)
  have subset : q1217ActualRefinementGoodPositions gain ctx output ⊆ indices.toFinset := by
    intro i member
    dsimp only [q1217ActualRefinementGoodPositions] at member
    obtain ⟨_inRange, X, atX, good⟩ := Finset.mem_filter.mp member
    obtain ⟨originalX, atOriginal, goodOriginal⟩ := positions i X atX good
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp atOriginal).1, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨originalX, atOriginal, goodOriginal⟩
  have cardinal := Finset.card_le_card subset
  have nodup : indices.Nodup := (List.nodup_range (n := (outputMolecule word leaf).length)).filter _
  rw [List.toFinset_card_of_nodup nodup] at cardinal
  exact cardinal

private theorem parent_four_count (N : MoleculeData) (wf : N.WellFormed)
    (regular : N.incidence.IsRegular) (A : Finset N.incidence.Atom)
    (history : List (Finset (Free N wf A).incidence.Atom ×
      Finset (Free N wf A).incidence.Atom))
    (valid : ∀ sa ∈ history, sa.2 ⊆ sa.1) :
    GoodnessContext.fourCount (history.map (parentPiece N wf A)) =
      GoodnessContext.fourCount (history.map nativePiece) := by
  unfold GoodnessContext.fourCount
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
    List.countP_map, List.countP_map]
  apply List.countP_congr
  intro sa member
  simp only [Function.comp_def, decide_eq_true_eq]
  exact (piece_readback N wf regular A sa.1 sa.2 (valid sa member)).1.symm

private theorem actual_good_positions_readback
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (output : OperationTree.State
      (Free (word.target leaf.1) (word.trace leaf.1).target_wellFormed A).incidence
      (Definition94Variables d (Free (word.target leaf.1) (word.trace leaf.1).target_wellFormed A).incidence))
    (history : List
      (Finset (Free (word.target leaf.1) (word.trace leaf.1).target_wellFormed A).incidence.Atom ×
       Finset (Free (word.target leaf.1) (word.trace leaf.1).target_wellFormed A).incidence.Atom))
    (suffix : (word.target leaf.1).incidence.CutMolecule)
    (valid : ∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅)
    (nativeSame : output.molecule = history.map
      (nativePiece (F := Free (word.target leaf.1) (word.trace leaf.1).target_wellFormed A)))
    (inventory : ∀ X ∈ output.molecule,
      X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour)
    (originalOutput : outputMolecule word leaf = history.map
      (parentPiece (word.target leaf.1) (word.trace leaf.1).target_wellFormed A) ++ suffix)
    (takes : ∀ i : ℕ, i ≤ history.length → (outputMolecule word leaf).take i =
      (history.take i).map (parentPiece (word.target leaf.1) (word.trace leaf.1).target_wellFormed A))
    (imageEq : q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true d ''
      (goodnessContext input word leaf).restriction = output.restriction) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := Free N wf A
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let ctx : GoodnessContext d F.incidence := ⟨epsilon, output.restriction, F.links, F.layers⟩
    ∀ i X, output.molecule[i]? = some X →
      InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) X →
      ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX := by
  intro N wf F gain ctx
  have regular : N.incidence.IsRegular :=
    N.incidence.isRegular_of_isFull ((word.trace leaf.1).target_isFull input.full)
  let nativeMap := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom => nativePiece (F := F) sa
  let parentMap := parentPiece N wf A
  have nativeContextEq : ctx =
      (⟨epsilon, q1217ActualOutputState N wf A true d '' (goodnessContext input word leaf).restriction,
        F.links, F.layers⟩ : GoodnessContext d F.incidence) := by
    change (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) = _
    rw [imageEq]
  change output.molecule = history.map nativeMap at nativeSame
  change outputMolecule word leaf = history.map parentMap ++ suffix at originalOutput
  change ∀ i : ℕ, i ≤ history.length → (outputMolecule word leaf).take i =
    (history.take i).map parentMap at takes
  intro i X atX good
  have bound : i < history.length := by
    have initialBound := (List.getElem?_eq_some_iff.mp atX).1
    simpa only [nativeSame, List.length_map] using initialBound
  let sa := history[i]'bound
  have atStep : history[i]? = some sa := List.getElem?_eq_getElem bound
  have nativeAt : output.molecule[i]? = some (nativeMap sa) := by
    rw [nativeSame, List.getElem?_map, atStep]; rfl
  have sameX : X = nativeMap sa := Option.some.inj (atX.symm.trans nativeAt)
  subst X
  have inside := (valid sa (List.mem_of_getElem? atStep)).1
  have harmless := inventory (nativeMap sa) (List.mem_of_getElem? nativeAt)
  have sourceAt : componentAt N.incidence (outputMolecule word leaf) i = some (parentMap sa) := by
    dsimp only [componentAt]
    rw [originalOutput, List.getElem?_append_left (by simpa only [List.length_map] using bound),
      List.getElem?_map, atStep]; rfl
  have sourceTake : @Eq N.incidence.CutMolecule
      ((outputMolecule word leaf).take i) ((history.map parentMap).take i) := by
    rw [takes i (Nat.le_of_lt bound), List.map_take]
  let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
  let imagePiece := fun pair : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf N.incidence
      (Finset.univ \ (A \ pair.1.image decode))).piece (pair.2.image decode)
  have mapRead : parentMap = imagePiece := by
    funext pair
    dsimp only [parentMap, parentPiece, imagePiece]
    simp only [Finset.map_eq_image]; rfl
  rw [mapRead] at sourceAt sourceTake
  refine ⟨imagePiece sa, sourceAt, ?_⟩
  rw [nativeContextEq, nativeSame] at good
  rcases good with oldGood | ⟨shape, marked⟩
  · rcases oldGood with three | pairA | pairB | fortyFour | four
    · have reflected := q97_actual_leaf_free_old_good_three input word leaf A
        history i sa.1 sa.2 atStep inside three
      change (goodnessContext input word leaf).IsGoodThree
        ((history.map imagePiece).take i) (imagePiece sa) at reflected
      exact Or.inl (Or.inl (sourceTake.symm ▸ reflected))
    · have reflected := q97_actual_leaf_free_old_good_thirtyThreeA input word leaf A
        history i sa.1 sa.2 atStep inside pairA
      exact Or.inl (Or.inr (Or.inl reflected))
    · exact (harmless.2.1 pairB.1).elim
    · exact (harmless.2.2 fortyFour.1).elim
    · have reflected := q97_actual_leaf_free_old_good_four input word leaf A
        history i sa.1 sa.2 atStep inside four
      change (goodnessContext input word leaf).IsGoodFour
        ((history.map imagePiece).take i) (imagePiece sa) at reflected
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (sourceTake.symm ▸ reflected)))))
  · have readback := marked_piece_readback N wf regular A
      (inheritedGain word leaf) sa shape marked
    exact Or.inr readback

private theorem actual_phase_good_readback
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (E : Word source d)
    (phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed))
    (leaf : Leaf (leafPhaseWord input E phases)) :
    let old := leafPhaseWordBranchEquiv input E phases leaf.1
    let N := E.target old.1
    let wf := (E.trace old.1).target_wellFormed
    ∀ (A : Finset N.incidence.Atom)
      (R : Set (Definition94Variables d (Free N wf A).incidence))
      (output : OperationTree.State (Free N wf A).incidence
        (Definition94Variables d (Free N wf A).incidence))
      (history : List (Finset (Free N wf A).incidence.Atom ×
        Finset (Free N wf A).incidence.Atom))
      (suffix : N.incidence.CutMolecule)
      (_valid : ∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅)
      (_nativeSame : output.molecule = history.map (nativePiece (F := Free N wf A)))
      (_inventory : ∀ X ∈ output.molecule,
        X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour),
    let word := leafPhaseWord input E phases
    ∀ (_originalOutput : @Eq N.incidence.CutMolecule (outputMolecule word leaf)
        (history.map (parentPiece N wf A) ++ suffix))
      (_takes : ∀ i : ℕ, i ≤ history.length →
        @Eq N.incidence.CutMolecule ((outputMolecule word leaf).take i)
          ((history.take i).map (parentPiece N wf A)))
      (_imageEq : q1217ActualOutputState N wf A true d ''
        (phaseLeafRestriction input E phases leaf) = output.restriction),
    let gain := q1217ActualOutputGain N wf A (inheritedGain E old) true
    let ctx : GoodnessContext d (Free N wf A).incidence :=
      ⟨epsilon, R, (Free N wf A).links, (Free N wf A).layers⟩
    (∀ i X, componentAt (Free N wf A).incidence output.molecule i = some X →
      InitialGainGoodness.Component.IsGood gain
        ({ ctx with restriction := output.restriction } : GoodnessContext d (Free N wf A).incidence)
        (output.molecule.take i) X →
      ∃ originalX, componentAt N.incidence (outputMolecule word leaf) i = some originalX ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
      (q1217ActualRefinementGoodPositions gain ctx output).card ≤ goodComponentCount input word leaf := by
  intro old N wf A R output history suffix valid nativeSame inventory word
    originalOutput takes imageEq gain ctx
  have positions := actual_good_positions_readback input word leaf A output history
    suffix valid nativeSame inventory originalOutput takes imageEq
  exact ⟨positions, count_good_indices_le input word leaf gain ctx output positions⟩

private theorem same_profile_empty_bad_card
    (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) {d : ℕ} (epsilon : ℝ)
    (gain : InitialGainSet data) (R : Set (Definition94Variables d data.incidence))
    (profile : Fin (q1217ActualPrimitivePortCellSplitting data wf mol d epsilon).numCases)
    (empty : q1217ActualPrimitivePortCell data wf mol d epsilon R profile = ∅) :
    (q1217FinalBadIndices data gain
      (⟨epsilon, q1217ActualPrimitivePortCell data wf mol d epsilon R profile,
        data.links, data.layers⟩ : GoodnessContext d data.incidence) mol).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i member
  obtain ⟨_, shape, bad⟩ := Finset.mem_filter.mp member
  have present := (q1217_actual_primitive_port_cell_geometry
    data wf mol epsilon gain R profile i shape bad).1
  rw [empty] at present
  exact Set.not_nonempty_empty present

private theorem half_terminal_no_thirtyThreeB_of_allowed
    {M : RawIncidence} {X : M.CutComponent}
    (allowed : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) :
    ¬ X.IsThirtyThreeB := by
  intro bad
  have pairCard : X.atoms.card = 2 := by
    obtain ⟨m, n, different, atoms, _bond, _mDegree, _nDegree⟩ := bad.1
    rw [atoms]
    exact Finset.card_pair different
  rcases allowed with two | three | four | pairA
  · obtain ⟨n, atoms, _degree⟩ := two
    have singleCard : X.atoms.card = 1 := by rw [atoms]; exact Finset.card_singleton n
    omega
  · obtain ⟨n, atoms, _degree⟩ := three
    have singleCard : X.atoms.card = 1 := by rw [atoms]; exact Finset.card_singleton n
    omega
  · obtain ⟨n, atoms, _degree⟩ := four
    have singleCard : X.atoms.card = 1 := by rw [atoms]; exact Finset.card_singleton n
    omega
  · exact bad.2 pairA

/-- Complete the supplied half-band tally on each actual E leaf from the
original source clauses and a genuine same-family physical input. The local
sparse threshold and reward may vary by E leaf; the original E NONE threshold
is unchanged. All terminal fields and the empty-profile residual belong to
these same completed phases. -/
theorem actual_half_terminal_word_with_profile_owner_family_and_no_thirtyThreeB_of_source_clauses
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceForests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source family d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (constants : CombinationConstants) (baseWord : Word source d)
    (kS : Leaf (primitivePortWord input originalD constants baseWord) → ℕ)
    (reward : Leaf (primitivePortWord input originalD constants baseWord) → ℝ)
    (reward_lt_k : ∀ old, reward old < (kS old : ℝ)) :
    let E := primitivePortWord input originalD constants baseWord
    ∀ (thinR : ∀ old : Leaf E, (E.target old.1).layers.Refinement)
      (_empty : ∀ old, (thinR old).deleted = ∅)
      (_ordered : ∀ old a b, (E.target old.1).incidence.Parent a b →
        ((thinR old).thinLayer b).Le ((thinR old).thinLayer a))
      (upper : ∀ old : Leaf E, ThinLayer (E.target old.1).layers.bounds),
    let A := fun old : Leaf E => (thinR old).atomsThinIcc
      (layerSelectionLowestThin (E.target old.1).layers.bounds) (upper old)
    let F := fun old : Leaf E => generalCutOutputData (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) true
    let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) true
      (q1218_actual_prefix_splittingData (E.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD))
    let R := fun old : Leaf E =>
      (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed (A old) true d ∘
        (E.trace old.1).stateTransport) ''
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
            (input.support ∩ originalCell input E old))
    let gain := fun old : Leaf E => q1217ActualOutputGain (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) (inheritedGain E old) true
    let kE := q97PrimitivePortWitnessRhoThreshold source constants
    ∀ (T : ∀ old : Leaf E, (F old).incidence.proposition1217Tally)
      (_whole : ∀ old, (T old).start = Finset.univ)
      (_shapes : ∀ old sa, sa ∈ (T old).steps →
        (F old).incidence.PieceIsTwo sa.1 sa.2 ∨
        (F old).incidence.PieceIsThree sa.1 sa.2 ∨
        (F old).incidence.PieceIsFour sa.1 sa.2 ∨
        (F old).incidence.PieceIsThirtyThreeA sa.1 sa.2),
    ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases ≤
        sparseCaseCost (F old) (T old) (kS old) ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨(A old)ᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = (A old)ᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      Fintype.card (Leaf word) = ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
      ∀ leaf : Leaf word,
        let old := leafPhaseWordBranchEquiv input E phases leaf.1
        let N := E.target old.1
        let wf := (E.trace old.1).target_wellFormed
        let ctx : GoodnessContext d (F old).incidence :=
          ⟨epsilon, R old, (F old).links, (F old).layers⟩
        let nativePiece := fun sa : Finset (F old).incidence.Atom × Finset (F old).incidence.Atom =>
          (CutComponent.remainderOf (F old).incidence sa.1).piece sa.2
        let parentPiece := fun sa : Finset (F old).incidence.Atom × Finset (F old).incidence.Atom =>
          (CutComponent.remainderOf N.incidence
            (Finset.univ \ (A old \ sa.1.map (outputAtomEmbedding N wf (A old) true)))).piece
              (sa.2.map (outputAtomEmbedding N wf (A old) true))
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := epsilon) word leaf ∧
        ∃ nativeOutput : OperationTree.State (F old).incidence (Definition94Variables d (F old).incidence),
        ∃ nativeCells : Set (Definition94Variables d (F old).incidence),
        ∃ nativeCuts : List (ℕ × Finset (F old).incidence.Atom),
        ∃ history : List (Finset (F old).incidence.Atom × Finset (F old).incidence.Atom),
        ∃ index : Fin (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases,
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          nativeOutput.molecule = history.map nativePiece ∧
          @Eq N.incidence.CutMolecule (outputMolecule word leaf)
            (history.map parentPiece ++ q1217TallyComponents (fixedT old)) ∧
          Branch.cells leaf.2 = (q1217ActualOutputState N wf (A old) true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((E.trace old.1).target_isFull input.full)) ⁻¹' nativeCells ∧
          nativeOutput.restriction = R old ∩ nativeCells ∧
          nativeOutput.molecule = nativeCuts.foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.optional (CutComponent.remainderOf (F old).incidence Finset.univ)) ∧
          @Eq (List (ℕ × Finset N.incidence.Atom))
            (phaseLeafCuts input E phases leaf)
            (((@ite (List (ℕ × Finset N.incidence.Atom))
              ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
              (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
              [(0, A old)] []) ++ nativeCuts.map
                (fun cut : ℕ × Finset (F old).incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding N wf (A old) true)))) ++
            Branch.cutList (OperationTree.branchOfCuts N.incidence
              (Definition73RealAssociatedVariables d N.incidence)
              ((fixedT old).steps.map Prod.snd) (history.map parentPiece).length)) ∧
          q1217ActualOutputState N wf (A old) true d ''
            (phaseLeafRestriction input E phases leaf) = nativeOutput.restriction ∧
          (∀ i X, componentAt (F old).incidence nativeOutput.molecule i = some X →
            InitialGainGoodness.Component.IsGood (gain old)
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
              (nativeOutput.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions (gain old) ctx nativeOutput).card ≤
            goodComponentCount input word leaf ∧
          GoodnessContext.fourCount (outputMolecule word leaf) =
            (T old).fourCount + (fixedT old).fourCount ∧
          (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
            rootCard source + (E.trace old.1).stepCount ∧
          badCount word leaf ≤ (T old).fourCount + rootCard source + (E.trace old.1).stepCount ∧
          nativeOutput.restriction ⊆ R old ∩
            {state | (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).Part index state} ∧
          (q1217ActualRefinementChargedPositions (gain old) ctx
            ⟨q1217TallyComponents (T old), R old ∩
              {state | (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).Part index state}⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices (F old) (gain old)
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
                nativeOutput.molecule).card ∧
          (nativeOutput.restriction.Nonempty →
            q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode (T old) (kS old))).symm index) = kS old →
            reward old < goodComponentCount input word leaf) ∧
          (primitivePortWordCode input originalD constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data kE)) →
            nativeOutput.restriction.Nonempty →
              ((q1217FinalBadIndices (F old) (gain old)
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
                nativeOutput.molecule).card : ℝ) ≤
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
          (nativeOutput.restriction = ∅ →
            (q1217FinalBadIndices (F old) (gain old)
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
              nativeOutput.molecule).card = 0) ∧
          q97ActualProfileOwnerFamily N wf (A old)
            (q1218_actual_prefix_splittingData (E.trace old.1)
              (q97ActualFreeSparseSourceData source.molecule.data originalD))
            epsilon (gain old) nativeOutput ∧
          (∀ X ∈ outputMolecule word leaf, ¬ X.IsThirtyThreeB) := by
  intro E thinR empty ordered upper A F D R gain kE T whole shapes
  have available : ∀ old : Leaf E, Nonempty (LeafWitness input E old originalD (A old) (kS old) (reward old) (T old)) :=
    fun old => leafWitness_exists sourceForests sourceNoTwo input E old originalD originalEpsilon
      (thinR old) (empty old) (ordered old) (upper old) (A old) rfl
      (kS old) (reward old) (reward_lt_k old)
      (T old) (whole old) (shapes old)
  let witnesses := fun old : Leaf E => Classical.choice (available old)
  let fixedT := fun old : Leaf E => (witnesses old).fixedT
  let phases := fun old : Leaf E => (witnesses old).phase
  refine ⟨fixedT, phases, ?_, ?_⟩
  · intro old
    exact ⟨(witnesses old).sparseBound, (witnesses old).caseBound,
      (witnesses old).fixedSteps, (witnesses old).fixedFin, (witnesses old).fixedTrace,
      (witnesses old).fixedTerminal, (witnesses old).fixedStart, (witnesses old).fixedRecorded⟩
  · intro word
    refine ⟨leaf_phase_word_card input E phases, ?_⟩
    intro leaf old N wf ctx nativeMap parentMap
    obtain ⟨originalLegal, native, _nativeLegal, cells, history, valid,
      nativeSame, originalSame, cuts, takes⟩ := (witnesses old).branches leaf.2
    let output := native.run (nativeInitial (F old) d (R old))
    change output.molecule = history.map nativeMap at nativeSame
    change ∀ i : ℕ, i ≤ history.length →
      @Eq N.incidence.CutMolecule ((outputMolecule word leaf).take i)
        ((history.take i).map parentMap) at takes
    let reader := q1217ActualOutputState N wf (A old) true d
    have sourceRestriction : (goodnessContext input word leaf).restriction =
        (goodnessContext input E old).restriction ∩ reader ⁻¹' Branch.cells native := by
      let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d)
        ((E.trace old.1).target_isFull input.full)
      have restriction : (goodnessContext input word leaf).restriction =
          (goodnessContext input E old).restriction ∩ chart.symm ⁻¹' Branch.cells leaf.2 :=
        leaf_phase_word_source_restriction input E phases leaf
      have cellRead : Branch.cells leaf.2 = (reader ∘ chart) ⁻¹' Branch.cells native := cells
      refine restriction.trans
        ((congrArg (fun part => (goodnessContext input E old).restriction ∩ chart.symm ⁻¹' part)
          cellRead).trans ?_)
      ext state
      change (state ∈ (goodnessContext input E old).restriction ∧
        reader (chart (chart.symm state)) ∈ Branch.cells native) ↔
        (state ∈ (goodnessContext input E old).restriction ∧ reader state ∈ Branch.cells native)
      rw [chart.apply_symm_apply state]
    have imageEq : reader '' (goodnessContext input word leaf).restriction = output.restriction := by
      rw [sourceRestriction, Set.image_inter_preimage, ← freeRestriction_image input E old (A old)]
      exact (Branch.run_restriction native (nativeInitial (F old) d (R old))).symm
    obtain ⟨index, refined, profile, profileSame, subset, inventory, allowed, filled⟩ :=
      (witnesses old).decoded native
    let cell := sparseCell (D old) (T old) (kS old) (R old) index
    let refinedOutput := refined.run ⟨q1217TallyComponents (T old), cell⟩
    change output =
      ⟨refinedOutput.molecule, refinedOutput.restriction ∩
        {state | (q1217ActualPrimitivePortCellSplitting (F old)
          (generalCutOutputData_wellFormed N wf (A old) true)
          refinedOutput.molecule d epsilon).Part profile state}⟩ at profileSame
    obtain ⟨_refinedLegal, sound, refinedSubset, _elementary, nativeFour,
      charged, finished, _kept⟩ := (witnesses old).refinerOutputs index refined
    have originalOutput : @Eq N.incidence.CutMolecule (outputMolecule word leaf)
        (history.map parentMap ++ q1217TallyComponents (fixedT old)) := originalSame
    have regular : N.incidence.IsRegular :=
      N.incidence.isRegular_of_isFull ((E.trace old.1).target_isFull input.full)
    have wfF := generalCutOutputData_wellFormed N wf (A old) true
    have fixedAllowed : ∀ X ∈ q1217TallyComponents (fixedT old),
        X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA := by
      intro X memberX
      obtain ⟨sa, memberSa, rfl⟩ := List.mem_map.mp memberX
      rcases (witnesses old).fixedShapes sa memberSa with two | three | four | pairA
      · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff N.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr two)
      · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff N.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr three))
      · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff N.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr four)))
      · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff N.incidence
          wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr pairA)))
    have noThirtyThreeB : ∀ X ∈ outputMolecule word leaf, ¬ X.IsThirtyThreeB := by
      intro X memberX
      rw [originalOutput] at memberX
      rcases List.mem_append.mp memberX with freeX | fixedX
      · obtain ⟨sa, memberSa, rfl⟩ := List.mem_map.mp freeX
        have nativeMember : nativeMap sa ∈ output.molecule := by
          rw [nativeSame]
          exact List.mem_map.mpr ⟨sa, memberSa, rfl⟩
        exact half_terminal_no_thirtyThreeB_of_allowed
          ((piece_readback N wf regular (A old) sa.1 sa.2 (valid sa memberSa).1).2
            (allowed _ nativeMember))
      · exact half_terminal_no_thirtyThreeB_of_allowed (fixedAllowed X fixedX)
    have classified : Classified input word leaf := by
      intro i X atX
      have memberX := List.mem_of_getElem? atX
      rw [originalOutput] at memberX
      rcases List.mem_append.mp memberX with freeX | fixedX
      · obtain ⟨sa, memberSa, rfl⟩ := List.mem_map.mp freeX
        have nativeMember : nativeMap sa ∈ output.molecule := by
          rw [nativeSame]
          exact List.mem_map.mpr ⟨sa, memberSa, rfl⟩
        exact corrected_class_of_allowed (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) (parentMap sa)
          ((piece_readback N wf regular (A old) sa.1 sa.2 (valid sa memberSa).1).2
            (allowed _ nativeMember))
      · exact corrected_class_of_allowed (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X (fixedAllowed X fixedX)
    obtain ⟨positions, goodCountRead⟩ := actual_phase_good_readback input E phases leaf
      (A old) (R old) output history (q1217TallyComponents (fixedT old)) valid nativeSame
      inventory originalOutput takes imageEq
    have outputFour : GoodnessContext.fourCount output.molecule = (T old).fourCount := by
      have moleculeEq := congrArg OperationTree.State.molecule profileSame
      rw [moleculeEq]
      exact nativeFour
    have fourRead : GoodnessContext.fourCount (outputMolecule word leaf) =
        (T old).fourCount + (fixedT old).fourCount := by
      have addFour : GoodnessContext.fourCount
          (history.map parentMap ++ q1217TallyComponents (fixedT old)) =
          GoodnessContext.fourCount (history.map parentMap) +
            GoodnessContext.fourCount (q1217TallyComponents (fixedT old)) := by
        unfold GoodnessContext.fourCount
        rw [List.filter_append, List.length_append]
      have originalFour := (congrArg (fun mol : N.incidence.CutMolecule =>
        GoodnessContext.fourCount mol) originalOutput).trans addFour
      have parentFour : GoodnessContext.fourCount (history.map parentMap) =
          GoodnessContext.fourCount (history.map nativeMap) :=
        parent_four_count N wf regular (A old) history (fun sa memberSa => (valid sa memberSa).1)
      have freeFour : GoodnessContext.fourCount (history.map nativeMap) = (T old).fourCount :=
        (congrArg (fun mol : (F old).incidence.CutMolecule =>
          GoodnessContext.fourCount mol) nativeSame).symm.trans outputFour
      have fixedFour := q1217_actual_tally_context_four_count
        wf.linePathWellFormed wf.parentAcyclic regular (fixedT old)
      exact originalFour.trans (congrArg₂ Nat.add (parentFour.trans freeFour) fixedFour)
    have fixedBudget : (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
        rootCard source + (E.trace old.1).stepCount := by
      have componentBound : (fixedT old).fourCount ≤ N.incidence.bondComponentNumber Finset.univ :=
        (witnesses old).fixedFour.trans (by
          rw [← N.incidence.def128_card_bondComponent, ← Finset.card_univ]
          exact Finset.card_filter_le _ _)
      have rootBudget := q97_actual_prefix_component_empty_budget_of_source_clauses
        source clauseB lifespans (E.trace old.1)
      have roots : source.molecule.data.layers.rootLineNumber = rootCard source := by
        unfold rootCard Proposition97Blueprint.rootCard
        rw [LayerData.linesCrossingAt_top_eq_rootLines]
        rfl
      rw [roots] at rootBudget
      exact (Nat.add_le_add_right componentBound _).trans rootBudget
    have badBudget : badCount word leaf ≤ (T old).fourCount + rootCard source + (E.trace old.1).stepCount := by
      change GoodnessContext.fourCount (outputMolecule word leaf) +
        GoodnessContext.emptyEndCount N.incidence ≤ _
      rw [fourRead]
      omega
    have profileCharged :
        (q1217ActualRefinementChargedPositions (gain old) ctx refinedOutput).card ≤
          (q1217ActualRefinementChargedPositions (gain old) ctx output).card := by
      rw [profileSame]
      exact Finset.card_le_card (q1217_actual_refinement_charged_positions_restrict
        (gain old) ctx refinedOutput.molecule refinedOutput.restriction
        (refinedOutput.restriction ∩
          {state | (q1217ActualPrimitivePortCellSplitting (F old) wfF
            refinedOutput.molecule d epsilon).Part profile state}) Set.inter_subset_left)
    have initialCharged :
        (q1217ActualRefinementChargedPositions (gain old) ctx
          ⟨q1217TallyComponents (T old), cell⟩).card ≤
        goodComponentCount input word leaf +
          (q1217FinalBadIndices (F old) (gain old)
            ({ ctx with restriction := output.restriction } : GoodnessContext d (F old).incidence)
            output.molecule).card := by
      have preserved : (q1217ActualRefinementChargedPositions (gain old) ctx
          ⟨q1217TallyComponents (T old), cell⟩).card ≤
          (q1217ActualRefinementChargedPositions (gain old) ctx refinedOutput).card := charged
      exact (preserved.trans profileCharged).trans
        ((q1217_actual_refinement_charge_count_bound (gain old) ctx output).trans
          (Nat.add_le_add_right goodCountRead _))
    have filledBudget : output.restriction.Nonempty →
        q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode (T old) (kS old))).symm index) = kS old →
        reward old < goodComponentCount input word leaf := by
      intro present fullScore
      exact (filled present fullScore).trans_le (by exact_mod_cast goodCountRead)
    have noneBudget : primitivePortWordCode input originalD constants baseWord old =
        Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data kE)) →
        output.restriction.Nonempty →
          ((q1217FinalBadIndices (F old) (gain old)
            ({ ctx with restriction := output.restriction } : GoodnessContext d (F old).incidence)
            output.molecule).card : ℝ) ≤ constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
      intro none present
      have convex := q1215_actual_thin_band_parent_convex N.incidence
        (thinR old) (empty old) (ordered old)
        (layerSelectionLowestThin N.layers.bounds) (upper old)
      have refinedInFull : refinedOutput.restriction ⊆ R old :=
        refinedSubset.trans Set.inter_subset_left
      have paid := actual_profile_none_exception_budget_of_source_noTwo input sourceNoTwo originalD originalEpsilon
        constants baseWord old (A old) convex refinedOutput.molecule sound
        refinedOutput.restriction refinedInFull finished profile none
      have presentProfile : (q1217ActualPrimitivePortCell (F old) wfF
          refinedOutput.molecule d epsilon refinedOutput.restriction profile).Nonempty := by
        have restrictionEq := congrArg OperationTree.State.restriction profileSame
        simpa only [q1217ActualPrimitivePortCell, restrictionEq] using present
      have profilePaid := (paid presentProfile).2
      have stateEq := profileSame
      change output = _ at stateEq
      rw [stateEq]
      exact profilePaid
    have emptyBudget : output.restriction = ∅ →
        (q1217FinalBadIndices (F old) (gain old)
          ({ ctx with restriction := output.restriction } : GoodnessContext d (F old).incidence)
          output.molecule).card = 0 := by
      intro emptyOutput
      have emptyCell : q1217ActualPrimitivePortCell (F old) wfF
          refinedOutput.molecule d epsilon refinedOutput.restriction profile = ∅ := by
        have restrictionEq := congrArg OperationTree.State.restriction profileSame
        change output.restriction = refinedOutput.restriction ∩
          {state | (q1217ActualPrimitivePortCellSplitting (F old) wfF
            refinedOutput.molecule d epsilon).Part profile state} at restrictionEq
        change refinedOutput.restriction ∩
          {state | (q1217ActualPrimitivePortCellSplitting (F old) wfF
            refinedOutput.molecule d epsilon).Part profile state} = ∅
        exact restrictionEq.symm.trans emptyOutput
      have zero := same_profile_empty_bad_card (F old) wfF refinedOutput.molecule
        epsilon (gain old) refinedOutput.restriction profile emptyCell
      rw [profileSame]
      exact zero
    have ownerFamily : q97ActualProfileOwnerFamily N wf (A old)
        (q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD))
        epsilon (gain old) output := by
      let ownerD : N.incidence.SplittingData d :=
        q1218_actual_prefix_splittingData (E.trace old.1)
          (q97ActualFreeSparseSourceData source.molecule.data originalD)
      have ownerEpsilon : ownerD.eps = epsilon := by
        change originalD.eps = epsilon
        exact originalEpsilon
      have convex := q1215_actual_thin_band_parent_convex N.incidence
        (thinR old) (empty old) (ordered old)
        (layerSelectionLowestThin N.layers.bounds) (upper old)
      have produced := q97_actual_same_profile_owner_family N wf regular
        ((E.trace old.1).target_isFull input.full)
        (q1218_actual_prefix_noTwo (E.trace old.1) sourceNoTwo)
        (A old) convex ownerD epsilon ownerEpsilon refinedOutput.molecule sound
        refinedOutput.restriction (gain old) finished profile
      rw [profileSame]
      simpa only [q1217ActualPrimitivePortCell] using produced
    have legal : leaf.2.Legal (initialState (word.target leaf.1)) := originalLegal
    refine ⟨legal, classified, gainPaidOnce_of_legal input word leaf legal,
      output, Branch.cells native, Branch.cutList native, history, index,
      valid, nativeSame, originalOutput, cells,
      Branch.run_restriction native (nativeInitial (F old) d (R old)),
      Branch.run_molecule native (nativeInitial (F old) d (R old)), cuts,
      imageEq, positions, goodCountRead, fourRead, fixedBudget, badBudget,
      subset, initialCharged, filledBudget, noneBudget, emptyBudget, ownerFamily, noThirtyThreeB⟩

/-- The original owner-family entry projects the SAME strengthened execution once. -/
theorem actual_half_terminal_word_with_profile_owner_family_of_source_clauses
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceForests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source family d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (constants : CombinationConstants) (baseWord : Word source d)
    (kS : Leaf (primitivePortWord input originalD constants baseWord) → ℕ)
    (reward : Leaf (primitivePortWord input originalD constants baseWord) → ℝ)
    (reward_lt_k : ∀ old, reward old < (kS old : ℝ)) :
    let E := primitivePortWord input originalD constants baseWord
    ∀ (thinR : ∀ old : Leaf E, (E.target old.1).layers.Refinement)
      (_empty : ∀ old, (thinR old).deleted = ∅)
      (_ordered : ∀ old a b, (E.target old.1).incidence.Parent a b →
        ((thinR old).thinLayer b).Le ((thinR old).thinLayer a))
      (upper : ∀ old : Leaf E, ThinLayer (E.target old.1).layers.bounds),
    let A := fun old : Leaf E => (thinR old).atomsThinIcc
      (layerSelectionLowestThin (E.target old.1).layers.bounds) (upper old)
    let F := fun old : Leaf E => generalCutOutputData (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) true
    let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) true
      (q1218_actual_prefix_splittingData (E.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD))
    let R := fun old : Leaf E =>
      (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed (A old) true d ∘
        (E.trace old.1).stateTransport) ''
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
            (input.support ∩ originalCell input E old))
    let gain := fun old : Leaf E => q1217ActualOutputGain (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) (inheritedGain E old) true
    let kE := q97PrimitivePortWitnessRhoThreshold source constants
    ∀ (T : ∀ old : Leaf E, (F old).incidence.proposition1217Tally)
      (_whole : ∀ old, (T old).start = Finset.univ)
      (_shapes : ∀ old sa, sa ∈ (T old).steps →
        (F old).incidence.PieceIsTwo sa.1 sa.2 ∨
        (F old).incidence.PieceIsThree sa.1 sa.2 ∨
        (F old).incidence.PieceIsFour sa.1 sa.2 ∨
        (F old).incidence.PieceIsThirtyThreeA sa.1 sa.2),
    ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases ≤
        sparseCaseCost (F old) (T old) (kS old) ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨(A old)ᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = (A old)ᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      Fintype.card (Leaf word) = ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
      ∀ leaf : Leaf word,
        let old := leafPhaseWordBranchEquiv input E phases leaf.1
        let N := E.target old.1
        let wf := (E.trace old.1).target_wellFormed
        let ctx : GoodnessContext d (F old).incidence :=
          ⟨epsilon, R old, (F old).links, (F old).layers⟩
        let nativePiece := fun sa : Finset (F old).incidence.Atom × Finset (F old).incidence.Atom =>
          (CutComponent.remainderOf (F old).incidence sa.1).piece sa.2
        let parentPiece := fun sa : Finset (F old).incidence.Atom × Finset (F old).incidence.Atom =>
          (CutComponent.remainderOf N.incidence
            (Finset.univ \ (A old \ sa.1.map (outputAtomEmbedding N wf (A old) true)))).piece
              (sa.2.map (outputAtomEmbedding N wf (A old) true))
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := epsilon) word leaf ∧
        ∃ nativeOutput : OperationTree.State (F old).incidence (Definition94Variables d (F old).incidence),
        ∃ nativeCells : Set (Definition94Variables d (F old).incidence),
        ∃ nativeCuts : List (ℕ × Finset (F old).incidence.Atom),
        ∃ history : List (Finset (F old).incidence.Atom × Finset (F old).incidence.Atom),
        ∃ index : Fin (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases,
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          nativeOutput.molecule = history.map nativePiece ∧
          @Eq N.incidence.CutMolecule (outputMolecule word leaf)
            (history.map parentPiece ++ q1217TallyComponents (fixedT old)) ∧
          Branch.cells leaf.2 = (q1217ActualOutputState N wf (A old) true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((E.trace old.1).target_isFull input.full)) ⁻¹' nativeCells ∧
          nativeOutput.restriction = R old ∩ nativeCells ∧
          nativeOutput.molecule = nativeCuts.foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.optional (CutComponent.remainderOf (F old).incidence Finset.univ)) ∧
          @Eq (List (ℕ × Finset N.incidence.Atom))
            (phaseLeafCuts input E phases leaf)
            (((@ite (List (ℕ × Finset N.incidence.Atom))
              ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
              (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
              [(0, A old)] []) ++ nativeCuts.map
                (fun cut : ℕ × Finset (F old).incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding N wf (A old) true)))) ++
            Branch.cutList (OperationTree.branchOfCuts N.incidence
              (Definition73RealAssociatedVariables d N.incidence)
              ((fixedT old).steps.map Prod.snd) (history.map parentPiece).length)) ∧
          q1217ActualOutputState N wf (A old) true d ''
            (phaseLeafRestriction input E phases leaf) = nativeOutput.restriction ∧
          (∀ i X, componentAt (F old).incidence nativeOutput.molecule i = some X →
            InitialGainGoodness.Component.IsGood (gain old)
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
              (nativeOutput.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions (gain old) ctx nativeOutput).card ≤
            goodComponentCount input word leaf ∧
          GoodnessContext.fourCount (outputMolecule word leaf) =
            (T old).fourCount + (fixedT old).fourCount ∧
          (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
            rootCard source + (E.trace old.1).stepCount ∧
          badCount word leaf ≤ (T old).fourCount + rootCard source + (E.trace old.1).stepCount ∧
          nativeOutput.restriction ⊆ R old ∩
            {state | (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).Part index state} ∧
          (q1217ActualRefinementChargedPositions (gain old) ctx
            ⟨q1217TallyComponents (T old), R old ∩
              {state | (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).Part index state}⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices (F old) (gain old)
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
                nativeOutput.molecule).card ∧
          (nativeOutput.restriction.Nonempty →
            q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode (T old) (kS old))).symm index) = kS old →
            reward old < goodComponentCount input word leaf) ∧
          (primitivePortWordCode input originalD constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data kE)) →
            nativeOutput.restriction.Nonempty →
              ((q1217FinalBadIndices (F old) (gain old)
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
                nativeOutput.molecule).card : ℝ) ≤
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
          (nativeOutput.restriction = ∅ →
            (q1217FinalBadIndices (F old) (gain old)
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
              nativeOutput.molecule).card = 0) ∧
          q97ActualProfileOwnerFamily N wf (A old)
            (q1218_actual_prefix_splittingData (E.trace old.1)
              (q97ActualFreeSparseSourceData source.molecule.data originalD))
            epsilon (gain old) nativeOutput := by
  intro E thinR empty ordered upper A F D R gain kE T whole shapes
  have result := actual_half_terminal_word_with_profile_owner_family_and_no_thirtyThreeB_of_source_clauses
    sourceForests sourceNoTwo clauseB lifespans input originalD originalEpsilon
    constants baseWord kS reward reward_lt_k thinR empty ordered upper T whole shapes
  obtain ⟨fixedT, phases, cases, final⟩ := result
  refine ⟨fixedT, phases, cases, ?_⟩
  intro word
  obtain ⟨card, leaves⟩ := final
  refine ⟨card, ?_⟩
  intro leaf old N wf ctx nativeMap parentMap
  obtain ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, ownerFamily, _noThirtyThreeB⟩ := leaves leaf
  exact ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, ownerFamily⟩

/-- The original natural entry drops only the full owner-family field from
this SAME completed execution. Its entire public type is unchanged. -/
theorem actual_half_terminal_word_of_source_clauses
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceForests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source family d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (constants : CombinationConstants) (baseWord : Word source d)
    (kS : Leaf (primitivePortWord input originalD constants baseWord) → ℕ)
    (reward : Leaf (primitivePortWord input originalD constants baseWord) → ℝ)
    (reward_lt_k : ∀ old, reward old < (kS old : ℝ)) :
    let E := primitivePortWord input originalD constants baseWord
    ∀ (thinR : ∀ old : Leaf E, (E.target old.1).layers.Refinement)
      (_empty : ∀ old, (thinR old).deleted = ∅)
      (_ordered : ∀ old a b, (E.target old.1).incidence.Parent a b →
        ((thinR old).thinLayer b).Le ((thinR old).thinLayer a))
      (upper : ∀ old : Leaf E, ThinLayer (E.target old.1).layers.bounds),
    let A := fun old : Leaf E => (thinR old).atomsThinIcc
      (layerSelectionLowestThin (E.target old.1).layers.bounds) (upper old)
    let F := fun old : Leaf E => generalCutOutputData (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) true
    let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) true
      (q1218_actual_prefix_splittingData (E.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD))
    let R := fun old : Leaf E =>
      (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed (A old) true d ∘
        (E.trace old.1).stateTransport) ''
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
            (input.support ∩ originalCell input E old))
    let gain := fun old : Leaf E => q1217ActualOutputGain (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) (inheritedGain E old) true
    let kE := q97PrimitivePortWitnessRhoThreshold source constants
    ∀ (T : ∀ old : Leaf E, (F old).incidence.proposition1217Tally)
      (_whole : ∀ old, (T old).start = Finset.univ)
      (_shapes : ∀ old sa, sa ∈ (T old).steps →
        (F old).incidence.PieceIsTwo sa.1 sa.2 ∨
        (F old).incidence.PieceIsThree sa.1 sa.2 ∨
        (F old).incidence.PieceIsFour sa.1 sa.2 ∨
        (F old).incidence.PieceIsThirtyThreeA sa.1 sa.2),
    ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases ≤
        sparseCaseCost (F old) (T old) (kS old) ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨(A old)ᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = (A old)ᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      Fintype.card (Leaf word) = ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
      ∀ leaf : Leaf word,
        let old := leafPhaseWordBranchEquiv input E phases leaf.1
        let N := E.target old.1
        let wf := (E.trace old.1).target_wellFormed
        let ctx : GoodnessContext d (F old).incidence :=
          ⟨epsilon, R old, (F old).links, (F old).layers⟩
        let nativePiece := fun sa : Finset (F old).incidence.Atom × Finset (F old).incidence.Atom =>
          (CutComponent.remainderOf (F old).incidence sa.1).piece sa.2
        let parentPiece := fun sa : Finset (F old).incidence.Atom × Finset (F old).incidence.Atom =>
          (CutComponent.remainderOf N.incidence
            (Finset.univ \ (A old \ sa.1.map (outputAtomEmbedding N wf (A old) true)))).piece
              (sa.2.map (outputAtomEmbedding N wf (A old) true))
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := epsilon) word leaf ∧
        ∃ nativeOutput : OperationTree.State (F old).incidence (Definition94Variables d (F old).incidence),
        ∃ nativeCells : Set (Definition94Variables d (F old).incidence),
        ∃ nativeCuts : List (ℕ × Finset (F old).incidence.Atom),
        ∃ history : List (Finset (F old).incidence.Atom × Finset (F old).incidence.Atom),
        ∃ index : Fin (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).numCases,
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          nativeOutput.molecule = history.map nativePiece ∧
          @Eq N.incidence.CutMolecule (outputMolecule word leaf)
            (history.map parentPiece ++ q1217TallyComponents (fixedT old)) ∧
          Branch.cells leaf.2 = (q1217ActualOutputState N wf (A old) true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((E.trace old.1).target_isFull input.full)) ⁻¹' nativeCells ∧
          nativeOutput.restriction = R old ∩ nativeCells ∧
          nativeOutput.molecule = nativeCuts.foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.optional (CutComponent.remainderOf (F old).incidence Finset.univ)) ∧
          @Eq (List (ℕ × Finset N.incidence.Atom))
            (phaseLeafCuts input E phases leaf)
            (((@ite (List (ℕ × Finset N.incidence.Atom))
              ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
              (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
              [(0, A old)] []) ++ nativeCuts.map
                (fun cut : ℕ × Finset (F old).incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding N wf (A old) true)))) ++
            Branch.cutList (OperationTree.branchOfCuts N.incidence
              (Definition73RealAssociatedVariables d N.incidence)
              ((fixedT old).steps.map Prod.snd) (history.map parentPiece).length)) ∧
          q1217ActualOutputState N wf (A old) true d ''
            (phaseLeafRestriction input E phases leaf) = nativeOutput.restriction ∧
          (∀ i X, componentAt (F old).incidence nativeOutput.molecule i = some X →
            InitialGainGoodness.Component.IsGood (gain old)
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
              (nativeOutput.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions (gain old) ctx nativeOutput).card ≤
            goodComponentCount input word leaf ∧
          GoodnessContext.fourCount (outputMolecule word leaf) =
            (T old).fourCount + (fixedT old).fourCount ∧
          (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
            rootCard source + (E.trace old.1).stepCount ∧
          badCount word leaf ≤ (T old).fourCount + rootCard source + (E.trace old.1).stepCount ∧
          nativeOutput.restriction ⊆ R old ∩
            {state | (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).Part index state} ∧
          (q1217ActualRefinementChargedPositions (gain old) ctx
            ⟨q1217TallyComponents (T old), R old ∩
              {state | (q1217ActualSparseWitnessSplitting (D old) (T old) (kS old)).Part index state}⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices (F old) (gain old)
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
                nativeOutput.molecule).card ∧
          (nativeOutput.restriction.Nonempty →
            q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode (T old) (kS old))).symm index) = kS old →
            reward old < goodComponentCount input word leaf) ∧
          (primitivePortWordCode input originalD constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data kE)) →
            nativeOutput.restriction.Nonempty →
              ((q1217FinalBadIndices (F old) (gain old)
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
                nativeOutput.molecule).card : ℝ) ≤
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
          (nativeOutput.restriction = ∅ →
            (q1217FinalBadIndices (F old) (gain old)
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
              nativeOutput.molecule).card = 0) := by
  intro E thinR empty ordered upper A F D R gain kE T whole shapes
  have result := actual_half_terminal_word_with_profile_owner_family_of_source_clauses
    sourceForests sourceNoTwo clauseB lifespans input originalD originalEpsilon
    constants baseWord kS reward reward_lt_k thinR empty ordered upper T whole shapes
  obtain ⟨fixedT, phases, cases, final⟩ := result
  refine ⟨fixedT, phases, cases, ?_⟩
  intro word
  obtain ⟨card, leaves⟩ := final
  refine ⟨card, ?_⟩
  intro leaf old N wf ctx nativeMap parentMap
  obtain ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget, _ownerFamily⟩ := leaves leaf
  exact ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, emptyBudget⟩

/-- The original qualified entry projects the same natural execution once,
with its original sparse threshold and reward. -/
theorem actual_half_terminal_word
    {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters .regular source)
    (input : QualifiedSourceInput source .regular d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (constants : CombinationConstants) (baseWord : Word source d) :
    let E := primitivePortWord input originalD constants baseWord
    ∀ (thinR : ∀ old : Leaf E, (E.target old.1).layers.Refinement)
      (_empty : ∀ old, (thinR old).deleted = ∅)
      (_ordered : ∀ old a b, (E.target old.1).incidence.Parent a b →
        ((thinR old).thinLayer b).Le ((thinR old).thinLayer a))
      (upper : ∀ old : Leaf E, ThinLayer (E.target old.1).layers.bounds),
    let A := fun old : Leaf E => (thinR old).atomsThinIcc
      (layerSelectionLowestThin (E.target old.1).layers.bounds) (upper old)
    let F := fun old : Leaf E => generalCutOutputData (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) true
    let D := fun old : Leaf E => p1218_actual_output_splittingData (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) true
      (q1218_actual_prefix_splittingData (E.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD))
    let R := fun old : Leaf E =>
      (q1217ActualOutputState (E.target old.1) (E.trace old.1).target_wellFormed (A old) true d ∘
        (E.trace old.1).stateTransport) ''
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
            (input.support ∩ originalCell input E old))
    let gain := fun old : Leaf E => q1217ActualOutputGain (E.target old.1)
      (E.trace old.1).target_wellFormed (A old) (inheritedGain E old) true
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    ∀ (T : ∀ old : Leaf E, (F old).incidence.proposition1217Tally)
      (_whole : ∀ old, (T old).start = Finset.univ)
      (_shapes : ∀ old sa, sa ∈ (T old).steps →
        (F old).incidence.PieceIsTwo sa.1 sa.2 ∨
        (F old).incidence.PieceIsThree sa.1 sa.2 ∨
        (F old).incidence.PieceIsFour sa.1 sa.2 ∨
        (F old).incidence.PieceIsThirtyThreeA sa.1 sa.2),
    ∃ fixedT : ∀ old : Leaf E, (E.target old.1).incidence.proposition1217Tally,
    ∃ phases : ∀ old : Leaf E,
      CutStaged d (.leaf (E.target old.1) (E.trace old.1).target_wellFormed),
      (∀ old, (q1217ActualSparseWitnessSplitting (D old) (T old) k).numCases ≤
        sparseCaseCost (F old) (T old) k ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (D old) (T old) k).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        ∃ fixedSteps : List (UpState (E.target old.1).incidence ×
            Finset (E.target old.1).incidence.Atom),
        ∃ fixedFin : UpState (E.target old.1).incidence,
          (E.target old.1).incidence.ToyUpRun
            (⟨(A old)ᶜ, ∅, ∅⟩ : UpState (E.target old.1).incidence) fixedSteps fixedFin ∧
          fixedFin.remaining = ∅ ∧ (fixedT old).start = (A old)ᶜ ∧
          (fixedT old).steps = (E.target old.1).incidence.proposition1218UpCutSteps fixedSteps) ∧
      let word := leafPhaseWord input E phases
      Fintype.card (Leaf word) = ∑ old : Leaf E, (CutStaged.normalize (phases old)).subCases ∧
      ∀ leaf : Leaf word,
        let old := leafPhaseWordBranchEquiv input E phases leaf.1
        let N := E.target old.1
        let wf := (E.trace old.1).target_wellFormed
        let ctx : GoodnessContext d (F old).incidence :=
          ⟨epsilon, R old, (F old).links, (F old).layers⟩
        let nativePiece := fun sa : Finset (F old).incidence.Atom × Finset (F old).incidence.Atom =>
          (CutComponent.remainderOf (F old).incidence sa.1).piece sa.2
        let parentPiece := fun sa : Finset (F old).incidence.Atom × Finset (F old).incidence.Atom =>
          (CutComponent.remainderOf N.incidence
            (Finset.univ \ (A old \ sa.1.map (outputAtomEmbedding N wf (A old) true)))).piece
              (sa.2.map (outputAtomEmbedding N wf (A old) true))
        leaf.2.Legal (initialState (word.target leaf.1)) ∧
        Classified input word leaf ∧ GainPaidOnce (epsilon := epsilon) word leaf ∧
        ∃ nativeOutput : OperationTree.State (F old).incidence (Definition94Variables d (F old).incidence),
        ∃ nativeCells : Set (Definition94Variables d (F old).incidence),
        ∃ nativeCuts : List (ℕ × Finset (F old).incidence.Atom),
        ∃ history : List (Finset (F old).incidence.Atom × Finset (F old).incidence.Atom),
        ∃ index : Fin (q1217ActualSparseWitnessSplitting (D old) (T old) k).numCases,
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          nativeOutput.molecule = history.map nativePiece ∧
          @Eq N.incidence.CutMolecule (outputMolecule word leaf)
            (history.map parentPiece ++ q1217TallyComponents (fixedT old)) ∧
          Branch.cells leaf.2 = (q1217ActualOutputState N wf (A old) true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((E.trace old.1).target_isFull input.full)) ⁻¹' nativeCells ∧
          nativeOutput.restriction = R old ∩ nativeCells ∧
          nativeOutput.molecule = nativeCuts.foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.optional (CutComponent.remainderOf (F old).incidence Finset.univ)) ∧
          @Eq (List (ℕ × Finset N.incidence.Atom))
            (phaseLeafCuts input E phases leaf)
            (((@ite (List (ℕ × Finset N.incidence.Atom))
              ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
              (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
              [(0, A old)] []) ++ nativeCuts.map
                (fun cut : ℕ × Finset (F old).incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding N wf (A old) true)))) ++
            Branch.cutList (OperationTree.branchOfCuts N.incidence
              (Definition73RealAssociatedVariables d N.incidence)
              ((fixedT old).steps.map Prod.snd) (history.map parentPiece).length)) ∧
          q1217ActualOutputState N wf (A old) true d ''
            (phaseLeafRestriction input E phases leaf) = nativeOutput.restriction ∧
          (∀ i X, componentAt (F old).incidence nativeOutput.molecule i = some X →
            InitialGainGoodness.Component.IsGood (gain old)
              ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
              (nativeOutput.molecule.take i) X →
            ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
                (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions (gain old) ctx nativeOutput).card ≤
            goodComponentCount input word leaf ∧
          GoodnessContext.fourCount (outputMolecule word leaf) =
            (T old).fourCount + (fixedT old).fourCount ∧
          (fixedT old).fourCount + GoodnessContext.emptyEndCount N.incidence ≤
            rootCard source + (E.trace old.1).stepCount ∧
          badCount word leaf ≤ (T old).fourCount + rootCard source + (E.trace old.1).stepCount ∧
          nativeOutput.restriction ⊆ R old ∩
            {state | (q1217ActualSparseWitnessSplitting (D old) (T old) k).Part index state} ∧
          (q1217ActualRefinementChargedPositions (gain old) ctx
            ⟨q1217TallyComponents (T old), R old ∩
              {state | (q1217ActualSparseWitnessSplitting (D old) (T old) k).Part index state}⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices (F old) (gain old)
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
                nativeOutput.molecule).card ∧
          (nativeOutput.restriction.Nonempty →
            q1217SparseWitnessCount ((Fintype.equivFin (q1217ActualSparseWitnessCode (T old) k)).symm index) = k →
            constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) < goodComponentCount input word leaf) ∧
          (primitivePortWordCode input originalD constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data k)) →
            nativeOutput.restriction.Nonempty →
              ((q1217FinalBadIndices (F old) (gain old)
                ({ ctx with restriction := nativeOutput.restriction } : GoodnessContext d (F old).incidence)
                nativeOutput.molecule).card : ℝ) ≤
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) := by
  intro E thinR empty ordered upper A F D R gain k T whole shapes
  have result := actual_half_terminal_word_of_source_clauses
    member.1.2.2.2.2.2.1.1 member.2.noTwoOvSegments
    member.1.2.2.2.2.1 member.1.2.2.1 input originalD originalEpsilon constants baseWord
    (fun _ => k) (fun _ => constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (fun _ => q97_primitive_port_witness_rho_threshold_gt source constants)
    thinR empty ordered upper T whole shapes
  obtain ⟨fixedT, phases, cases, final⟩ := result
  refine ⟨fixedT, phases, cases, ?_⟩
  intro word
  obtain ⟨card, leaves⟩ := final
  refine ⟨card, ?_⟩
  intro leaf old N wf ctx nativeMap parentMap
  obtain ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget, _emptyBudget⟩ := leaves leaf
  exact ⟨legal, classified, paid, nativeOutput, nativeCells, nativeCuts, history, index,
    valid, nativeSame, originalOutput, cells, restriction, nativeRun, cuts, imageEq,
    positions, goodRead, fourRead, fixedBudget, badBudget, subset, initialCharged,
    filledBudget, noneBudget⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
