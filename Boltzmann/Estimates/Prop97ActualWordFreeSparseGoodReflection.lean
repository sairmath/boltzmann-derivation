module

public import Boltzmann.Estimates.Prop97ActualFreeSparseStopping
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssembly
public import Boltzmann.Estimates.Prop97ActualFreeRefinementHistory
public import Boltzmann.Estimates.Prop97ActualFreeOldGoodReflection

/-!
# Corrected-good positions on the actual assembled sparse word

Choose the proved sparse program separately on each old leaf, and assemble
those same staged phases.  The native final restriction is precisely the
image of the new qualified source restriction.  The literal history reader
then keeps every native corrected-good position at the same original index.
The final fixed remainder remains after this prefix.  No Four/EMPTY ledger
or whole-word (9.51) estimate is supplied here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private abbrev Free (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom) :=
  generalCutOutputData N wf A true

private abbrev Variables (d : ℕ) (N : MoleculeData) := Definition94Variables d N.incidence

private def sparseCell {N : MoleculeData} {d : ℕ}
    (D : N.incidence.SplittingData d) (T : N.incidence.proposition1217Tally) (k : ℕ)
    (R : Set (Variables d N)) (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases) :=
  R ∩ {state | (q1217ActualSparseWitnessSplitting D T k).Part index state}

private def nativeContext (N : MoleculeData) (d : ℕ) (epsilon : ℝ)
    (R : Set (Variables d N)) : GoodnessContext d N.incidence :=
  ⟨epsilon, R, N.links, N.layers⟩

private def profileTree (N : MoleculeData) (wf : N.WellFormed)
    (mol : N.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    OperationTree N.incidence (Variables d N) :=
  .split (q1217ActualPrimitivePortCellSplitting N wf mol d epsilon).numCases
    (fun code => {state | (q1217ActualPrimitivePortCellSplitting N wf mol d epsilon).Part code state})
    (fun _ => .leaf)

private def sparseProgram (N : MoleculeData) (wf : N.WellFormed) {d : ℕ}
    (D : N.incidence.SplittingData d) (T : N.incidence.proposition1217Tally) (k : ℕ)
    (epsilon : ℝ) (R : Set (Variables d N))
    (refiner : Fin (q1217ActualSparseWitnessSplitting D T k).numCases →
      OperationTree N.incidence (Variables d N)) : OperationTree N.incidence (Variables d N) :=
  q1217RefinementTreeCompose (OperationTree.ofCuts N.incidence (Variables d N) (T.steps.map Prod.snd) 0)
    (fun _ => OperationTree.split (q1217ActualSparseWitnessSplitting D T k).numCases
      (fun index => {state | (q1217ActualSparseWitnessSplitting D T k).Part index state})
      (fun index => q1217RefinementTreeCompose (refiner index) (fun branch =>
        profileTree N wf (branch.run ⟨q1217TallyComponents T, sparseCell D T k R index⟩).molecule
          d epsilon)))

private def freeInitial (N : MoleculeData) (d : ℕ) (R : Set (Variables d N)) :
    OperationTree.State N.incidence (Variables d N) :=
  ⟨CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ), R⟩

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

private def leafFreeRestriction (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (old : Leaf word)
    (A : Finset (word.target old.1).incidence.Atom) :
    Set (Variables d (Free (word.target old.1) (word.trace old.1).target_wellFormed A)) :=
  (q1217ActualOutputState (word.target old.1) (word.trace old.1).target_wellFormed A true d ∘
      (word.trace old.1).stateTransport) ''
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
      (input.support ∩ originalCell input word old))

private def leafFreeData (word : Word source d) (old : Leaf word)
    (D : source.molecule.data.incidence.SplittingData d)
    (A : Finset (word.target old.1).incidence.Atom) :
    (Free (word.target old.1) (word.trace old.1).target_wellFormed A).incidence.SplittingData d :=
  p1218_actual_output_splittingData (word.target old.1) (word.trace old.1).target_wellFormed A true
    (q1218_actual_prefix_splittingData (word.trace old.1)
      (q97ActualFreeSparseSourceData source.molecule.data D))

private def leafFreeGain (word : Word source d) (old : Leaf word)
    (A : Finset (word.target old.1).incidence.Atom) :=
  q1217ActualOutputGain (word.target old.1) (word.trace old.1).target_wellFormed A
    (inheritedGain word old) true

private theorem leafFreeRestriction_image (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (old : Leaf word)
    (A : Finset (word.target old.1).incidence.Atom) :
    leafFreeRestriction input word old A =
      q1217ActualOutputState (word.target old.1) (word.trace old.1).target_wellFormed A true d ''
        (goodnessContext input word old).restriction := by
  simp only [leafFreeRestriction, goodnessContext, stageMap, Set.image_image,
    Function.comp_def, MeasurableEquiv.apply_symm_apply]

/-- This private record contains only fields extracted from the actual
stopping theorem.  Its program is the literal tally/classifier/refiner/profile
composition, and its phase is that same program's proved actual graft. -/
private structure FreeStoppingWitness (N : MoleculeData) (wf : N.WellFormed) (full : N.IsFull)
    (A : Finset N.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (D : (Free N wf A).incidence.SplittingData d) (R : Set (Variables d (Free N wf A)))
    (gain : InitialGainSet (Free N wf A)) (k : ℕ) (threshold : ℝ) (originalAtoms : ℕ) where
  tally : (Free N wf A).incidence.proposition1217Tally
  whole : tally.start = Finset.univ
  noB : tally.thirtyThreeBCount = 0
  no44 : tally.fortyFourCount = 0
  four : tally.fourCount ≤ (Free N wf A).incidence.bondComponentNumber Finset.univ
  refiner : Fin (q1217ActualSparseWitnessSplitting D tally k).numCases →
    OperationTree (Free N wf A).incidence (Variables d (Free N wf A))
  refinerBound : ∀ index, (refiner index).subCases ≤ 2 ^ Fintype.card (Free N wf A).incidence.Atom
  refinerCertified : ∀ index, SplitCertified (refiner index)
  refinerOutputs : ∀ index, ∀ branch : (refiner index).Branch,
    let cell := sparseCell D tally k R index
    let ctx := nativeContext (Free N wf A) d epsilon cell
    let output := branch.run ⟨q1217TallyComponents tally, cell⟩
    let outputCtx : GoodnessContext d (Free N wf A).incidence :=
      { ctx with restriction := output.restriction }
    branch.Legal ⟨q1217TallyComponents tally, cell⟩ ∧ output.molecule.Sound ∧
    output.restriction ⊆ cell ∧ (∀ X ∈ output.molecule, X.IsElementary) ∧
    GoodnessContext.fourCount output.molecule = tally.fourCount ∧
    (q1217ActualRefinementChargedPositions gain ctx
      ⟨q1217TallyComponents tally, cell⟩).card ≤
        (q1217ActualRefinementChargedPositions gain ctx output).card ∧
    (∀ i X, output.molecule[i]? = some X → X.IsThirtyThreeA →
      ∀ n n', X.atoms = {n, n'} → (Free N wf A).incidence.OvParent n n' →
        ¬ (Free N wf A).incidence.PrimitivePair (Free N wf A).layers n n' →
        InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
    (∃ position : ℕ → ℕ, StrictMono position ∧ ∀ j Y,
      (q1217TallyComponents tally)[j]? = some Y →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents tally).take j) Y →
      ∃ Z, output.molecule[position j]? = some Z ∧
        InitialGainGoodness.Component.IsGood gain outputCtx
          (output.molecule.take (position j)) Z)
  sparseBound : (q1217ActualSparseWitnessSplitting D tally k).numCases ≤
    (tally.start.card * (30 * (Free N wf A).incidence.atomCount ^ 3 *
      (Free N wf A).incidence.portCount ^ 3) + 1) ^ k
  inventory : ∀ native : (sparseProgram (Free N wf A)
      (generalCutOutputData_wellFormed N wf A true) D tally k epsilon R refiner).Branch,
    ∀ X ∈ (native.run (freeInitial (Free N wf A) d R)).molecule,
      X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour
  decoded : ∀ native : (sparseProgram (Free N wf A)
      (generalCutOutputData_wellFormed N wf A true) D tally k epsilon R refiner).Branch,
    ∃ index : Fin (q1217ActualSparseWitnessSplitting D tally k).numCases,
    ∃ refined : (refiner index).Branch,
      let refinedOutput := refined.run ⟨q1217TallyComponents tally, sparseCell D tally k R index⟩
      ∃ profile : Fin (q1217ActualPrimitivePortCellSplitting (Free N wf A)
          (generalCutOutputData_wellFormed N wf A true) refinedOutput.molecule d epsilon).numCases,
      (native.run (freeInitial (Free N wf A) d R)) =
        ⟨refinedOutput.molecule, refinedOutput.restriction ∩
          {state | (q1217ActualPrimitivePortCellSplitting (Free N wf A)
            (generalCutOutputData_wellFormed N wf A true)
            refinedOutput.molecule d epsilon).Part profile state}⟩ ∧
      (native.run (freeInitial (Free N wf A) d R)).restriction ⊆ sparseCell D tally k R index ∧
      ((native.run (freeInitial (Free N wf A) d R)).restriction.Nonempty →
        q1217SparseWitnessCount
          ((Fintype.equivFin (q1217ActualSparseWitnessCode tally k)).symm index) = k →
        threshold < ((q1217ActualRefinementGoodPositions gain
          (nativeContext (Free N wf A) d epsilon R)
          (native.run (freeInitial (Free N wf A) d R))).card : ℝ))
  phase : CutStaged d (.leaf N wf)
  exactCases : (CutStaged.normalize phase).subCases =
    (sparseProgram (Free N wf A) (generalCutOutputData_wellFormed N wf A true)
      D tally k epsilon R refiner).subCases
  caseBound : (CutStaged.normalize phase).subCases ≤
    (q1217ActualSparseWitnessSplitting D tally k).numCases * 8 ^ originalAtoms
  certified : SplitCertified (CutStaged.normalize phase)
  branches : ∀ branch : (CutStaged.normalize phase).Branch,
    branch.Legal (initialState (d := d) N) ∧
      ∃ native : (sparseProgram (Free N wf A) (generalCutOutputData_wellFormed N wf A true)
          D tally k epsilon R refiner).Branch,
        native.Legal (freeInitial (Free N wf A) d R) ∧
        Branch.cells branch =
          (q1217ActualOutputState N wf A true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹' Branch.cells native ∧
        Branch.cutList branch =
          (if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then [(0, A)] else []) ++
            (Branch.cutList native).map
              (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))

private abbrev LeafWitness (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (old : Leaf word)
    (D : source.molecule.data.incidence.SplittingData d)
    (A : Finset (word.target old.1).incidence.Atom) (constants : CombinationConstants) :=
  FreeStoppingWitness (word.target old.1) (word.trace old.1).target_wellFormed
    ((word.trace old.1).target_isFull input.full) A d epsilon (leafFreeData word old D A)
    (leafFreeRestriction input word old A) (leafFreeGain word old A)
    (q97PrimitivePortWitnessRhoThreshold source constants)
    (constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (Fintype.card source.molecule.data.incidence.Atom)

private theorem leafWitness_exists (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (D : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : D.eps = epsilon) (A : Finset (word.target old.1).incidence.Atom)
    (constants : CombinationConstants) : Nonempty (LeafWitness input word old D A constants) := by
  obtain ⟨_epsilon, T, whole, noB, no44, four, _shapes, result⟩ :=
    actual_leaf_free_sparse_stopping parameters member input word old D epsilonRead A constants
  obtain ⟨sparseBound, _unfilled, refiner, refinerInfo, continuations⟩ := result
  obtain ⟨nativeInfo, phaseInfo⟩ := continuations
  obtain ⟨phase, exactCases, caseBound, certified, branches⟩ := phaseInfo
  refine ⟨{
    tally := T
    whole := whole
    noB := noB
    no44 := no44
    four := four
    refiner := refiner
    refinerBound := fun index => (refinerInfo index).1
    refinerCertified := fun index => (refinerInfo index).2.1
    refinerOutputs := fun index => (refinerInfo index).2.2
    sparseBound := sparseBound
    inventory := ?_
    decoded := ?_
    phase := phase
    exactCases := exactCases
    caseBound := caseBound
    certified := certified
    branches := ?_ }⟩
  · intro native X belongs
    obtain ⟨_index, _refined, _profile, _same, _subset, small, _allowed, _filled⟩ := nativeInfo native
    exact small X belongs
  · intro native
    obtain ⟨index, refined, profile, same, subset, _small, _allowed, filled⟩ := nativeInfo native
    refine ⟨index, refined, profile, same, subset, ?_⟩
    dsimp only [nativeContext, q1217ActualRefinementGoodPositions, freeInitial, Free,
      leafFreeRestriction, leafFreeGain] at filled ⊢
    exact filled
  · intro branch
    obtain ⟨legal, native, nativeLegal, cells, cuts⟩ := branches branch
    refine ⟨legal, native, nativeLegal, cells, ?_⟩
    dsimp only [sparseProgram, profileTree, sparseCell, leafFreeRestriction, leafFreeData,
      Free, Variables] at cuts ⊢
    by_cases nonempty : (Finset.univ : Finset (word.target old.1).incidence.Atom) ≠ ∅
    · simp only [ite_eq_left nonempty] at cuts ⊢
      exact cuts
    · simp only [ite_eq_right nonempty] at cuts ⊢
      exact cuts

private def chooseLeafWitness (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (old : Leaf word) (D : source.molecule.data.incidence.SplittingData d)
    (epsilonRead : D.eps = epsilon) (A : Finset (word.target old.1).incidence.Atom)
    (constants : CombinationConstants) : LeafWitness input word old D A constants :=
  Classical.choice (leafWitness_exists parameters member input word old D epsilonRead A constants)

private abbrev witnessProgram (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (old : Leaf word)
    (D : source.molecule.data.incidence.SplittingData d)
    (A : Finset (word.target old.1).incidence.Atom) (constants : CombinationConstants)
    (witness : LeafWitness input word old D A constants) :=
  sparseProgram (Free (word.target old.1) (word.trace old.1).target_wellFormed A)
    (generalCutOutputData_wellFormed (word.target old.1) (word.trace old.1).target_wellFormed A true)
    (leafFreeData word old D A) witness.tally (q97PrimitivePortWitnessRhoThreshold source constants)
    epsilon (leafFreeRestriction input word old A) witness.refiner

private theorem assembledWitness_reflection
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (D : source.molecule.data.incidence.SplittingData d)
    (selection : ∀ old : Leaf word, Finset (word.target old.1).incidence.Atom)
    (constants : CombinationConstants)
    (witnesses : ∀ old : Leaf word, LeafWitness input word old D (selection old) constants) :
    let phases := fun old => (witnesses old).phase
    let assembled := leafPhaseWord input word phases
    ∀ leaf : Leaf assembled,
      let old := leafPhaseWordBranchEquiv input word phases leaf.1
      let N := word.target old.1
      let wf := (word.trace old.1).target_wellFormed
      let A := selection old
      let F := Free N wf A
      let R := leafFreeRestriction input word old A
      let gain := leafFreeGain word old A
      let ctx := nativeContext F d epsilon R
      ∃ native : (witnessProgram input word old D A constants (witnesses old)).Branch,
        let output := native.run (freeInitial F d R)
        native.Legal (freeInitial F d R) ∧
        Branch.cells leaf.2 =
          (q1217ActualOutputState N wf A true d ∘
            definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              ((word.trace old.1).target_isFull input.full)) ⁻¹' Branch.cells native ∧
        Branch.cutList leaf.2 =
          List.append
            (if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then [(0, A)] else [])
            ((Branch.cutList native).map
              (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) ∧
        q1217ActualOutputState N wf A true d ''
          (goodnessContext input assembled leaf).restriction = output.restriction ∧
        (∀ (i : ℕ) (X : F.incidence.CutComponent),
          List.get?Internal output.molecule i = some X →
          InitialGainGoodness.Component.IsGood gain
            ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
            (output.molecule.take i) X →
          ∃ originalX : (assembled.target leaf.1).incidence.CutComponent,
            List.get?Internal (outputMolecule assembled leaf) i = some originalX ∧
            InitialGainGoodness.Component.IsGood (inheritedGain assembled leaf)
              (goodnessContext input assembled leaf) ((outputMolecule assembled leaf).take i) originalX) ∧
        (q1217ActualRefinementGoodPositions gain ctx output).card ≤
          goodComponentCount input assembled leaf := by
  intro phases assembled leaf old N wf A F R gain ctx
  obtain ⟨_originalLegal, native, nativeLegal, cells, cuts⟩ := (witnesses old).branches leaf.2
  let output := native.run (freeInitial F d R)
  let reader := q1217ActualOutputState N wf A true d
  have sourceRestriction : (goodnessContext input assembled leaf).restriction =
      (goodnessContext input word old).restriction ∩ reader ⁻¹' Branch.cells native := by
    have restriction := leaf_phase_word_source_restriction input word phases leaf
    dsimp only [reader, assembled, leafPhaseWord, leafPhaseWordBranchEquiv, old, N, wf, A] at restriction cells ⊢
    rw [restriction, cells]
    ext state
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d)
      ((word.trace old.1).target_isFull input.full)
    change (state ∈ (goodnessContext input word old).restriction ∧
      reader (chart (chart.symm state)) ∈ Branch.cells native) ↔
      (state ∈ (goodnessContext input word old).restriction ∧ reader state ∈ Branch.cells native)
    rw [chart.apply_symm_apply state]
  have imageEq : reader '' (goodnessContext input assembled leaf).restriction = output.restriction := by
    rw [sourceRestriction, Set.image_inter_preimage, ← leafFreeRestriction_image input word old A]
    exact (Branch.run_restriction native (freeInitial F d R)).symm
  have nativeContextEq :
      ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence) =
        (⟨epsilon, reader '' (goodnessContext input assembled leaf).restriction,
          F.links, F.layers⟩ : GoodnessContext d F.incidence) := by
    rw [imageEq]
    rfl
  obtain ⟨steps, valid, nativeSame, _parentSame, takes, atIndex⟩ :=
    actual_free_refinement_history N wf A native R nativeLegal
  let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
  let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf F.incidence sa.1).piece sa.2
  change output.molecule = steps.map nativePiece at nativeSame
  let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf N.incidence
      (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode)
  let mappedParentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf N.incidence
      (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
      (sa.2.map (outputAtomEmbedding N wf A true))
  have pieceRead : mappedParentPiece = parentPiece := by
    funext sa
    dsimp only [mappedParentPiece, parentPiece]
    simp only [Finset.map_eq_image]; rfl
  let originalFold :=
    ((if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then [(0, A)] else []) ++
      (Branch.cutList native).map (fun cut : ℕ × Finset F.incidence.Atom =>
        (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))).foldl
      (fun (mol : N.incidence.CutMolecule) (cut : ℕ × Finset N.incidence.Atom) =>
        CutMolecule.cutAt mol cut.1 cut.2)
      (CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ))
  have originalRun : outputMolecule assembled leaf = originalFold := by
    dsimp only [outputMolecule, Proposition97Blueprint.outputMolecule,
      assembled, leafPhaseWord, leafPhaseWordBranchEquiv, old, N] at cuts ⊢
    rw [Branch.run_molecule, cuts]
    rfl
  have positions : ∀ i X, output.molecule[i]? = some X →
      InitialGainGoodness.Component.IsGood gain
        ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
        (output.molecule.take i) X →
      ∃ originalX, (outputMolecule assembled leaf)[i]? = some originalX ∧
        InitialGainGoodness.Component.IsGood (inheritedGain assembled leaf)
          (goodnessContext input assembled leaf) ((outputMolecule assembled leaf).take i) originalX := by
    intro i X nativeAt good
    have bound : i < steps.length := by
      have initialBound := (List.getElem?_eq_some_iff.mp nativeAt).1
      simpa only [nativeSame, List.length_map] using initialBound
    let sa := steps[i]'bound
    have atStep : steps[i]? = some sa := List.getElem?_eq_getElem bound
    have sameX : X = nativePiece sa := Option.some.inj (nativeAt.symm.trans (atIndex i sa atStep).1)
    subst X
    have inside := (valid sa (List.mem_of_getElem? atStep)).1
    have harmless := (witnesses old).inventory native (nativePiece sa) (List.mem_of_getElem? nativeAt)
    have sourceAt : (outputMolecule assembled leaf)[i]? = some (parentPiece sa) := by
      have mappedAt : originalFold[i]? = some (mappedParentPiece sa) := (atIndex i sa atStep).2
      rw [← originalRun] at mappedAt
      rw [pieceRead] at mappedAt
      dsimp only [assembled, leafPhaseWord, leafPhaseWordBranchEquiv, old, N] at mappedAt ⊢
      exact mappedAt
    have sourceTake : (outputMolecule assembled leaf).take i = (steps.map parentPiece).take i := by
      have mappedTake : originalFold.take i = (steps.take i).map mappedParentPiece :=
        (takes i (Nat.le_of_lt bound)).2
      rw [← originalRun] at mappedTake
      rw [pieceRead, List.map_take] at mappedTake
      dsimp only [assembled, leafPhaseWord, leafPhaseWordBranchEquiv, old, N] at mappedTake ⊢
      exact mappedTake
    refine ⟨parentPiece sa, sourceAt, ?_⟩
    dsimp only [assembled, leafPhaseWord, leafPhaseWordBranchEquiv, old, N] at nativeContextEq good sourceAt sourceTake ⊢
    rw [nativeContextEq, nativeSame] at good
    rcases good with oldGood | ⟨shape, marked⟩
    · rcases oldGood with three | pairA | pairB | fortyFour | four
      · have reflected := q97_actual_leaf_free_old_good_three input assembled leaf A
          steps i sa.1 sa.2 atStep inside three
        change (goodnessContext input assembled leaf).IsGoodThree
          ((steps.map parentPiece).take i) (parentPiece sa) at reflected
        exact Or.inl (Or.inl (sourceTake.symm ▸ reflected))
      · have reflected := q97_actual_leaf_free_old_good_thirtyThreeA input assembled leaf A
          steps i sa.1 sa.2 atStep inside pairA
        exact Or.inl (Or.inr (Or.inl reflected))
      · exact (harmless.2.1 pairB.1).elim
      · exact (harmless.2.2 fortyFour.1).elim
      · have reflected := q97_actual_leaf_free_old_good_four input assembled leaf A
          steps i sa.1 sa.2 atStep inside four
        change (goodnessContext input assembled leaf).IsGoodFour
          ((steps.map parentPiece).take i) (parentPiece sa) at reflected
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (sourceTake.symm ▸ reflected)))))
    · exact (q97_actual_leaf_free_marked_component_good input assembled leaf A
        sa.1 sa.2 shape marked i sourceAt).2.2
  refine ⟨native, nativeLegal, cells, cuts, imageEq, positions, ?_⟩
  let indices := (List.range (outputMolecule assembled leaf).length).filter fun i =>
    decide (∃ X, (outputMolecule assembled leaf)[i]? = some X ∧
      InitialGainGoodness.Component.IsGood (inheritedGain assembled leaf)
        (goodnessContext input assembled leaf) ((outputMolecule assembled leaf).take i) X)
  have subset : q1217ActualRefinementGoodPositions gain ctx output ⊆ indices.toFinset := by
    intro i member
    dsimp only [q1217ActualRefinementGoodPositions] at member
    obtain ⟨_inRange, X, nativeAt, good⟩ := Finset.mem_filter.mp member
    obtain ⟨originalX, sourceAt, reflected⟩ := positions i X nativeAt good
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp sourceAt).1, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨originalX, sourceAt, reflected⟩
  have cardinal := Finset.card_le_card subset
  have nodup : indices.Nodup := List.nodup_range.filter _
  rw [List.toFinset_card_of_nodup nodup] at cardinal
  exact cardinal

/-- Assemble the actual per-leaf sparse programs and retain their SAME
corrected-good positions at the original qualified output indices.  In a
nonempty filled cell, the resulting source good-component count exceeds
the SAME original corrected-rho threshold.  Every witness below is produced
internally from the original parameters and support. -/
theorem actual_word_free_sparse_good_reflection
    (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (D : source.molecule.data.incidence.SplittingData d) (epsilonRead : D.eps = epsilon)
    (selection : ∀ old : Leaf word, Finset (word.target old.1).incidence.Atom)
    (constants : CombinationConstants) :
    let N := fun old : Leaf word => word.target old.1
    let wf := fun old : Leaf word => (word.trace old.1).target_wellFormed
    let F := fun old : Leaf word => generalCutOutputData (N old) (wf old) (selection old) true
    let freeD := fun old : Leaf word => p1218_actual_output_splittingData
      (N old) (wf old) (selection old) true
      (q1218_actual_prefix_splittingData (word.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data D))
    let R := fun old : Leaf word =>
      (q1217ActualOutputState (N old) (wf old) (selection old) true d ∘
        (word.trace old.1).stateTransport) ''
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
          (input.support ∩ originalCell input word old))
    let gain := fun old : Leaf word => q1217ActualOutputGain
      (N old) (wf old) (selection old) (inheritedGain word old) true
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    ∃ tally : ∀ old : Leaf word, (F old).incidence.proposition1217Tally,
    ∃ refiner : ∀ old : Leaf word,
      Fin (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases →
        OperationTree (F old).incidence (Definition94Variables d (F old).incidence),
    ∃ phases : ∀ old : Leaf word, CutStaged d (.leaf (N old) (wf old)),
      let program := fun old : Leaf word => q1217RefinementTreeCompose
        (OperationTree.ofCuts (F old).incidence (Definition94Variables d (F old).incidence)
          ((tally old).steps.map Prod.snd) 0)
        (fun _ => OperationTree.split
          (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases
          (fun index : Fin (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases =>
            {state | (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).Part index state})
          (fun index : Fin (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases =>
            q1217RefinementTreeCompose (refiner old index) (fun branch : (refiner old index).Branch =>
            let output : OperationTree.State (F old).incidence
                (Definition94Variables d (F old).incidence) := branch.run ⟨q1217TallyComponents (tally old),
              R old ∩ {state | (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).Part index state}⟩
            OperationTree.split
              (q1217ActualPrimitivePortCellSplitting (F old)
                (generalCutOutputData_wellFormed (N old) (wf old) (selection old) true)
                output.molecule d epsilon).numCases
              (fun profile : Fin (q1217ActualPrimitivePortCellSplitting (F old)
                  (generalCutOutputData_wellFormed (N old) (wf old) (selection old) true)
                  output.molecule d epsilon).numCases => {state | (q1217ActualPrimitivePortCellSplitting (F old)
                (generalCutOutputData_wellFormed (N old) (wf old) (selection old) true)
                output.molecule d epsilon).Part profile state}) (fun _ => .leaf))))
      let assembled := leafPhaseWord input word phases
      (∀ old : Leaf word,
        (tally old).start = Finset.univ ∧ (tally old).thirtyThreeBCount = 0 ∧
        (tally old).fortyFourCount = 0 ∧
        (tally old).fourCount ≤ (F old).incidence.bondComponentNumber Finset.univ ∧
        (∀ index : Fin (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases,
          (refiner old index).subCases ≤ 2 ^ Fintype.card (F old).incidence.Atom ∧
          SplitCertified (refiner old index) ∧
          ∀ branch : (refiner old index).Branch,
            let cell := R old ∩
              {state | (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).Part index state}
            let cellCtx : GoodnessContext d (F old).incidence :=
              ⟨epsilon, cell, (F old).links, (F old).layers⟩
            let refined : OperationTree.State (F old).incidence
                (Definition94Variables d (F old).incidence) :=
              branch.run ⟨q1217TallyComponents (tally old), cell⟩
            let outputCtx : GoodnessContext d (F old).incidence :=
              { cellCtx with restriction := refined.restriction }
            branch.Legal ⟨q1217TallyComponents (tally old), cell⟩ ∧ refined.molecule.Sound ∧
            refined.restriction ⊆ cell ∧ (∀ X ∈ refined.molecule, X.IsElementary) ∧
            GoodnessContext.fourCount refined.molecule = (tally old).fourCount ∧
            (q1217ActualRefinementChargedPositions (gain old) cellCtx
              ⟨q1217TallyComponents (tally old), cell⟩).card ≤
                (q1217ActualRefinementChargedPositions (gain old) cellCtx refined).card ∧
            (∀ i X, refined.molecule[i]? = some X → X.IsThirtyThreeA →
              ∀ n n', X.atoms = {n, n'} → (F old).incidence.OvParent n n' →
                ¬ (F old).incidence.PrimitivePair (F old).layers n n' →
                InitialGainGoodness.Component.IsGood (gain old) outputCtx
                  (refined.molecule.take i) X) ∧
            (∃ position : ℕ → ℕ, StrictMono position ∧ ∀ j Y,
              (q1217TallyComponents (tally old))[j]? = some Y →
              InitialGainGoodness.Component.IsGood (gain old) cellCtx
                ((q1217TallyComponents (tally old)).take j) Y →
              ∃ Z, refined.molecule[position j]? = some Z ∧
                InitialGainGoodness.Component.IsGood (gain old) outputCtx
                  (refined.molecule.take (position j)) Z)) ∧
        (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases ≤
          ((tally old).start.card * (30 * (F old).incidence.atomCount ^ 3 *
            (F old).incidence.portCount ^ 3) + 1) ^ k ∧
        (CutStaged.normalize (phases old)).subCases = (program old).subCases ∧
        (CutStaged.normalize (phases old)).subCases ≤
          (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases *
            8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
        SplitCertified (CutStaged.normalize (phases old))) ∧
      ∀ leaf : Leaf assembled,
        let old := leafPhaseWordBranchEquiv input word phases leaf.1
        let ctx : GoodnessContext d (F old).incidence :=
          ⟨epsilon, R old, (F old).links, (F old).layers⟩
        ∃ native : (program old).Branch,
          let initial : OperationTree.State (F old).incidence (Definition94Variables d (F old).incidence) :=
            ⟨CutMolecule.optional (CutComponent.remainderOf (F old).incidence Finset.univ), R old⟩
          let output : OperationTree.State (F old).incidence
              (Definition94Variables d (F old).incidence) := native.run initial
          native.Legal initial ∧
          Branch.cells leaf.2 =
            (q1217ActualOutputState (N old) (wf old) (selection old) true d ∘
              definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                ((word.trace old.1).target_isFull input.full)) ⁻¹' Branch.cells native ∧
          Branch.cutList leaf.2 =
            (@ite (List (ℕ × Finset (word.target old.1).incidence.Atom))
              ((Finset.univ : Finset (word.target old.1).incidence.Atom) ≠ ∅)
              (Classical.propDecidable
                ((Finset.univ : Finset (word.target old.1).incidence.Atom) ≠ ∅))
              [(0, selection old)] []) ++
              (Branch.cutList native).map
                (fun cut : ℕ × Finset (F old).incidence.Atom =>
                  (cut.1, cut.2.map (outputAtomEmbedding (N old) (wf old) (selection old) true))) ∧
          q1217ActualOutputState (N old) (wf old) (selection old) true d ''
            (goodnessContext input assembled leaf).restriction = output.restriction ∧
          (∀ (i : ℕ) (X : (F old).incidence.CutComponent),
            List.get?Internal output.molecule i = some X →
            InitialGainGoodness.Component.IsGood (gain old)
              ({ ctx with restriction := output.restriction } : GoodnessContext d (F old).incidence)
              (output.molecule.take i) X →
            ∃ originalX : (assembled.target leaf.1).incidence.CutComponent,
              List.get?Internal (outputMolecule assembled leaf) i = some originalX ∧
              InitialGainGoodness.Component.IsGood (inheritedGain assembled leaf)
                (goodnessContext input assembled leaf) ((outputMolecule assembled leaf).take i) originalX) ∧
          (q1217ActualRefinementGoodPositions (gain old) ctx output).card ≤
            goodComponentCount input assembled leaf ∧
          ∃ index : Fin (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases,
          ∃ refined : (refiner old index).Branch,
            let refinedOutput : OperationTree.State (F old).incidence
                (Definition94Variables d (F old).incidence) :=
              refined.run ⟨q1217TallyComponents (tally old), R old ∩
                {state | (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).Part index state}⟩
            ∃ profile : Fin (q1217ActualPrimitivePortCellSplitting (F old)
                (generalCutOutputData_wellFormed (N old) (wf old) (selection old) true)
                refinedOutput.molecule d epsilon).numCases,
            output = ⟨refinedOutput.molecule, refinedOutput.restriction ∩
              {state | (q1217ActualPrimitivePortCellSplitting (F old)
                (generalCutOutputData_wellFormed (N old) (wf old) (selection old) true)
                refinedOutput.molecule d epsilon).Part profile state}⟩ ∧
            output.restriction ⊆ R old ∩
              {state | (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).Part index state} ∧
            (output.restriction.Nonempty →
              q1217SparseWitnessCount
                ((Fintype.equivFin (q1217ActualSparseWitnessCode (tally old) k)).symm index) = k →
              constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) <
                (goodComponentCount input assembled leaf : ℝ)) := by
  intro N wf F freeD R gain k
  let witnesses := fun old : Leaf word =>
    chooseLeafWitness parameters member input word old D epsilonRead (selection old) constants
  let phases := fun old : Leaf word => (witnesses old).phase
  refine ⟨fun old => (witnesses old).tally, fun old => (witnesses old).refiner, phases, ?_⟩
  intro program assembled
  constructor
  · intro old
    exact ⟨(witnesses old).whole, (witnesses old).noB, (witnesses old).no44,
      (witnesses old).four,
      fun index => ⟨(witnesses old).refinerBound index, (witnesses old).refinerCertified index,
        (witnesses old).refinerOutputs index⟩, (witnesses old).sparseBound,
      (witnesses old).exactCases, (witnesses old).caseBound, (witnesses old).certified⟩
  · intro leaf old ctx
    obtain ⟨native, legal, cells, cuts, imageEq, positions, count⟩ :=
      assembledWitness_reflection input word D selection constants witnesses leaf
    refine ⟨native, legal, cells, ?_, imageEq, positions, count, ?_⟩
    · dsimp only [N, wf, phases, old, leafPhaseWordBranchEquiv] at cuts ⊢
      by_cases nonempty : (Finset.univ : Finset (word.target old.1).incidence.Atom) ≠ ∅
      · dsimp only [phases, old, leafPhaseWordBranchEquiv] at nonempty
        simp only [ite_eq_left nonempty] at cuts ⊢
        exact cuts
      · dsimp only [phases, old, leafPhaseWordBranchEquiv] at nonempty
        simp only [ite_eq_right nonempty] at cuts ⊢
        exact cuts
    · obtain ⟨index, refined, profile, same, subset, filled⟩ := (witnesses old).decoded native
      refine ⟨index, refined, profile, same, subset, ?_⟩
      intro present capped
      exact (filled present capped).trans_le (by exact_mod_cast count)

end
end Boltzmann.HardSphere.Proposition97Qualified
