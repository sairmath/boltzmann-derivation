module

public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileAssembledWord
public import Boltzmann.Estimates.Prop1217ActualSparseInitialChargeDichotomyNoFortyFour
public import Boltzmann.Estimates.Prop97ActualFreeSparseStopping
public import Boltzmann.Estimates.Prop97ActualSomeEmptySupportCharge
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileGoodLedger
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileGainLedger
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
# Sparse cells before the actual SOME owner refiner

The supplied actual tally is executed once. Its native coarse cell is first
partitioned by the real sparse witness classifier. Each resulting cell then
has one finite Ov refinement and one primitive profile, selected together by
the published owner producer. Initial charges refer to this new sparse cell,
so their transport does not shrink an earlier coarse charge inequality.

The packet keeps the actual native program, its literal completed parent
phase and the full owner family of each same output. Numerical case payment
and assembly on the original physical word are separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sparse_free_time_domain (N : LabeledMolecule)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d N.data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain N.data.layers tau) :
    (q1217ActualOutputState N.data N.wellFormed A true d state).2 ∈
      definition73RealAssociatedTimeDomain (q97ActualNonweakProfileNative N A).layers tau := by
  have whole : state.2 ∈ definition73RealAssociatedTimeDomain
      (MoleculeData.GeneralCutData.generalCutData N.data N.wellFormed A).layers tau := by
    refine ⟨domain.1, ?_⟩
    intro parent child relation
    have chain := Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutParent.generalCutRaw_parent_original_transGen
      N.wellFormed.linePathWellFormed
      N.wellFormed.parentAcyclic A parent child relation
    clear relation
    induction chain with
    | single step => exact domain.2 _ _ step
    | tail _ step ih => exact (domain.2 _ _ step).trans ih
  exact (generalCutOutputRealization N.data N.wellFormed A true).pullbackRealAtomTimes_mem_realAssociatedTimeDomain
    tau state.2 whole

private theorem sparse_source_output_contact {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    {factorFamily : Family} {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d D.eps)
    (A : Finset N.data.incidence.Atom)
    (point : Definition73RealAssociatedVariables d M.data.incidence) (member : point ∈ input.support) :
    ∀ atom, q1217ActualOutputState N.data N.wellFormed A true d
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point)) ∈
      ((generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
        atom).definition73RegularContactStateSet D.eps := by
  let state := trace.stateTransport
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point)
  let prefixD := q1218_actual_prefix_splittingData trace D
  let physical := q1217PhysicalStateData prefixD state
  let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true physical
  have physicalRead : ((fun edge => (physical.x edge, physical.v edge)), physical.t) = state := by
    apply Prod.ext
    · funext edge
      exact Prod.eta _
    · rfl
  have parentContact := q1218_actual_prefix_regularContact trace input.presentations D.eps
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point)
    member.2 N.wellFormed.definition73AtomBranchPresentationFamily
  have physicalContact : ∀ atom, ((fun edge => (physical.x edge, physical.v edge)), physical.t) ∈
      (N.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
        physical.eps := by
    intro atom
    exact (congrArg (fun state => state ∈
      (N.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
        D.eps) physicalRead).mpr (parentContact atom)
  have read := q1217_actual_output_regularContact N.data N.wellFormed A true physical
    N.wellFormed.definition73AtomBranchPresentationFamily physicalContact
    (generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
  have nativeRead : ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t) =
      q1217ActualOutputState N.data N.wellFormed A true d state :=
    (q1217_actual_output_state_self N.data N.wellFormed A true physical).symm.trans
      (congrArg (q1217ActualOutputState N.data N.wellFormed A true d) physicalRead)
  intro atom
  exact (congrArg (fun state => state ∈
    ((generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
      atom).definition73RegularContactStateSet D.eps) nativeRead).mp (read atom)

private theorem sparse_source_output_domain {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    {factorFamily : Family} {d : ℕ} (D : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d D.eps)
    (A : Finset N.data.incidence.Atom)
    (point : Definition73RealAssociatedVariables d M.data.incidence) (member : point ∈ input.support) :
    (q1217ActualOutputState N.data N.wellFormed A true d
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point))).2 ∈
      definition73RealAssociatedTimeDomain (q97ActualNonweakProfileNative N A).layers input.tau := by
  have originalDomain : point.2 ∈ definition73RealAssociatedTimeDomain M.data.layers input.tau := by
    by_contra outside
    have zero : input.originalPlusQ point = 0 := by
      simp only [QualifiedSourceInput.originalPlusQ, ite_eq_right outside, mul_zero]
    exact member.1 zero
  exact sparse_free_time_domain N A input.tau _
    (trace.stateTransport_mem_realTimeDomain input.tau
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full point) originalDomain)


/-- The same coarse support intersected with a genuine native sparse part. -/
def q97ActualSomeSparseCell (N : LabeledMolecule)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (R : Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally) (k : ℕ)
    (index : Fin (q1217ActualSparseWitnessSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).numCases) :
    Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence) :=
  R ∩ {state | (q1217ActualSparseWitnessSplitting
    (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).Part index state}

/-- This is the literal split preceding the selected owner-producing trees. -/
def q97ActualSomeSparseRefiner (N : LabeledMolecule)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally) (k : ℕ)
    (trees : ∀ _index : Fin (q1217ActualSparseWitnessSplitting
        (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).numCases,
      OperationTree (q97ActualNonweakProfileNative N A).incidence
        (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence)) :
    OperationTree (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence) :=
  OperationTree.split
    (q1217ActualSparseWitnessSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).numCases
    (fun index => {state | (q1217ActualSparseWitnessSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).Part index state})
    trees

private theorem old_good_to_same_corrected
    {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (T : data.incidence.proposition1217Tally)
    (output : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (index : ℕ → ℕ) (increasing : StrictMono index)
    (kept : ∀ j Y, (q1217TallyComponents T)[j]? = some Y →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
      ∃ Z, output.molecule[index j]? = some Z ∧
        InitialGainGoodness.Component.IsGood gain
          ({ctx with restriction := output.restriction} : GoodnessContext d data.incidence)
          (output.molecule.take (index j)) Z) :
    ctx.goodCount (q1217TallyComponents T) ≤
      (q1217ActualRefinementGoodPositions gain ctx output).card := by
  have image : (ctx.goodIndices (q1217TallyComponents T)).image index ⊆
      q1217ActualRefinementGoodPositions gain ctx output := by
    intro position member
    obtain ⟨j, goodPosition, rfl⟩ := Finset.mem_image.mp member
    dsimp only [GoodnessContext.goodIndices] at goodPosition
    obtain ⟨Y, atY, oldGood⟩ := (Finset.mem_filter.mp goodPosition).2
    obtain ⟨Z, atZ, corrected⟩ := kept j Y atY
      (InitialGainGoodness.Component.good_of_old gain ctx oldGood)
    dsimp only [q1217ActualRefinementGoodPositions]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp atZ).1, Z, atZ, corrected⟩
  have cardinal := Finset.card_le_card image
  rw [Finset.card_image_of_injective _ increasing.injective] at cardinal
  exact (ctx.goodCount_eq_card_goodIndices (q1217TallyComponents T)).trans_le cardinal

private theorem compose_certified_actual {M : RawIncidence} {V : Type} [MeasurableSpace V] :
    ∀ (tree : OperationTree M V) (tails : tree.Branch → OperationTree M V),
      SplitCertified tree → (∀ branch, SplitCertified (tails branch)) →
      SplitCertified (q1217RefinementTreeCompose tree tails)
  | .leaf, _, _, certified => certified .leaf
  | .cut _ _ tree, tails, certified, tailCertified =>
      compose_certified_actual tree (fun branch => tails (.cut branch)) certified
        (fun branch => tailCertified (.cut branch))
  | .split _ _ next, tails, certified, tailCertified =>
      ⟨certified.1, certified.2.1, fun code =>
        compose_certified_actual (next code) (fun branch => tails (.split code branch))
          (certified.2.2 code) (fun branch => tailCertified (.split code branch))⟩

/-- Every field is produced by the same sparse-before-refiner execution. -/
structure q97ActualSomeSparseOwnerExecution (N : LabeledMolecule) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (R : Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (gain : InitialGainSet (q97ActualNonweakProfileNative N A))
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally) (k : ℕ)
    (phase : CutStaged d (.leaf N.data N.wellFormed)) where
  whole : T.start = Finset.univ
  refiners : ∀ _index : Fin (q1217ActualSparseWitnessSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).numCases,
    OperationTree (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence)
  refinerCases : ∀ index, (refiners index).subCases ≤
    8 ^ Fintype.card (q97ActualNonweakProfileNative N A).incidence.Atom
  refinerCertified : ∀ index, SplitCertified (refiners index)
  refinerOutputs : ∀ index, q97ActualNonweakProfileRefinerOutputs N A D L
    (q97ActualSomeSparseCell N A D R T k index) gain T (refiners index)
  refinerOwners : ∀ index (branch : (refiners index).Branch),
    q97ActualProfileOwnerFamily N.data N.wellFormed A D D.eps gain
      (branch.run ⟨q1217TallyComponents T, q97ActualSomeSparseCell N A D R T k index⟩)
  cellCharge : ∀ index (branch : (refiners index).Branch),
    let cell := q97ActualSomeSparseCell N A D R T k index
    let F := q97ActualNonweakProfileNative N A
    let ctx : GoodnessContext d F.incidence := ⟨D.eps, cell, F.links, F.layers⟩
    let output := branch.run ⟨q1217TallyComponents T, cell⟩
    (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, cell⟩).card ≤
      (q1217ActualRefinementGoodPositions gain ctx output).card +
        (q1217FinalBadIndices F gain {ctx with restriction := output.restriction}
          output.molecule).card
  emptyContextBudget : ∀ index (branch : (refiners index).Branch),
    let cell := q97ActualSomeSparseCell N A D R T k index
    let F := q97ActualNonweakProfileNative N A
    let ctx : GoodnessContext d F.incidence := ⟨D.eps, ∅, F.links, F.layers⟩
    let output := branch.run ⟨q1217TallyComponents T, cell⟩
    T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
      (q1217ActualRefinementGoodPositions gain ctx ⟨output.molecule, ∅⟩).card
  emptyCellBudget : ∀ index (branch : (refiners index).Branch),
    let cell := q97ActualSomeSparseCell N A D R T k index
    let F := q97ActualNonweakProfileNative N A
    let ctx : GoodnessContext d F.incidence := ⟨D.eps, cell, F.links, F.layers⟩
    let output := branch.run ⟨q1217TallyComponents T, cell⟩
    cell = ∅ →
      T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
        (q1217ActualRefinementGoodPositions gain ctx output).card
  pointBudget : ∀ index (branch : (refiners index).Branch),
    let cell := q97ActualSomeSparseCell N A D R T k index
    let F := q97ActualNonweakProfileNative N A
    let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let ctx : GoodnessContext d F.incidence := ⟨D.eps, cell, F.links, F.layers⟩
    let output := branch.run ⟨q1217TallyComponents T, cell⟩
    ∀ point ∈ cell,
      k ≤ (q1217ActualRefinementGoodPositions gain ctx output).card ∨
      T.steps.countP (fun sa => decide
        (F.incidence.IsGoodPiece sa.1 sa.2
          (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD point) T) ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
        (q1217ActualRefinementGoodPositions gain ctx output).card +
          (q1217FinalBadIndices F gain {ctx with restriction := output.restriction}
            output.molecule).card
  programCertified : SplitCertified (q97ActualNonweakProfileProgram N A T
    (q97ActualSomeSparseRefiner N A D T k refiners))
  programLegal : ∀ native : (q97ActualNonweakProfileProgram N A T
      (q97ActualSomeSparseRefiner N A D T k refiners)).Branch,
    native.Legal
      ⟨CutMolecule.optional (CutComponent.remainderOf
        (q97ActualNonweakProfileNative N A).incidence Finset.univ), R⟩
  programRead : ∀ native : (q97ActualNonweakProfileProgram N A T
      (q97ActualSomeSparseRefiner N A D T k refiners)).Branch,
    ∃ index, ∃ refined : (refiners index).Branch,
      native.run
          ⟨CutMolecule.optional (CutComponent.remainderOf
            (q97ActualNonweakProfileNative N A).incidence Finset.univ), R⟩ =
        refined.run ⟨q1217TallyComponents T, q97ActualSomeSparseCell N A D R T k index⟩
  fixedT : N.data.incidence.proposition1217Tally
  fixedStart : fixedT.start = Aᶜ
  fixedNoB : fixedT.thirtyThreeBCount = 0
  fixedNo44 : fixedT.fortyFourCount = 0
  fixedFour : fixedT.fourCount ≤ N.data.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
    (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
        N.data.incidence.degreeIn Finset.univ a = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card
  fixedShapes : ∀ sa ∈ fixedT.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
    N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
    N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2
  phaseCases : (CutStaged.normalize phase).subCases =
    (q97ActualNonweakProfileProgram N A T
      (q97ActualSomeSparseRefiner N A D T k refiners)).subCases
  phaseCertified : SplitCertified (CutStaged.normalize phase)
  phaseRead : ∀ branch : (CutStaged.normalize phase).Branch,
    branch.Legal (initialState (d := d) N.data) ∧
    ∃ native : (q97ActualNonweakProfileProgram N A T
        (q97ActualSomeSparseRefiner N A D T k refiners)).Branch,
      native.Legal
        ⟨CutMolecule.optional (CutComponent.remainderOf
          (q97ActualNonweakProfileNative N A).incidence Finset.univ), R⟩ ∧
      Branch.cells branch = (q1217ActualOutputState N.data N.wellFormed A true d ∘
        definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹' Branch.cells native ∧
      ∃ history : List (Finset (q97ActualNonweakProfileNative N A).incidence.Atom ×
          Finset (q97ActualNonweakProfileNative N A).incidence.Atom),
        (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
        (native.run
          ⟨CutMolecule.optional (CutComponent.remainderOf
            (q97ActualNonweakProfileNative N A).incidence Finset.univ), R⟩).molecule =
          history.map (fun sa => (CutComponent.remainderOf
            (q97ActualNonweakProfileNative N A).incidence sa.1).piece sa.2) ∧
        (branch.run (initialState (d := d) N.data)).molecule =
          history.map (fun sa => (CutComponent.remainderOf N.data.incidence
            (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N.data N.wellFormed A true)))).piece
              (sa.2.map (outputAtomEmbedding N.data N.wellFormed A true))) ++
            q1217TallyComponents fixedT

/-- Split first, then select each cell's unique owner refiner. The returned
phase executes the same supplied tally and preserves its genuine parent history. -/
theorem q97_actual_some_nonweak_sparse_owner_phase
    (N : LabeledMolecule) (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    (forest : ∀ layer, N.data.ExactLayerClusterGraphIsForest N.wellFormed layer)
    (L : ℕ) (lowest : N.data.layers.bounds.ellLo = 1)
    (highest : N.data.layers.bounds.ellHi ≤ L)
    (thinR : N.data.layers.Refinement) (empty : thinR.deleted = ∅)
    (ordered : ∀ a b, N.data.incidence.Parent a b →
      (thinR.thinLayer b).Le (thinR.thinLayer a))
    (lower upper : ThinLayer N.data.layers.bounds) (loHi : lower.Le upper)
    {d : ℕ} (D : N.data.incidence.SplittingData d) :
    let A := thinR.atomsThinIcc lower upper
    let F := q97ActualNonweakProfileNative N A
    let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    ∀ (R : Set (Definition94Variables d F.incidence)) (_measurable : MeasurableSet R)
      (gain : InitialGainSet F)
      (_phase : ∀ z ∈ R, ∀ e f, F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence R)
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ)
      (_no44 : ∀ sa ∈ T.steps, ¬ F.incidence.PieceIsFortyFour sa.1 sa.2)
      (_links : ∀ p q : F.incidence.Port,
        freeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
        LinksEdges F.links (F.incidence.portEdge p) (F.incidence.portEdge q))
      (_layers : ∀ n, freeD.layer n = (F.layers.atomLayer n).val) (k : ℕ),
    ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
      (CutStaged.normalize phase).subCases ≤
        (q1217ActualSparseWitnessSplitting freeD T k).numCases *
          8 ^ Fintype.card F.incidence.Atom ∧
      Nonempty (q97ActualSomeSparseOwnerExecution N full thinR upper A D L R gain T k phase) := by
  intro A F freeD R measurable gain constant monotone T whole no44 links layers k
  let splitting := q1217ActualSparseWitnessSplitting freeD T k
  let cell := q97ActualSomeSparseCell N A D R T k
  let ctx := fun index : Fin splitting.numCases =>
    (⟨D.eps, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
  have convex := N.data.incidence.q1215_actual_thin_band_parent_convex
    thinR empty ordered lower upper
  have existsRefiner : ∀ index : Fin splitting.numCases,
      ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
        tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧ SplitCertified tree ∧
        q97ActualNonweakProfileRefinerOutputs N A D L (cell index) gain T tree ∧
        (∀ branch : tree.Branch, q97ActualProfileOwnerFamily N.data N.wellFormed A D D.eps gain
          (branch.run ⟨q1217TallyComponents T, cell index⟩)) ∧
        (∀ branch : tree.Branch,
          (q1217ActualRefinementChargedPositions gain (ctx index) ⟨q1217TallyComponents T, ∅⟩).card ≤
            (q1217ActualRefinementChargedPositions gain (ctx index)
              ⟨(branch.run ⟨q1217TallyComponents T, cell index⟩).molecule, ∅⟩).card) := by
    intro index
    have partMeasurable : MeasurableSet {state | splitting.Part index state} :=
      (measurableSet_singleton index).preimage
        (q1217_actual_sparse_witness_splitting_measurable freeD T k)
    have measurableCell : MeasurableSet (cell index) := measurable.inter partMeasurable
    have constantCell : F.incidence.SegmentConstant (cell index) :=
      fun state inside => constant state inside.1
    have monotoneCell : TimeMonotone F.incidence (cell index) :=
      fun state inside => monotone state inside.1
    obtain ⟨tree, bound, certified, outputs⟩ :=
      q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners_and_empty_charges N.data N.wellFormed
        (N.data.incidence.isRegular_of_isFull full) full noTwo forest A convex D L lowest highest
        (cell index) measurableCell gain constantCell monotoneCell T whole
    refine ⟨tree, bound, certified, ?_, ?_, ?_⟩
    · intro branch
      obtain ⟨legal, sound, subset, measurableOutput, elementary, four, charge, packet, _emptyCharge⟩ := outputs branch
      exact ⟨legal, sound, subset, measurableOutput, elementary, four, charge, packet.1⟩
    · intro branch
      obtain ⟨_legal, _sound, _subset, _measurableOutput, _elementary, _four, _charge, packet, _emptyCharge⟩ :=
        outputs branch
      exact packet.2
    · intro branch
      exact (outputs branch).2.2.2.2.2.2.2.2
  choose refiners costs certificates outputs owners emptyCredits using existsRefiner
  have cellCharges : ∀ index (branch : (refiners index).Branch),
      (q1217ActualRefinementChargedPositions gain (ctx index)
        ⟨q1217TallyComponents T, cell index⟩).card ≤
      (q1217ActualRefinementGoodPositions gain (ctx index)
        (branch.run ⟨q1217TallyComponents T, cell index⟩)).card +
      (q1217FinalBadIndices F gain
        {ctx index with restriction := (branch.run ⟨q1217TallyComponents T, cell index⟩).restriction}
        (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule).card := by
    intro index branch
    exact (outputs index branch).2.2.2.2.2.2.1.trans
      (q1217_actual_refinement_charge_count_bound gain (ctx index)
        (branch.run ⟨q1217TallyComponents T, cell index⟩))
  have pointBudget : ∀ index (branch : (refiners index).Branch) point, point ∈ cell index →
      k ≤ (q1217ActualRefinementGoodPositions gain (ctx index)
        (branch.run ⟨q1217TallyComponents T, cell index⟩)).card ∨
      T.steps.countP (fun sa => decide (F.incidence.IsGoodPiece sa.1 sa.2
          (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD point) T) ∨
        F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
        (q1217ActualRefinementGoodPositions gain (ctx index)
          (branch.run ⟨q1217TallyComponents T, cell index⟩)).card +
        (q1217FinalBadIndices F gain
          {ctx index with restriction := (branch.run ⟨q1217TallyComponents T, cell index⟩).restriction}
          (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule).card := by
    intro index branch point member
    have wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
    have regularF := generalCutOutputData_isRegular N.data N.wellFormed A
      (N.data.incidence.isRegular_of_isFull full) true
    have sparse := q1217_actual_sparse_initial_charge_dichotomy_no_fortyFour
      wfF.linePathWellFormed wfF.parentAcyclic regularF gain freeD T (ctx index) rfl links layers
      no44 k index point member (fun state inside => inside.2)
    rcases sparse with large | captured
    · obtain ⟨position, increasing, kept⟩ := (outputs index branch).2.2.2.2.2.2.2.1.2
      exact Or.inl (large.trans (old_good_to_same_corrected gain (ctx index) T
        (branch.run ⟨q1217TallyComponents T, cell index⟩) position increasing kept))
    · exact Or.inr (captured.trans (cellCharges index branch))
  have emptyContextBudget : ∀ index (branch : (refiners index).Branch),
      let blankCtx : GoodnessContext d F.incidence := ⟨D.eps, ∅, F.links, F.layers⟩
      T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
        (q1217ActualRefinementGoodPositions gain blankCtx
          ⟨(branch.run ⟨q1217TallyComponents T, cell index⟩).molecule, ∅⟩).card := by
    intro index branch blankCtx
    have wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
    have regularF := generalCutOutputData_isRegular N.data N.wellFormed A
      (N.data.incidence.isRegular_of_isFull full) true
    have noTwoF := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
    have initial :
        T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          (q1217ActualRefinementChargedPositions gain blankCtx
            ⟨q1217TallyComponents T, blankCtx.restriction⟩).card := by
      let currentCtx : GoodnessContext d F.incidence := blankCtx
      have credit := q97_actual_empty_context_tally_thirtyThree_credit
        F wfF regularF noTwoF T currentCtx rfl
      have sameContext :
          ({currentCtx with restriction := currentCtx.restriction} : GoodnessContext d F.incidence) =
            currentCtx := by
        cases currentCtx
        rfl
      have subset : currentCtx.goodIndices (q1217TallyComponents T) ⊆
          q1217ActualRefinementChargedPositions gain currentCtx
            ⟨q1217TallyComponents T, currentCtx.restriction⟩ := by
        intro position member
        obtain ⟨bound, X, atX, oldGood⟩ := Finset.mem_filter.mp member
        apply Finset.mem_filter.mpr
        refine ⟨bound, X, atX, Or.inl ?_⟩
        rw [sameContext]
        exact InitialGainGoodness.Component.good_of_old gain currentCtx oldGood
      exact credit.trans
        ((currentCtx.goodCount_eq_card_goodIndices (q1217TallyComponents T)).trans_le
          (Finset.card_le_card subset))
    have emptyCredit :
        (q1217ActualRefinementChargedPositions gain blankCtx ⟨q1217TallyComponents T, ∅⟩).card ≤
          (q1217ActualRefinementChargedPositions gain blankCtx
            ⟨(branch.run ⟨q1217TallyComponents T, cell index⟩).molecule, ∅⟩).card :=
      emptyCredits index branch
    have chargeBound := q1217_actual_refinement_charge_count_bound gain blankCtx
      (⟨(branch.run ⟨q1217TallyComponents T, cell index⟩).molecule, ∅⟩ :
        OperationTree.State F.incidence (Definition94Variables d F.incidence))
    have badEmpty := q97_actual_empty_support_final_bad_eq_empty wfF gain
      ({blankCtx with restriction := ∅} : GoodnessContext d F.incidence) rfl
      (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule
    have badCardZero :
        (q1217FinalBadIndices F gain
          ({blankCtx with restriction := ∅} : GoodnessContext d F.incidence)
          (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule).card = 0 :=
      (congrArg Finset.card badEmpty).trans rfl
    have bound :
        T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          (q1217ActualRefinementGoodPositions gain blankCtx
            ⟨(branch.run ⟨q1217TallyComponents T, cell index⟩).molecule, ∅⟩).card +
          (q1217FinalBadIndices F gain
            ({blankCtx with restriction := ∅} : GoodnessContext d F.incidence)
            (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule).card :=
      initial.trans (emptyCredit.trans chargeBound)
    rw [badCardZero, Nat.add_zero] at bound
    exact bound
  have emptyCellBudget : ∀ index (branch : (refiners index).Branch), cell index = ∅ →
      T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
        (q1217ActualRefinementGoodPositions gain (ctx index)
          (branch.run ⟨q1217TallyComponents T, cell index⟩)).card := by
    intro index branch blank
    have wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
    have regularF := generalCutOutputData_isRegular N.data N.wellFormed A
      (N.data.incidence.isRegular_of_isFull full) true
    have noTwoF := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
    have initial :
        T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          (q1217ActualRefinementChargedPositions gain (ctx index)
            ⟨q1217TallyComponents T, (ctx index).restriction⟩).card := by
      let currentCtx : GoodnessContext d F.incidence := (ctx index)
      have credit := q97_actual_empty_context_tally_thirtyThree_credit
        F wfF regularF noTwoF T currentCtx blank
      have sameContext :
          ({currentCtx with restriction := currentCtx.restriction} : GoodnessContext d F.incidence) =
            currentCtx := by
        cases currentCtx
        rfl
      have subset : currentCtx.goodIndices (q1217TallyComponents T) ⊆
          q1217ActualRefinementChargedPositions gain currentCtx
            ⟨q1217TallyComponents T, currentCtx.restriction⟩ := by
        intro position member
        obtain ⟨bound, X, atX, oldGood⟩ := Finset.mem_filter.mp member
        apply Finset.mem_filter.mpr
        refine ⟨bound, X, atX, Or.inl ?_⟩
        rw [sameContext]
        exact InitialGainGoodness.Component.good_of_old gain currentCtx oldGood
      exact credit.trans
        ((currentCtx.goodCount_eq_card_goodIndices (q1217TallyComponents T)).trans_le
          (Finset.card_le_card subset))
    have outputBlank : (branch.run ⟨q1217TallyComponents T, cell index⟩).restriction = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro point member
      have inCell := (outputs index branch).2.2.1 member
      rw [blank] at inCell
      exact inCell.elim
    have badEmpty := q97_actual_empty_support_final_bad_eq_empty wfF gain
      {ctx index with restriction := (branch.run
        ⟨q1217TallyComponents T, cell index⟩).restriction}
      outputBlank (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule
    have badCardZero :
        (q1217FinalBadIndices F gain
          ({ctx index with restriction :=
            (branch.run ⟨q1217TallyComponents T, cell index⟩).restriction} :
              GoodnessContext d F.incidence)
          (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule).card = 0 :=
      (congrArg Finset.card badEmpty).trans rfl
    have bound :
        T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          (q1217ActualRefinementGoodPositions gain (ctx index)
            (branch.run ⟨q1217TallyComponents T, cell index⟩)).card +
          (q1217FinalBadIndices F gain
            ({ctx index with restriction :=
              (branch.run ⟨q1217TallyComponents T, cell index⟩).restriction} :
                GoodnessContext d F.incidence)
            (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule).card :=
      initial.trans (cellCharges index branch)
    rw [badCardZero, Nat.add_zero] at bound
    exact bound
  let sparse := q97ActualSomeSparseRefiner N A D T k refiners
  have sparseCertified : SplitCertified sparse :=
    ⟨splitting.existsUnique_part,
      fun index => (measurableSet_singleton index).preimage
        (q1217_actual_sparse_witness_splitting_measurable freeD T k), certificates⟩
  have sparseLegal : ∀ branch : sparse.Branch, branch.Legal ⟨q1217TallyComponents T, R⟩ := by
    intro branch
    dsimp only [sparse, q97ActualSomeSparseRefiner] at branch
    cases branch with
    | split index tail => exact ⟨splitting.existsUnique_part, (outputs index tail).1⟩
  have sparseCost : sparse.subCases ≤ splitting.numCases * 8 ^ Fintype.card F.incidence.Atom := by
    change (∑ index : Fin splitting.numCases, (refiners index).subCases) ≤ _
    calc
      _ ≤ ∑ _index : Fin splitting.numCases, 8 ^ Fintype.card F.incidence.Atom :=
        Finset.sum_le_sum (fun index _ => costs index)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let tally := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
    (T.steps.map Prod.snd) 0
  let program := q97ActualNonweakProfileProgram N A T sparse
  let initialFree : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩
  obtain ⟨cutting, tallyCost, tallyLegal, tallyRun⟩ :=
    q1217_actual_tally_operation (Definition94Variables d F.incidence) T R
  rw [whole] at tallyLegal tallyRun
  have designated (branch : tally.Branch) : branch = OperationTree.branchOfCuts F.incidence
      (Definition94Variables d F.incidence) (T.steps.map Prod.snd) 0 :=
    (eq_cuttingBranch tally cutting branch).trans
      (eq_cuttingBranch tally cutting (OperationTree.branchOfCuts F.incidence
        (Definition94Variables d F.incidence) (T.steps.map Prod.snd) 0)).symm
  have programCertified : SplitCertified program :=
    compose_certified_actual tally (fun _ => sparse)
      (splitCertified_of_isCuttingSequence tally cutting) (fun _ => sparseCertified)
  have programLegal : ∀ branch : program.Branch, branch.Legal initialFree := by
    intro branch
    obtain ⟨before, after, _same, legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => sparse) branch initialFree
    rw [designated before] at legal
    exact legal.mpr ⟨tallyLegal, by rw [tallyRun]; exact sparseLegal after⟩
  have programRead : ∀ native : program.Branch, ∃ index, ∃ refined : (refiners index).Branch,
      native.run initialFree = refined.run ⟨q1217TallyComponents T, cell index⟩ := by
    intro native
    obtain ⟨before, after, same, _legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => sparse) native initialFree
    rw [designated before, tallyRun] at same
    dsimp only [sparse, q97ActualSomeSparseRefiner] at after
    cases after with
    | split index refined => exact ⟨index, refined, same⟩
  have programCost : program.subCases ≤ splitting.numCases * 8 ^ Fintype.card F.incidence.Atom := by
    have bound := q1217_refinement_tree_compose_subCases tally (fun _ => sparse)
      (splitting.numCases * 8 ^ Fintype.card F.incidence.Atom) (fun _ => sparseCost)
    change program.subCases ≤ tally.subCases *
      (splitting.numCases * 8 ^ Fintype.card F.incidence.Atom) at bound
    change tally.subCases = 1 at tallyCost
    simpa only [tallyCost, one_mul] using bound
  obtain ⟨fixedT, fixedStart, fixedNoB, fixedNo44, fixedFour, fixedShapes,
      phase, phaseCases, phaseCertified, phaseRead⟩ :=
    actual_nonweak_profile_band_completed_phase N.data N.wellFormed
      (N.data.incidence.isRegular_of_isFull full) full noTwo thinR empty ordered lower upper loHi d
      R program programCertified programLegal
  refine ⟨phase, phaseCases.trans_le programCost, ?_⟩
  exact ⟨{
    whole := whole,
    refiners := refiners,
    refinerCases := costs,
    refinerCertified := certificates,
    refinerOutputs := outputs,
    refinerOwners := owners,
    cellCharge := cellCharges,
    emptyContextBudget := emptyContextBudget,
    emptyCellBudget := emptyCellBudget,
    pointBudget := pointBudget,
    programCertified := programCertified,
    programLegal := programLegal,
    programRead := programRead,
    fixedT := fixedT,
    fixedStart := fixedStart,
    fixedNoB := fixedNoB,
    fixedNo44 := fixedNo44,
    fixedFour := fixedFour,
    fixedShapes := fixedShapes,
    phaseCases := phaseCases,
    phaseCertified := phaseCertified,
    phaseRead := phaseRead }⟩

private theorem sparse_profile_phase_inventory_and_lower_no_weak
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (full : N.data.IsFull) (thinR : N.data.layers.Refinement) (empty : thinR.deleted = ∅)
    (ordered : ∀ a b, N.data.incidence.Parent a b →
      (thinR.thinLayer b).Le (thinR.thinLayer a))
    (lower upper : ThinLayer N.data.layers.bounds) {d : ℕ}
    (sourceD : M.data.incidence.SplittingData d) (tau : PositiveLayerWidth) (L k : ℕ) :
    let A := thinR.atomsThinIcc lower upper
    let D := q1218_actual_prefix_splittingData trace sourceD
    let F := q97ActualNonweakProfileNative N A
    let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let reader := fun state : Definition94Variables d M.data.incidence =>
      q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    ∀ (code : Fin splitting.numCases) (gain : InitialGainSet F)
      (T : F.incidence.proposition1217Tally)
      (phase : CutStaged d (.leaf N.data N.wellFormed))
      (_execution : q97ActualSomeSparseOwnerExecution N full thinR upper A D L
        (q97ActualNonweakProfileSupport N A D tau code) gain T k phase)
      (_no44 : ∀ sa ∈ T.steps, ¬ F.incidence.PieceIsFortyFour sa.1 sa.2)
      (_weak : ∀ state : Definition94Variables d M.data.incidence,
        splitting.Part code state → ∀ sa ∈ T.steps,
        F.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a ∈ sa.2, ¬ F.incidence.definition1216WeaklyDegenerateAtom
          (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD (reader state)) T) a) ∧
        (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ F.incidence.definition1216WeaklyDegeneratePair
          (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD (reader state)) T) a b)),
    ∀ branch : (CutStaged.normalize phase).Branch,
      (∀ X ∈ (branch.run (initialState (d := d) N.data)).molecule,
        (∃ S B, X = (CutComponent.remainderOf N.data.incidence S).piece B) ∧
        (X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThree)) ∧
      ∀ state : Definition94Variables d M.data.incidence, splitting.Part code state →
        ∀ X ∈ (branch.run (initialState (d := d) N.data)).molecule, X.IsThirtyThreeB →
          ∃ carrier : Finset N.data.incidence.Atom, X.atoms ⊆ carrier ∧
            N.data.incidence.definition1216WeakDegeneracyCount
              (q1217PhysicalStateData D (trace.stateTransport state)) carrier = 0 := by
  intro A D F freeD splitting reader code gain T phase execution no44 weak branch
  have regular := N.data.incidence.isRegular_of_isFull full
  have wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have convex := N.data.incidence.q1215_actual_thin_band_parent_convex
    thinR empty ordered lower upper
  obtain ⟨_legal, native, _nativeLegal, _cells, history, valid, nativeSame, parentSame⟩ :=
    execution.phaseRead branch
  obtain ⟨index, refined, outputSame⟩ := execution.programRead native
  obtain ⟨_refinedLegal, _sound, _subset, _measurable, elementary, _four, _charge,
      _profile, origins⟩ := execution.refinerOutputs index refined
  let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf F.incidence sa.1).piece sa.2
  have inRefined : ∀ sa ∈ history,
      nativePiece sa ∈ (refined.run ⟨q1217TallyComponents T,
        q97ActualSomeSparseCell N A D (q97ActualNonweakProfileSupport N A D tau code) T k index⟩).molecule := by
    intro sa member
    rw [← outputSame, nativeSame]
    exact List.mem_map.mpr ⟨sa, member, rfl⟩
  have nativeNo44 : ∀ sa ∈ history, ¬ (nativePiece sa).IsFortyFour := by
    intro sa member shape
    obtain ⟨m, n, different, atoms, _bond, _degrees⟩ := shape
    have size : 2 ≤ (nativePiece sa).atoms.card := by rw [atoms, Finset.card_pair different]
    obtain ⟨old, inT, equal⟩ := List.mem_map.mp (origins _ (inRefined sa member) size)
    have raw : F.incidence.PieceIsFortyFour old.1 old.2 := by
      apply (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
        wfF.linePathWellFormed wfF.parentAcyclic regularF old.1 old.2).mp
      rw [equal]
      exact ⟨m, n, different, atoms, _bond, _degrees⟩
    exact no44 old inT raw
  constructor
  · intro X member
    rw [parentSame] at member
    rcases List.mem_append.mp member with inFree | inFixed
    · obtain ⟨sa, inHistory, rfl⟩ := List.mem_map.mp inFree
      have nativeAllowed : (nativePiece sa).IsTwo ∨ (nativePiece sa).IsThree ∨
          (nativePiece sa).IsFour ∨ (nativePiece sa).IsThirtyThree := by
        rcases elementary _ (inRefined sa inHistory) with two | three | four | pair | bad
        · exact Or.inl two
        · exact Or.inr (Or.inl three)
        · exact Or.inr (Or.inr (Or.inl four))
        · exact Or.inr (Or.inr (Or.inr pair))
        · exact False.elim (nativeNo44 sa inHistory bad)
      exact ⟨⟨_, _, rfl⟩, q97_actual_profile_parent_allowed_shapes N regular A
        sa.1 sa.2 (valid sa inHistory).1 nativeAllowed⟩
    · obtain ⟨sa, recorded, rfl⟩ := List.mem_map.mp inFixed
      have allowed : ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThree := by
        rcases execution.fixedShapes sa recorded with two | three | four | pairA
        · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff N.data.incidence
            N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular _ _).mpr two)
        · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff N.data.incidence
            N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular _ _).mpr three))
        · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff N.data.incidence
            N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular _ _).mpr four)))
        · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff
            N.data.incidence N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic
            regular _ _).mpr pairA).1))
      exact ⟨⟨sa.1, sa.2, rfl⟩, allowed⟩
  · intro state statePart X member shape
    rw [parentSame] at member
    rcases List.mem_append.mp member with inFree | inFixed
    · obtain ⟨sa, inHistory, rfl⟩ := List.mem_map.mp inFree
      have nativeShape := q97_actual_native_profile_parent_thirtyThreeB_reflect
        N.data N.wellFormed regular A sa.1 sa.2 (valid sa inHistory).1
        (elementary _ (inRefined sa inHistory)) (nativeNo44 sa inHistory) shape
      obtain ⟨m, n, different, atoms, _bond, _degrees⟩ := nativeShape.1
      have size : 2 ≤ (nativePiece sa).atoms.card := by rw [atoms, Finset.card_pair different]
      obtain ⟨old, inT, equal⟩ := List.mem_map.mp (origins _ (inRefined sa inHistory) size)
      have raw : F.incidence.PieceIsThirtyThreeB old.1 old.2 := by
        apply (CutComponent.piece_remainderOf_isThirtyThreeB_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF old.1 old.2).mp
        rw [equal]
        exact nativeShape
      obtain ⟨noAtom, noPair⟩ := weak state statePart old inT raw
      have count := q97_actual_profile_weak_count_eq_zero
        (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD (reader state)) T)
        old.2 noAtom noPair
      have sameAtoms : old.2 = sa.2 := congrArg CutComponent.atoms equal
      rw [sameAtoms] at count
      have stripped := (q1217_actual_tally_weak_readers
        (q1217PhysicalStateData freeD (reader state)) T sa.2).2.2
      have zero : F.incidence.definition1216WeakDegeneracyCount
          (q1217PhysicalStateData freeD (reader state)) sa.2 = 0 :=
        stripped.symm.trans count
      have originalZero := (q97_actual_native_profile_weak_count_readback N.data N.wellFormed A
        convex D (trace.stateTransport state) sa.2).symm.trans zero
      exact ⟨sa.2.map (outputAtomEmbedding N.data N.wellFormed A true),
        Finset.Subset.refl _, originalZero⟩
    · obtain ⟨sa, recorded, equal⟩ := List.mem_map.mp inFixed
      have raw : N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
        rw [← equal] at shape
        exact (CutComponent.piece_remainderOf_isThirtyThreeB_iff N.data.incidence
          N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular _ _).mp shape
      exact False.elim ((List.countP_eq_zero.mp execution.fixedNoB sa recorded) (decide_eq_true raw))


/-- Every original coarse source certificate is retained at this exact newly
chosen sparse-before-owner phase. The reference, tally, physical readers and
no-weak history belong to the same single coarse selection. -/
def q97ActualSomeSparseProducedAtPhase
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (lowerLayer : ThinLayer N.data.layers.bounds) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (cTwo cThree cFour : ℝ) (sparseThreshold : ℕ)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU)
      (q97ActualFreeSparseSourceData M.data originalD)).numCases)
    (phase : CutStaged d (.leaf N.data N.wellFormed)) : Prop :=
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let _bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet sourceD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData sourceD state))
              originalV : ℝ))}
        ∃ reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
          reference ∈ qualified ∧ splitting.Part code reference ∧
          ∃ (prefixRun : band.incidence.proposition1217Run)
              (tail complete : band.incidence.proposition1217Tally),
            prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
            complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
            complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
            (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ prefixRun.steps →
              band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
              band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            complete.fortyFourCount = 0 ∧
            let referenceD := q1217PhysicalStateData sourceD reference
            let referencePrefixD := q1218_actual_prefix_splittingData trace referenceD
            let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true
              referencePrefixD
            let referenceActual := q1217_actual_tally_splittingData referenceBandD complete
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                band.incidence.IsGoodPiece sa.1 sa.2 referenceActual) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
                    band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
                  complete.fourCount ∨
              (complete.fourCount : ℝ) ≤
                (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
                  upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) ∧
            referenceActual.eps = sourceD.eps ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.t atom =
                reference.2 (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.layer atom =
                sourceD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ edge : band.incidence.Edge, (referenceActual.x edge, referenceActual.v edge) =
              p1218_actual_output_phase_reader N.data N.wellFormed A true d
                (fun edge => (referencePrefixD.x edge, referencePrefixD.v edge)) edge) ∧
            (∀ port : band.incidence.Port,
              (referenceActual.x (band.incidence.portEdge port),
                referenceActual.v (band.incidence.portEdge port)) =
                reference.1 (M.data.incidence.portEdge
                  (q1218_actual_prefix_portEmbedding trace (ports port).val))) ∧
            referenceActual.initialLink = referenceBandD.initialLink ∧
            (∀ B C : Finset band.incidence.Atom, referenceActual.precedesCut B C ↔
              band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → ∀ port : band.incidence.Port,
                referenceActual.freeEndOrBondIn sa.2 port ↔
                  band.incidence.portAtom port ∈ sa.2 ∧
                  (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
                    band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
              let state : OperationTree.State band.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
            (let physical := q1217_actual_tally_splittingData bandD complete;
              physical.eps = bandD.eps ∧ physical.x = bandD.x ∧ physical.v = bandD.v ∧
                physical.t = bandD.t ∧ physical.initialLink = bandD.initialLink ∧
                  physical.layer = bandD.layer) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ¬ band.incidence.definition1216WeaklyDegenerateAtom
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) a) ∧
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ∀ b : band.incidence.Atom, b ∈ sa.2 →
                      ¬ band.incidence.definition1216WeaklyDegeneratePair
                        (q1217_actual_tally_splittingData
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b)) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d
                  (complete.steps.countP (fun sa => decide
                    (band.incidence.IsGoodPiece sa.1 sa.2
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) ∨
                      band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            (CutStaged.normalize phase).subCases ≤
                (q1217ActualSparseWitnessSplitting bandD complete sparseThreshold).numCases *
                  8 ^ Fintype.card band.incidence.Atom ∧
              Nonempty (q97ActualSomeSparseOwnerExecution N full R sel.zetaU A D parameters.L
                (q97ActualNonweakProfileSupport N A D tau code)
                (q1217ActualOutputGain N.data N.wellFormed A
                  (q1218ActualInitialGain trace gain) true) complete sparseThreshold phase)

/-- One natural coarse reference/tally selection. Each active cell then
uses the sparse-before-owner phase once; every original source certificate
is retained alongside the exact new execution packet. -/
theorem q97_actual_some_nonweak_sparse_cells_of_source_clauses_with_budget_layers
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L) (tau : PositiveLayerWidth)
    (one : AtomLayer M.data.layers.bounds)
    (budgetLayers : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ budgetLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) (sparseThreshold : ℕ) :
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet sourceD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData sourceD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              sourceD.eps) ∧
      ∀ code : Fin splitting.numCases,
        qualified ∩ {state | splitting.Part code state} = ∅ ∨
        ∃ reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
          reference ∈ qualified ∧ splitting.Part code reference ∧
          ∃ (prefixRun : band.incidence.proposition1217Run)
              (tail complete : band.incidence.proposition1217Tally),
            prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
            complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
            complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
            (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ prefixRun.steps →
              band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
              band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            complete.fortyFourCount = 0 ∧
            let referenceD := q1217PhysicalStateData sourceD reference
            let referencePrefixD := q1218_actual_prefix_splittingData trace referenceD
            let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true
              referencePrefixD
            let referenceActual := q1217_actual_tally_splittingData referenceBandD complete
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                band.incidence.IsGoodPiece sa.1 sa.2 referenceActual) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
                    band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
                  complete.fourCount ∨
              (complete.fourCount : ℝ) ≤
                (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
                  upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) ∧
            referenceActual.eps = sourceD.eps ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.t atom =
                reference.2 (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.layer atom =
                sourceD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ edge : band.incidence.Edge, (referenceActual.x edge, referenceActual.v edge) =
              p1218_actual_output_phase_reader N.data N.wellFormed A true d
                (fun edge => (referencePrefixD.x edge, referencePrefixD.v edge)) edge) ∧
            (∀ port : band.incidence.Port,
              (referenceActual.x (band.incidence.portEdge port),
                referenceActual.v (band.incidence.portEdge port)) =
                reference.1 (M.data.incidence.portEdge
                  (q1218_actual_prefix_portEmbedding trace (ports port).val))) ∧
            referenceActual.initialLink = referenceBandD.initialLink ∧
            (∀ B C : Finset band.incidence.Atom, referenceActual.precedesCut B C ↔
              band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → ∀ port : band.incidence.Port,
                referenceActual.freeEndOrBondIn sa.2 port ↔
                  band.incidence.portAtom port ∈ sa.2 ∧
                  (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
                    band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
              let state : OperationTree.State band.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
            (let physical := q1217_actual_tally_splittingData bandD complete;
              physical.eps = bandD.eps ∧ physical.x = bandD.x ∧ physical.v = bandD.v ∧
                physical.t = bandD.t ∧ physical.initialLink = bandD.initialLink ∧
                  physical.layer = bandD.layer) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ¬ band.incidence.definition1216WeaklyDegenerateAtom
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) a) ∧
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ∀ b : band.incidence.Atom, b ∈ sa.2 →
                      ¬ band.incidence.definition1216WeaklyDegeneratePair
                        (q1217_actual_tally_splittingData
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b)) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d
                  (complete.steps.countP (fun sa => decide
                    (band.incidence.IsGoodPiece sa.1 sa.2
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) ∨
                      band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
              (CutStaged.normalize phase).subCases ≤
                (q1217ActualSparseWitnessSplitting bandD complete sparseThreshold).numCases *
                  8 ^ Fintype.card band.incidence.Atom ∧
              Nonempty (q97ActualSomeSparseOwnerExecution N full R sel.zetaU A D parameters.L
                (q97ActualNonweakProfileSupport N A D tau code)
                (q1217ActualOutputGain N.data N.wellFormed A
                  (q1218ActualInitialGain trace gain) true) complete sparseThreshold phase) := by
  intro sourceD D Y originalV G A band bandWf atoms ports bandD bandReader splitting qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact, tallies⟩ :=
    q1217_initialGain_nonweak_profile_static_thirtyThree_tallies_of_source_clauses_with_budget_layers M N sourceLowest sourceClauseB
      sourceForests one budgetLayers trace budget R empty cap ordered forests zero positive sel lower sameCutoff
      regular noTwo full reduction seven numericConstants thinConstants lowerLayer selected d sourceD
      presentations cTwo cThree cFour threePower fourPower fivePower large
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact, ?_⟩
  intro code
  rcases tallies code with emptyCell | produced
  · exact Or.inl emptyCell
  · obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
        prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
        referenceGoodB, referenceUnionGain, referenceStaticGain, certificate, epsilon, clocks, referenceLayers,
        phases, portPhases, referenceLinks, history, portHistory, operation,
        physicalReaders, wholePart, pointUnionGain⟩ := produced
    let support := q97ActualNonweakProfileSupport N A D tau code
    have supportMeasurable : MeasurableSet support := by
      have contacts : MeasurableSet {state : Definition94Variables d band.incidence |
          ∀ atom, state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet D.eps} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun atom =>
          (bandWf.definition73AtomBranchPresentationFamily atom).measurableSet_definition73RegularContactStateSet D.eps
      have envelope := contacts.inter
        ((measurableSet_definition73RealAssociatedTimeDomain band.layers tau).preimage measurable_snd)
      exact envelope.inter
        ((q1217_actual_weak_splitting_measurable_and_numCases band.incidence
          bandWf.atomsHaveTwoTopPorts bandWf.atomsHaveTwoBottomPorts bandD).2.2 code)
    have constant : band.incidence.SegmentConstant support := by
      intro state inside e f same
      exact bandWf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
        bandWf.definition73AtomBranchPresentationFamily D.eps state inside.1.1 same
    have monotone : TimeMonotone band.incidence support := by
      intro state inside parent child relation
      exact (inside.1.2.2 parent child relation).le
    have currentForests : ∀ layer, N.data.ExactLayerClusterGraphIsForest N.wellFormed layer :=
      trace.exactLayerClusterGraphIsForest_allLayers_target sourceForests
    have currentLowest : N.data.layers.bounds.ellLo = 1 :=
      (congrArg LayerBounds.ellLo trace.bounds_eq).symm.trans sourceLowest
    have currentHighest : N.data.layers.bounds.ellHi ≤ parameters.L := by
      rw [← congrArg LayerBounds.ellHi trace.bounds_eq]
      exact sourceLayerCap
    have loHi : lowerLayer.Le sel.zetaU := ThinLayer.le_of_lt (lower.below lowerLayer selected)
    have noFortyFour : ∀ sa ∈ complete.steps, ¬ band.incidence.PieceIsFortyFour sa.1 sa.2 := by
      have zeroCount : complete.steps.countP
          (fun sa => decide (band.incidence.PieceIsFortyFour sa.1 sa.2)) = 0 := no44
      rw [List.countP_eq_zero] at zeroCount
      intro sa member
      simpa only [decide_eq_true_eq] using zeroCount sa member
    have sourceLinks : ∀ first second : M.data.incidence.BottomEnd,
        sourceD.initialLink first.val second.val ↔
          Sym2.mk first second ∈ M.data.links.linkPairFinset := by
      intro first second
      constructor
      · rintro ⟨a, b, atA, atB, linked⟩
        have sameA : a = first := Subtype.ext atA
        have sameB : b = second := Subtype.ext atB
        simpa only [sameA, sameB] using linked
      · intro linked
        exact ⟨first, second, rfl, rfl, linked⟩
    have currentLinks : ∀ e f : N.data.incidence.Edge, D.initialLink e f →
        ∃ first second : N.data.incidence.BottomEnd, first.val = e ∧ second.val = f ∧
          Sym2.mk first second ∈ N.data.links.linkPairFinset := by
      rintro e f ⟨first, second, firstAt, secondAt, linked⟩
      refine ⟨first, second, firstAt, secondAt, ?_⟩
      exact (q1218_actual_prefix_splittingData_originalLinks trace sourceD sourceLinks
        first second).mp ⟨first, second, rfl, rfl, linked⟩
    have currentLayers : ∀ atom : N.data.incidence.Atom,
        D.layer atom = (N.data.layers.atomLayer atom).val := by
      intro atom
      change (M.data.layers.atomLayer (trace.retainedAtomEmbedding atom)).val =
        (N.data.layers.atomLayer atom).val
      obtain ⟨_bounds, read⟩ := trace.atomLayer_retainedAtomEmbedding
      simpa only [AtomLayer.val_cast] using (congrArg Subtype.val (read atom)).symm
    have nativeLinks : ∀ p q : band.incidence.Port,
        bandD.initialLink (band.incidence.portEdge p) (band.incidence.portEdge q) →
        LinksEdges band.links (band.incidence.portEdge p) (band.incidence.portEdge q) := by
      intro p q linked
      exact q1217_actual_output_linksEdges N.data N.wellFormed A true D currentLinks _ _ linked
    have nativeLayers : ∀ atom, bandD.layer atom = (band.layers.atomLayer atom).val :=
      q1217_actual_output_layer_reader N.data N.wellFormed A true D currentLayers
    obtain ⟨phase, bound, execution⟩ := q97_actual_some_nonweak_sparse_owner_phase N full noTwo
      currentForests parameters.L currentLowest currentHighest R empty ordered lowerLayer sel.zetaU loHi
      D support supportMeasurable
      (q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true)
      constant monotone complete completeStart noFortyFour nativeLinks nativeLayers sparseThreshold
    exact Or.inr ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
      prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
      referenceGoodB, referenceUnionGain, referenceStaticGain, certificate, epsilon, clocks, referenceLayers,
      phases, portPhases, referenceLinks, history, portHistory, operation, physicalReaders,
      wholePart, pointUnionGain, phase, bound, execution⟩


/-- The original filtered-prefix entry projects the same core once. -/
theorem q97_actual_some_nonweak_sparse_cells_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L) (tau : PositiveLayerWidth)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) (sparseThreshold : ℕ) :
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet sourceD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData sourceD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              sourceD.eps) ∧
      ∀ code : Fin splitting.numCases,
        qualified ∩ {state | splitting.Part code state} = ∅ ∨
        ∃ reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
          reference ∈ qualified ∧ splitting.Part code reference ∧
          ∃ (prefixRun : band.incidence.proposition1217Run)
              (tail complete : band.incidence.proposition1217Tally),
            prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
            complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
            complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
            (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ prefixRun.steps →
              band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
              band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            complete.fortyFourCount = 0 ∧
            let referenceD := q1217PhysicalStateData sourceD reference
            let referencePrefixD := q1218_actual_prefix_splittingData trace referenceD
            let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true
              referencePrefixD
            let referenceActual := q1217_actual_tally_splittingData referenceBandD complete
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                band.incidence.IsGoodPiece sa.1 sa.2 referenceActual) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
                    band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
                  complete.fourCount ∨
              (complete.fourCount : ℝ) ≤
                (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
                  upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) ∧
            referenceActual.eps = sourceD.eps ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.t atom =
                reference.2 (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.layer atom =
                sourceD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ edge : band.incidence.Edge, (referenceActual.x edge, referenceActual.v edge) =
              p1218_actual_output_phase_reader N.data N.wellFormed A true d
                (fun edge => (referencePrefixD.x edge, referencePrefixD.v edge)) edge) ∧
            (∀ port : band.incidence.Port,
              (referenceActual.x (band.incidence.portEdge port),
                referenceActual.v (band.incidence.portEdge port)) =
                reference.1 (M.data.incidence.portEdge
                  (q1218_actual_prefix_portEmbedding trace (ports port).val))) ∧
            referenceActual.initialLink = referenceBandD.initialLink ∧
            (∀ B C : Finset band.incidence.Atom, referenceActual.precedesCut B C ↔
              band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → ∀ port : band.incidence.Port,
                referenceActual.freeEndOrBondIn sa.2 port ↔
                  band.incidence.portAtom port ∈ sa.2 ∧
                  (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
                    band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
              let state : OperationTree.State band.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
            (let physical := q1217_actual_tally_splittingData bandD complete;
              physical.eps = bandD.eps ∧ physical.x = bandD.x ∧ physical.v = bandD.v ∧
                physical.t = bandD.t ∧ physical.initialLink = bandD.initialLink ∧
                  physical.layer = bandD.layer) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ¬ band.incidence.definition1216WeaklyDegenerateAtom
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) a) ∧
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ∀ b : band.incidence.Atom, b ∈ sa.2 →
                      ¬ band.incidence.definition1216WeaklyDegeneratePair
                        (q1217_actual_tally_splittingData
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b)) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d
                  (complete.steps.countP (fun sa => decide
                    (band.incidence.IsGoodPiece sa.1 sa.2
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) ∨
                      band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
              (CutStaged.normalize phase).subCases ≤
                (q1217ActualSparseWitnessSplitting bandD complete sparseThreshold).numCases *
                  8 ^ Fintype.card band.incidence.Atom ∧
              Nonempty (q97ActualSomeSparseOwnerExecution N full R sel.zetaU A D parameters.L
                (q97ActualNonweakProfileSupport N A D tau code)
                (q1217ActualOutputGain N.data N.wellFormed A
                  (q1218ActualInitialGain trace gain) true) complete sparseThreshold phase) := by
  exact q97_actual_some_nonweak_sparse_cells_of_source_clauses_with_budget_layers (parameters := parameters) M N gain sourceLowest sourceClauseB sourceForests sourceLayerCap
    tau one (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) trace budget R empty cap ordered
    forests zero positive (K := K) sel lower sameCutoff regular noTwo
    full reduction seven numericConstants thinConstants lowerLayer selected d originalD
    presentations cTwo cThree cFour threePower fourPower fivePower large sparseThreshold
private theorem sparse_assembled_image_subset
    {M N : LabeledMolecule} (gain : InitialGainSet M.data)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (trace : ODeletionPrefix M.data N.data) (full : N.data.IsFull)
    (A : Finset N.data.incidence.Atom) :
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let F := q97ActualNonweakProfileNative N A
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    ∀ (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (branch : (CutStaged.normalize (phases code)).Branch)
      (tree : OperationTree F.incidence (Definition94Variables d F.incidence))
      (native : tree.Branch),
      Branch.cells branch = (q1217ActualOutputState N.data N.wellFormed A true d ∘
        definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹' Branch.cells native →
      let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
      let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
      q1217ActualOutputState N.data N.wellFormed A true d ''
        (goodnessContext input word leaf).restriction ⊆
          (native.run ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ),
            q97ActualNonweakProfileSupport N A D input.tau code⟩).restriction := by
  intro sourceD D F splitting measurable phases code branch tree native cells word leaf point member
  obtain ⟨parent, inParent, rfl⟩ := member
  obtain ⟨middle, ⟨sourceState, ⟨inSupport, inCell⟩, middleRead⟩, parentRead⟩ := inParent
  change stageMap trace input.full sourceState = middle at middleRead
  change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (trace.target_isFull input.full) middle = parent at parentRead
  change sourceState ∈ Branch.cells leaf.1 ∩
    stageMap trace input.full ⁻¹' Branch.cells branch at inCell
  have chartRead : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full) (stageMap trace input.full sourceState) =
      trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full)).apply_symm_apply _
  have parentLiteral : parent = trace.stateTransport
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    parentRead.symm.trans
      ((congrArg (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full)) middleRead).symm.trans chartRead)
  have contact := sparse_source_output_contact gain trace sourceD input A sourceState inSupport
  have domain := sparse_source_output_domain gain trace sourceD input A sourceState inSupport
  have coarsePart : splitting.Part code
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    inCell.1.1
  have preimageMember : stageMap trace input.full sourceState ∈
      (q1217ActualOutputState N.data N.wellFormed A true d ∘
        definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹'
          Branch.cells native :=
    (congrArg (fun cell : Set (Definition73RealAssociatedVariables d N.data.incidence) =>
      stageMap trace input.full sourceState ∈ cell) cells).mp inCell.2
  have literalCell : q1217ActualOutputState N.data N.wellFormed A true d
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState)) ∈
      Branch.cells native := by
    have read : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
        (stageMap trace input.full sourceState) = trace.stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).apply_symm_apply _
    exact (congrArg (fun state => q1217ActualOutputState N.data N.wellFormed A true d state ∈
      Branch.cells native) read).mp preimageMember
  have literalOutput : q1217ActualOutputState N.data N.wellFormed A true d
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState)) ∈
      (native.run ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ),
        q97ActualNonweakProfileSupport N A D input.tau code⟩).restriction := by
    rw [Branch.run_restriction]
    exact ⟨⟨⟨contact, domain⟩, coarsePart⟩, literalCell⟩
  exact (congrArg (fun state => q1217ActualOutputState N.data N.wellFormed A true d state ∈
    (native.run ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ),
      q97ActualNonweakProfileSupport N A D input.tau code⟩).restriction)
      parentLiteral).mpr literalOutput


/-- The assembled phase reads the exact sparse refiner output. The source
physical cell is mapped into that output's true restriction, and its entire
owner family can therefore be consumed on this same actual word leaf. -/
theorem q97_actual_some_sparse_assembled_leaf_read
    {M N : LabeledMolecule} (gain : InitialGainSet M.data)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (trace : ODeletionPrefix M.data N.data) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) (L : ℕ) (k : ℕ) :
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let F := q97ActualNonweakProfileNative N A
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    ∀ (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (T : F.incidence.proposition1217Tally)
      (execution : q97ActualSomeSparseOwnerExecution N full thinR upper A D L
        (q97ActualNonweakProfileSupport N A D input.tau code)
        (q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true)
        T k (phases code))
      (branch : (CutStaged.normalize (phases code)).Branch),
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
    let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
    ∃ index, ∃ refined : (execution.refiners index).Branch,
      let cell := q97ActualSomeSparseCell N A D
        (q97ActualNonweakProfileSupport N A D input.tau code) T k index
      let output := refined.run ⟨q1217TallyComponents T, cell⟩
      q1217ActualOutputState N.data N.wellFormed A true d ''
        (goodnessContext input word leaf).restriction ⊆ output.restriction ∧
      q97ActualProfileOwnerFamily N.data N.wellFormed A
        (q1218_actual_prefix_splittingData trace originalD) originalD.eps freeGain output ∧
      (q1217ActualRefinementChargedPositions freeGain
        (⟨originalD.eps, cell, F.links, F.layers⟩ : GoodnessContext d F.incidence)
        ⟨q1217TallyComponents T, cell⟩).card ≤
        (q1217ActualRefinementGoodPositions freeGain
          (⟨originalD.eps, cell, F.links, F.layers⟩ : GoodnessContext d F.incidence) output).card +
        (q1217FinalBadIndices F freeGain
          (⟨originalD.eps, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence)
          output.molecule).card := by
  intro sourceD D F splitting measurable phases code T execution branch word leaf freeGain
  obtain ⟨_legal, native, _nativeLegal, cells, _history, _valid, _nativePieces, _parentPieces⟩ :=
    execution.phaseRead branch
  obtain ⟨index, refined, sameOutput⟩ := execution.programRead native
  refine ⟨index, refined, ?_, ?_, execution.cellCharge index refined⟩
  · have image := sparse_assembled_image_subset gain originalD input trace full A
      measurable phases code branch _ native cells
    exact image.trans (by
      rw [sameOutput])
  · -- Owner ports read only this unchanged physical epsilon; the actual
    -- static link/layer readers used by the sparse classifier are not cast.
    change q97ActualProfileOwnerFamily N.data N.wellFormed A D D.eps freeGain
      (refined.run ⟨q1217TallyComponents T, q97ActualSomeSparseCell N A D
        (q97ActualNonweakProfileSupport N A D input.tau code) T k index⟩)
    exact execution.refinerOwners index refined

private theorem sparse_assembled_point_source
    {M N : LabeledMolecule} (gain : InitialGainSet M.data) {factorFamily : Family}
    {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d epsilon)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition94Variables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin splitting.numCases) (branch : (CutStaged.normalize (phases code)).Branch)
    (point : Definition94Variables d N.data.incidence)
    (member : point ∈ (goodnessContext input
      (actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases)
      (actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch)).restriction) :
    ∃ sourceState, sourceState ∈ input.support ∧
      splitting.Part code (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        input.full sourceState) ∧
      point = trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) := by
  obtain ⟨middle, ⟨sourceState, ⟨inSupport, inCell⟩, middleRead⟩, parentRead⟩ := member
  change stageMap trace input.full sourceState = middle at middleRead
  change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (trace.target_isFull input.full) middle = point at parentRead
  have chartRead : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full) (stageMap trace input.full sourceState) =
      trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full sourceState) :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full)).apply_symm_apply _
  refine ⟨sourceState, inSupport, inCell.1.1, ?_⟩
  exact parentRead.symm.trans
    ((congrArg (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (trace.target_isFull input.full)) middleRead).symm.trans chartRead)

private theorem sparse_classified_leaf_charge_readback
    {M N : LabeledMolecule} (gain : InitialGainSet M.data)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (trace : ODeletionPrefix M.data N.data) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) (L k : ℕ) :
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let F := q97ActualNonweakProfileNative N A
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    ∀ (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
      (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
      (code : Fin splitting.numCases) (T : F.incidence.proposition1217Tally)
      (_no44 : T.fortyFourCount = 0)
      (execution : q97ActualSomeSparseOwnerExecution N full thinR upper A D L
        (q97ActualNonweakProfileSupport N A D input.tau code)
        (q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true)
        T k (phases code))
      (branch : (CutStaged.normalize (phases code)).Branch),
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
    let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
    Classified input word leaf →
    ∃ index, ∃ refined : (execution.refiners index).Branch,
      let cell := q97ActualSomeSparseCell N A D
        (q97ActualNonweakProfileSupport N A D input.tau code) T k index
      let freeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
      let ctx : GoodnessContext d F.incidence := ⟨originalD.eps, cell, F.links, F.layers⟩
      let output := refined.run ⟨q1217TallyComponents T, cell⟩
      q1217ActualOutputState N.data N.wellFormed A true d ''
        (goodnessContext input word leaf).restriction ⊆ output.restriction ∧
      (q1217ActualRefinementGoodPositions freeGain ctx output).card ≤
        goodComponentCount input word leaf ∧
      (q1217ActualRefinementChargedPositions freeGain ctx ⟨q1217TallyComponents T, cell⟩).card ≤
        goodComponentCount input word leaf +
          (q1217FinalBadIndices F freeGain {ctx with restriction := output.restriction}
            output.molecule).card ∧
      (∀ point ∈ (goodnessContext input word leaf).restriction,
        k ≤ goodComponentCount input word leaf ∨
          T.steps.countP (fun sa => decide
            (F.incidence.IsGoodPiece sa.1 sa.2
              (q1217_actual_tally_splittingData
                (q1217PhysicalStateData (p1218_actual_output_splittingData N.data N.wellFormed A true D)
                  (q1217ActualOutputState N.data N.wellFormed A true d point)) T) ∨
                F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices F freeGain {ctx with restriction := output.restriction}
                output.molecule).card) ∧
      ((goodnessContext input word leaf).restriction = ∅ →
        T.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          goodComponentCount input word leaf) := by
  intro sourceD D F splitting measurable phases code T no44 execution branch word leaf classified
  obtain ⟨_legal, native, _nativeLegal, cells, history, valid, nativeSame, parentSame⟩ :=
    execution.phaseRead branch
  obtain ⟨index, refined, programSame⟩ := execution.programRead native
  let cell := q97ActualSomeSparseCell N A D
    (q97ActualNonweakProfileSupport N A D input.tau code) T k index
  let freeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
  let ctx : GoodnessContext d F.incidence := ⟨originalD.eps, cell, F.links, F.layers⟩
  let output := refined.run ⟨q1217TallyComponents T, cell⟩
  have nativeRead : output.molecule = history.map
      (fun sa => (CutComponent.remainderOf F.incidence sa.1).piece sa.2) := by
    exact (congrArg OperationTree.State.molecule programSame).symm.trans nativeSame
  have imageSubset : q1217ActualOutputState N.data N.wellFormed A true d ''
      (goodnessContext input word leaf).restriction ⊆ output.restriction := by
    have image := sparse_assembled_image_subset gain originalD input trace full A
      measurable phases code branch _ native cells
    exact image.trans (by rw [programSame])
  have sourceSame : outputMolecule word leaf =
      history.map (q97ActualNativeHistoryParentPiece N.data N.wellFormed A) ++
        q1217TallyComponents execution.fixedT := by
    change (branch.run (initialState (d := d) N.data)).molecule = _
    rw [parentSame]
    congr 1
    apply List.map_congr_left
    intro sa _member
    simp only [q97ActualNativeHistoryParentPiece, Finset.map_eq_image]
    rfl
  obtain ⟨_refinedLegal, _sound, _subset, _measurable, _elementary, _four, _charges,
    _owned, origins⟩ := execution.refinerOutputs index refined
  have historyNo44 : ∀ sa ∈ history,
      ¬ ((CutComponent.remainderOf F.incidence sa.1).piece sa.2).IsFortyFour := by
    intro sa inHistory shape
    have inOutput : (CutComponent.remainderOf F.incidence sa.1).piece sa.2 ∈ output.molecule := by
      rw [nativeRead]
      exact List.mem_map.mpr ⟨sa, inHistory, rfl⟩
    obtain ⟨m, n, different, atoms, _bond, _dm, _dn⟩ := shape
    have size : 2 ≤ ((CutComponent.remainderOf F.incidence sa.1).piece sa.2).atoms.card := by
      rw [atoms, Finset.card_pair different]
    obtain ⟨old, inT, equal⟩ := List.mem_map.mp (origins _ inOutput size)
    have raw : F.incidence.PieceIsFortyFour old.1 old.2 := by
      apply (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
        (generalCutOutputData_wellFormed N.data N.wellFormed A true).linePathWellFormed
        (generalCutOutputData_wellFormed N.data N.wellFormed A true).parentAcyclic
        (generalCutOutputData_isRegular N.data N.wellFormed A
          (N.data.incidence.isRegular_of_isFull full) true) old.1 old.2).mp
      rw [equal]
      exact ⟨m, n, different, atoms, _bond, _dm, _dn⟩
    exact (List.countP_eq_zero.mp no44 old inT) (decide_eq_true raw)
  have positions : ∀ i X, output.molecule[i]? = some X →
      InitialGainGoodness.Component.IsGood freeGain
        (⟨originalD.eps, q1217ActualOutputState N.data N.wellFormed A true d ''
          (goodnessContext input word leaf).restriction, F.links, F.layers⟩ :
            GoodnessContext d F.incidence) (output.molecule.take i) X →
      ∃ originalX, (outputMolecule word leaf)[i]? = some originalX ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalX := by
    intro i X atNative good
    rw [nativeRead] at atNative good
    exact q97_actual_native_history_corrected_good_readback input word leaf A history
      (fun sa member => (valid sa member).1) (q1217TallyComponents execution.fixedT)
      sourceSame historyNo44 classified i X atNative good
  let indices := (List.range (outputMolecule word leaf).length).filter fun i =>
    decide (∃ X, (outputMolecule word leaf)[i]? = some X ∧
      InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X)
  have countRead : ∀ (nativeRestriction : Set (Definition94Variables d F.incidence))
      (state : OperationTree.State F.incidence (Definition94Variables d F.incidence)),
      state.molecule = output.molecule →
      q1217ActualOutputState N.data N.wellFormed A true d ''
          (goodnessContext input word leaf).restriction ⊆ state.restriction →
      (q1217ActualRefinementGoodPositions freeGain
        (⟨originalD.eps, nativeRestriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) state).card ≤
        goodComponentCount input word leaf := by
    intro nativeRestriction state sameMolecule inside
    have subset : q1217ActualRefinementGoodPositions freeGain
        (⟨originalD.eps, nativeRestriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) state ⊆ indices.toFinset := by
      intro i member
      obtain ⟨_range, X, atNative, good⟩ := Finset.mem_filter.mp member
      have restricted := q1217_actual_corrected_good_restrict
        (ctx := (⟨originalD.eps, state.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence)) inside freeGain good
      -- The static context of the good-position counter is always the
      -- same native links/layers; callers supply precisely those values.
      change InitialGainGoodness.Component.IsGood freeGain
        (⟨originalD.eps, q1217ActualOutputState N.data N.wellFormed A true d ''
          (goodnessContext input word leaf).restriction, F.links, F.layers⟩ :
            GoodnessContext d F.incidence) (state.molecule.take i) X at restricted
      rw [sameMolecule] at atNative restricted
      obtain ⟨originalX, sourceAt, sourceGood⟩ := positions i X atNative restricted
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp sourceAt).1, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨originalX, sourceAt, sourceGood⟩
    have bound := Finset.card_le_card subset
    have nodup : indices.Nodup := List.nodup_range.filter _
    rw [List.toFinset_card_of_nodup nodup] at bound
    exact bound
  have goodCount : (q1217ActualRefinementGoodPositions freeGain ctx output).card ≤
      goodComponentCount input word leaf := countRead cell output rfl imageSubset
  refine ⟨index, refined, imageSubset, goodCount,
    (execution.cellCharge index refined).trans (Nat.add_le_add_right goodCount _), ?_, ?_⟩
  · intro point inside
    have nativePoint := imageSubset (Set.mem_image_of_mem _ inside)
    have cellSubset := (execution.refinerOutputs index refined).2.2.1
    have inCell : q1217ActualOutputState N.data N.wellFormed A true d point ∈ cell :=
      cellSubset nativePoint
    rcases execution.pointBudget index refined _ inCell with filled | sparse
    · exact Or.inl (filled.trans goodCount)
    · exact Or.inr (sparse.trans (Nat.add_le_add_right goodCount _))
  · intro blank
    have emptyImage : q1217ActualOutputState N.data N.wellFormed A true d ''
        (goodnessContext input word leaf).restriction ⊆ (∅ : Set (Definition94Variables d F.incidence)) := by
      have blankN : @Eq (Set (Definition73AllEdgeRealAssociatedVariables d N.data.incidence))
          (goodnessContext input word leaf).restriction ∅ := blank
      intro state imageMember
      obtain ⟨point, member, _read⟩ := imageMember
      have absent : point ∈ (∅ : Set (Definition73AllEdgeRealAssociatedVariables d N.data.incidence)) :=
        (congrArg (fun restriction : Set (Definition73AllEdgeRealAssociatedVariables d N.data.incidence) =>
          point ∈ restriction) blankN).mp member
      exact absent.elim
    have emptyCount := countRead ∅
      (⟨output.molecule, ∅⟩ : OperationTree.State F.incidence (Definition94Variables d F.incidence))
      rfl emptyImage
    exact (execution.emptyContextBudget index refined).trans emptyCount


/-- The SAME sparse-before-owner packet classifies its produced actual leaf.
Every B inventory entry reads its literal original no-weak carrier on the
entire actual original cell. This consumer performs no selection. -/
theorem q97_actual_some_sparse_produced_code_classified
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (lowerLayer : ThinLayer N.data.layers.bounds)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ) (sparseThreshold : ℕ)
    (measurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases →
        CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases)
    (produced : q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
      originalD input.presentations input.tau cTwo cThree cFour sparseThreshold code (phases code)) :
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let _D := q1218_actual_prefix_splittingData trace sourceD
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
      let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
      Classified input word leaf ∧
      ∀ X ∈ outputMolecule word leaf, X.IsThirtyThreeB →
        ∀ point ∈ (goodnessContext input word leaf).restriction,
          ∃ carrier : Finset N.data.incidence.Atom, X.atoms ⊆ carrier ∧
            ∃ pointD : N.data.incidence.SplittingData d,
              pointD.eps = originalD.eps ∧
              (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
              N.data.incidence.definition1216WeakDegeneracyCount pointD carrier = 0 := by
  intro sourceD D A splitting word
  dsimp only [q97ActualSomeSparseProducedAtPhase] at produced
  obtain ⟨_reference, _qualifiedReference, _referencePart, _prefixRun, _tail, complete,
    _prefixStart, _tailStart, _completeStart, _steps, _four, _prefixFour, _prefixShapes, no44,
    _referenceGoodB, _referenceUnionGain, _referenceStaticGain, _certificate, _epsilon, _clocks,
    _referenceLayers, _phases, _portPhases, _referenceLinks, _history, _portHistory, _operation,
    _physicalReaders, wholePart, _pointUnionGain, _phaseBound, execution⟩ := produced
  obtain ⟨execution⟩ := execution
  have regular := N.data.incidence.isRegular_of_isFull full
  have noFortyFour : ∀ sa ∈ complete.steps,
      ¬ (q97ActualNonweakProfileNative N A).incidence.PieceIsFortyFour sa.1 sa.2 := by
    intro sa recorded bad
    exact (List.countP_eq_zero.mp no44 sa recorded) (decide_eq_true bad)
  have inventory := sparse_profile_phase_inventory_and_lower_no_weak M N trace full R empty
    ordered lowerLayer sel.zetaU sourceD input.tau parameters.L sparseThreshold code
    (q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true)
    complete (phases code) execution noFortyFour wholePart
  intro branch leaf
  have lowerRead : ∀ X ∈ outputMolecule word leaf, X.IsThirtyThreeB →
      ∀ point ∈ (goodnessContext input word leaf).restriction,
        ∃ carrier : Finset N.data.incidence.Atom, X.atoms ⊆ carrier ∧
          ∃ pointD : N.data.incidence.SplittingData d,
            pointD.eps = originalD.eps ∧
            (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
            N.data.incidence.definition1216WeakDegeneracyCount pointD carrier = 0 := by
    intro X member shape point inside
    obtain ⟨state, _inSupport, part, pointRead⟩ := sparse_assembled_point_source
      gain input trace splitting measurable phases code branch point inside
    have parentMember : X ∈ (branch.run (initialState (d := d) N.data)).molecule := member
    obtain ⟨carrier, carrierInside, zero⟩ := (inventory branch).2
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state) part
      X parentMember shape
    refine ⟨carrier, carrierInside, q1217PhysicalStateData D point, rfl,
      (fun _edge => rfl), rfl, ?_⟩
    rw [pointRead]
    exact zero
  refine ⟨?_, lowerRead⟩
  intro i X atIndex
  have member := List.mem_of_getElem? atIndex
  have parentMember : X ∈ (branch.run (initialState (d := d) N.data)).molecule := member
  obtain ⟨⟨S, B, equal⟩, allowed⟩ := (inventory branch).1 X parentMember
  apply q97_actual_profile_corrected_class_of_allowed N (inheritedGain word leaf)
    (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X allowed
  intro shape
  rw [equal] at shape ⊢
  apply q97_actual_profile_uniform_thirtyThreeB_good N regular noTwo
    (goodnessContext input word leaf) S B shape
  intro point inside
  have originalShape : X.IsThirtyThreeB := by rw [equal]; exact shape
  obtain ⟨carrier, carrierInside, pointD, epsilonRead, velocities, clock, zero⟩ :=
    lowerRead X member originalShape point inside
  have atomsRead : X.atoms = B := (congrArg CutComponent.atoms equal).trans
    (CutComponent.piece_atoms (CutComponent.remainderOf N.data.incidence S) B)
  refine ⟨carrier, ?_, pointD, epsilonRead, velocities, clock, zero⟩
  exact (congrArg (fun atoms : Finset N.data.incidence.Atom => atoms ⊆ carrier) atomsRead).mp carrierInside


/-- Four indices of the supplied sparse/profile execution are transported at
those same history positions, then the original fixed suffix is added. -/
private theorem sparse_execution_original_four_count
    (N : LabeledMolecule) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (support : Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (gain : InitialGainSet (q97ActualNonweakProfileNative N A))
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally) (k : ℕ)
    (phase : CutStaged d (.leaf N.data N.wellFormed))
    (execution : q97ActualSomeSparseOwnerExecution N full thinR upper A D L support gain T k phase)
    (branch : (CutStaged.normalize phase).Branch) :
    GoodnessContext.fourCount (branch.run (initialState (d := d) N.data)).molecule =
      T.fourCount + execution.fixedT.fourCount := by
  obtain ⟨_legal, native, _nativeLegal, _cells, history, valid, nativeSame, parentSame⟩ :=
    execution.phaseRead branch
  obtain ⟨index, refined, programSame⟩ := execution.programRead native
  obtain ⟨_refinedLegal, _sound, _subset, _measurable, _elementary, nativeFour,
    _charges, _owned, _origins⟩ := execution.refinerOutputs index refined
  have historyFour : GoodnessContext.fourCount (history.map (fun sa =>
      (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence sa.1).piece sa.2)) =
        T.fourCount := by
    rw [← nativeSame]
    exact (congrArg (fun state => GoodnessContext.fourCount state.molecule) programSame).trans nativeFour
  rw [parentSame]
  exact q97_actual_native_parent_history_fixed_four N full A history
    (fun sa member => (valid sa member).1) T.fourCount historyFour execution.fixedT

set_option cleanup.letToHave false in
/-- The actual sparse cell charge reaches the original corrected-good count
at the same history indices, while the entire final native J remains literal.
The empty original cell is paid through the same molecule in empty context,
without asserting that its larger native profile envelope is empty. -/
theorem q97_actual_some_sparse_produced_code_charge_readback
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (lowerLayer : ThinLayer N.data.layers.bounds)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ) (sparseThreshold : ℕ)
    (measurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases →
        CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases)
    (produced : q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
      originalD input.presentations input.tau cTwo cThree cFour sparseThreshold code (phases code)) :
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let F := q97ActualNonweakProfileNative N A
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
      let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
      Classified input word leaf ∧
      ∃ (complete : F.incidence.proposition1217Tally)
        (execution : q97ActualSomeSparseOwnerExecution N full R sel.zetaU A D parameters.L
          (q97ActualNonweakProfileSupport N A D input.tau code) freeGain complete
          sparseThreshold (phases code)),
        (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
          proposition1217Gain d
            (complete.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)))
            complete.fourCount ∧
        ∃ index, ∃ refined : (execution.refiners index).Branch,
          let cell := q97ActualSomeSparseCell N A D
            (q97ActualNonweakProfileSupport N A D input.tau code) complete sparseThreshold index
          let ctx : GoodnessContext d F.incidence := ⟨originalD.eps, cell, F.links, F.layers⟩
          let output := refined.run ⟨q1217TallyComponents complete, cell⟩
          q1217ActualOutputState N.data N.wellFormed A true d ''
            (goodnessContext input word leaf).restriction ⊆ output.restriction ∧
          q97ActualProfileOwnerFamily N.data N.wellFormed A
            (q1218_actual_prefix_splittingData trace originalD) originalD.eps freeGain output ∧
          (q1217ActualRefinementGoodPositions freeGain ctx output).card ≤
            goodComponentCount input word leaf ∧
          (q1217ActualRefinementChargedPositions freeGain ctx
            ⟨q1217TallyComponents complete, cell⟩).card ≤
            goodComponentCount input word leaf +
              (q1217FinalBadIndices F freeGain {ctx with restriction := output.restriction}
                output.molecule).card ∧
          ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (goodComponentCount input word leaf +
                  (q1217FinalBadIndices F freeGain {ctx with restriction := output.restriction}
                    output.molecule).card) complete.fourCount ∨
            (complete.fourCount : ℝ) ≤
              (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
                upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) ∧
          (∀ point ∈ (goodnessContext input word leaf).restriction,
            sparseThreshold ≤ goodComponentCount input word leaf ∨
              (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d
                  (goodComponentCount input word leaf +
                    (q1217FinalBadIndices F freeGain {ctx with restriction := output.restriction}
                      output.molecule).card) complete.fourCount) ∧
          ((goodnessContext input word leaf).restriction = ∅ →
            (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d (goodComponentCount input word leaf) complete.fourCount) := by
  intros sourceD D A F splitting word freeGain
  have classRead :
      ∀ branch : (CutStaged.normalize (phases code)).Branch,
        Classified input word
          (actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch) := by
    intro branch
    exact (q97_actual_some_sparse_produced_code_classified M N gain trace R empty ordered
      sel lower full noTwo lowerLayer originalD input cTwo cThree cFour sparseThreshold
      measurable phases code produced branch).1
  dsimp only [q97ActualSomeSparseProducedAtPhase] at produced
  obtain ⟨_reference, referencePacket⟩ := produced
  obtain ⟨_prefixRun, _tail, complete, facts⟩ := referencePacket.2.2
  let targetGain : ℝ :=
    (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ)
  let fourCap : ℝ :=
    (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
      upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)
  have no44 : complete.fortyFourCount = 0 := facts.2.2.2.2.2.2.2.1
  have referenceFacts := facts.2.2.2.2.2.2.2.2
  have staticGain :
      targetGain ≤ proposition1217Gain d
        (complete.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)))
        complete.fourCount := referenceFacts.2.2.1
  have certificateRead :
      targetGain ≤ proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
        complete.fourCount ∨ (complete.fourCount : ℝ) ≤ fourCap :=
    referenceFacts.2.2.2.1
  have factsAfterCertificate := referenceFacts.2.2.2.2
  have finalFacts := factsAfterCertificate.2.2.2.2.2.2.2.2.2.2.2
  have pointUnionGain :
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        splitting.Part code state →
        targetGain ≤ proposition1217Gain d
          (complete.steps.countP (fun sa => decide
            (F.incidence.IsGoodPiece sa.1 sa.2
              (q1217_actual_tally_splittingData
                (q1217PhysicalStateData
                  (p1218_actual_output_splittingData N.data N.wellFormed A true D)
                  (q1217ActualOutputState N.data N.wellFormed A true d
                    (trace.stateTransport state))) complete) ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount :=
    finalFacts.1
  have executionAvailable :
      Nonempty (q97ActualSomeSparseOwnerExecution N full R sel.zetaU A D parameters.L
        (q97ActualNonweakProfileSupport N A D input.tau code) freeGain complete
        sparseThreshold (phases code)) := finalFacts.2.2
  obtain ⟨execution⟩ := executionAvailable
  intro branch leaf
  have classified : Classified input word leaf := classRead branch
  obtain ⟨index, refined, leafFacts⟩ :=
    sparse_classified_leaf_charge_readback (M := M) (N := N)
      (factorFamily := factorFamily) (d := d) gain originalD input trace full R sel.zetaU A
      parameters.L sparseThreshold measurable phases code complete no44 execution branch classified
  refine ⟨classified, complete, execution, staticGain, index, refined, ?_⟩
  intros cell ctx output
  let originalCtx : GoodnessContext d N.data.incidence := goodnessContext input word leaf
  let goodTotal : ℕ := goodComponentCount input word leaf
  let finalJ : ℕ := (q1217FinalBadIndices F freeGain
    {ctx with restriction := output.restriction} output.molecule).card
  let pointCount := fun point : Definition94Variables d N.data.incidence =>
    complete.steps.countP (fun sa => decide
      (F.incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData
          (q1217PhysicalStateData (p1218_actual_output_splittingData N.data N.wellFormed A true D)
            (q1217ActualOutputState N.data N.wellFormed A true d point)) complete) ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
  have image :
      q1217ActualOutputState N.data N.wellFormed A true d '' originalCtx.restriction ⊆
        output.restriction := leafFacts.1
  have nativeGood :
      (q1217ActualRefinementGoodPositions freeGain ctx output).card ≤ goodTotal :=
    leafFacts.2.1
  have charged :
      (q1217ActualRefinementChargedPositions freeGain ctx
        ⟨q1217TallyComponents complete, cell⟩).card ≤ goodTotal + finalJ := leafFacts.2.2.1
  have pointBudgetRead :
      ∀ point : Definition94Variables d N.data.incidence, point ∈ originalCtx.restriction →
        sparseThreshold ≤ goodTotal ∨ pointCount point ≤ goodTotal + finalJ := leafFacts.2.2.2.1
  have emptyBudgetRead :
      originalCtx.restriction = ∅ →
        complete.steps.countP (fun sa => decide (F.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          goodTotal := leafFacts.2.2.2.2
  have ownerRead :
      q97ActualProfileOwnerFamily N.data N.wellFormed A
        (q1218_actual_prefix_splittingData trace originalD) originalD.eps freeGain output := by
    have currentEps : D.eps = originalD.eps :=
      (q1218_actual_prefix_splittingData_readers trace sourceD).1.trans
        (show sourceD.eps = originalD.eps from rfl)
    have originalEps :
        (q1218_actual_prefix_splittingData trace originalD).eps = originalD.eps :=
      (q1218_actual_prefix_splittingData_readers trace originalD).1
    simpa only [q97ActualProfileOwnerFamily, ActualUniformStrongPairPorts,
      SplittingData.epsOneMinusUpsilon, currentEps, originalEps]
      using execution.refinerOwners index refined
  have gainMono :
      ∀ first second : ℕ, first ≤ second →
        proposition1217Gain d first complete.fourCount ≤
          proposition1217Gain d second complete.fourCount := by
    intro first second bound
    dsimp only [proposition1217Gain]
    have weighted : upsilon d / 2 * (first : ℝ) ≤ upsilon d / 2 * (second : ℝ) :=
      mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr bound)
        (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
    exact sub_le_sub_right weighted ((d : ℝ) * (complete.fourCount : ℝ))
  have initialCredit := q97_actual_structural_thirtyThreeA_count_le_initial_charge
    (generalCutOutputData_wellFormed N.data N.wellFormed A true).linePathWellFormed
    (generalCutOutputData_wellFormed N.data N.wellFormed A true).parentAcyclic
    (generalCutOutputData_isRegular N.data N.wellFormed A
      (N.data.incidence.isRegular_of_isFull full) true) freeGain complete ctx
  have aCount : complete.toproposition1217Run.thirtyThreeACount ≤ goodTotal + finalJ :=
    initialCredit.trans charged
  have gainRead :
      targetGain ≤ proposition1217Gain d (goodTotal + finalJ) complete.fourCount ∨
        (complete.fourCount : ℝ) ≤ fourCap :=
    certificateRead.elim
      (fun aGain => Or.inl
        (aGain.trans (gainMono complete.toproposition1217Run.thirtyThreeACount
          (goodTotal + finalJ) aCount)))
      (fun fourBound => Or.inr fourBound)
  have pointGainRead :
      ∀ point : Definition94Variables d N.data.incidence, point ∈ originalCtx.restriction →
        sparseThreshold ≤ goodTotal ∨
          targetGain ≤ proposition1217Gain d (goodTotal + finalJ) complete.fourCount := by
    intro point inside
    rcases pointBudgetRead point inside with filled | sparse
    · exact Or.inl filled
    · obtain ⟨state, sourceFacts⟩ := sparse_assembled_point_source
        (epsilon := originalD.eps) gain input trace splitting measurable phases code branch point inside
      have part := sourceFacts.2.1
      have pointRead := sourceFacts.2.2
      have sourceGain := pointUnionGain
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state) part
      have gainAtPoint :
          targetGain ≤ proposition1217Gain d (pointCount point) complete.fourCount := by
        dsimp only [pointCount]
        rw [pointRead]
        exact sourceGain
      exact Or.inr (gainAtPoint.trans (gainMono (pointCount point) (goodTotal + finalJ) sparse))
  have emptyGainRead :
      originalCtx.restriction = ∅ →
        targetGain ≤ proposition1217Gain d goodTotal complete.fourCount := by
    intro blank
    have emptyCountRead := emptyBudgetRead blank
    have emptyMono := gainMono _ goodTotal emptyCountRead
    exact staticGain.trans emptyMono
  exact ⟨image, ownerRead, nativeGood, charged, gainRead,
    pointGainRead, emptyGainRead⟩


/-- Pay the Four and EMPTY cost of the SUPPLIED actual sparse/profile
execution. This reads no new tally, refiner, profile or existential packet;
the charge and owner caller can retain exactly its selected witness. -/
theorem q97_actual_some_sparse_execution_four_empty_budget
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (seven : 2 ≤ K.cSeven) (reduction : q1213OriginalReduction M K)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (support : Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (freeGain : InitialGainSet (q97ActualNonweakProfileNative N A))
    (complete : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally)
    (sparseThreshold : ℕ) (phase : CutStaged d (.leaf N.data N.wellFormed))
    (execution : q97ActualSomeSparseOwnerExecution N full R sel.zetaU A D L support freeGain
      complete sparseThreshold phase) (branch : (CutStaged.normalize phase).Branch) :
    GoodnessContext.fourCount (branch.run (initialState (d := d) N.data)).molecule =
        complete.fourCount + execution.fixedT.fourCount ∧
      (execution.fixedT.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
        (M.data.layers.rootLineNumber : ℝ) + (trace.stepCount : ℝ) ∧
      (GoodnessContext.badCount (branch.run (initialState (d := d) N.data)).molecule : ℝ) ≤
        (complete.fourCount : ℝ) + 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) +
          (M.data.layers.rootLineNumber : ℝ) + (trace.stepCount : ℝ) := by
  have four := sparse_execution_original_four_count N full R sel.zetaU A D L support freeGain
    complete sparseThreshold phase execution branch
  have outer := q1215_actual_some_outer_cost_of_source_clauses M N sourceClauseB sourceForests
    trace chosen budget R empty cap ordered closed positive sel lower seven reduction numericConstants Aᶜ
  have fixedFour : (execution.fixedT.fourCount : ℝ) ≤
      20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by
    have bound := (Nat.cast_le (α := ℝ)).mpr execution.fixedFour
    push_cast at bound
    exact bound.trans outer
  have rootBudget : N.data.incidence.bondComponentNumber Finset.univ +
      GoodnessContext.emptyEndCount N.data.incidence ≤
        M.data.layers.rootLineNumber + trace.stepCount :=
    q97_actual_prefix_component_empty_budget_of_source_clauses
      (⟨M, gain⟩ : InitialGainMolecule) sourceClauseB sourceLifespans trace
  have emptyBound : GoodnessContext.emptyEndCount N.data.incidence ≤
      M.data.layers.rootLineNumber + trace.stepCount :=
    (Nat.le_add_left _ _).trans rootBudget
  have emptyReal := (Nat.cast_le (α := ℝ)).mpr emptyBound
  push_cast at emptyReal
  refine ⟨four, fixedFour, emptyReal, ?_⟩
  change ((GoodnessContext.fourCount (branch.run (initialState (d := d) N.data)).molecule +
    GoodnessContext.emptyEndCount N.data.incidence : ℕ) : ℝ) ≤ _
  rw [four]
  push_cast
  linarith only [fixedFour, emptyReal]


/-- The SAME produced sparse/profile phase retains its positive Four term and
pays the literal fixed suffix and EMPTY count from original source facts. -/
theorem q97_actual_some_sparse_produced_code_four_empty_budget
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (one : AtomLayer M.data.layers.bounds)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ first second, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first)) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments) (lowerLayer : ThinLayer N.data.layers.bounds)
    {factorFamily : Family} {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (seven : 2 ≤ K.cSeven) (reduction : q1213OriginalReduction M K)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (cTwo cThree cFour : ℝ) (sparseThreshold : ℕ)
    (measurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases →
        CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) (q97ActualFreeSparseSourceData M.data originalD)).numCases)
    (produced : q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
      originalD input.presentations input.tau cTwo cThree cFour sparseThreshold code (phases code)) :
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let F := q97ActualNonweakProfileNative N A
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting measurable phases
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
      let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting measurable phases code branch
      ∃ (complete : F.incidence.proposition1217Tally)
        (execution : q97ActualSomeSparseOwnerExecution N full R sel.zetaU A D parameters.L
          (q97ActualNonweakProfileSupport N A D input.tau code) freeGain complete
          sparseThreshold (phases code)),
        GoodnessContext.fourCount (outputMolecule word leaf) =
          complete.fourCount + execution.fixedT.fourCount ∧
        (execution.fixedT.fourCount : ℝ) ≤
          20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
          (M.data.layers.rootLineNumber : ℝ) + (trace.stepCount : ℝ) ∧
        (badCount word leaf : ℝ) ≤
          (complete.fourCount : ℝ) + 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) +
            (M.data.layers.rootLineNumber : ℝ) + (trace.stepCount : ℝ) := by
  intro sourceD D A F splitting word freeGain branch leaf
  obtain ⟨_classified, complete, execution, _staticGain, _index, _refined, _image,
    _owners, _nativeGood, _charged, _certificate, _pointGain, _blankGain⟩ :=
    q97_actual_some_sparse_produced_code_charge_readback M N gain trace R empty ordered sel lower
      full noTwo lowerLayer originalD input cTwo cThree cFour sparseThreshold measurable phases code produced branch
  have paid := q97_actual_some_sparse_execution_four_empty_budget M N gain trace
    sourceClauseB sourceForests sourceLifespans
    (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) budget
    R empty ordered sel lower full cap closed positive seven reduction numericConstants
    A D parameters.L (q97ActualNonweakProfileSupport N A D input.tau code)
    freeGain complete sparseThreshold (phases code) execution branch
  exact ⟨complete, execution, paid⟩



private def sparse_assembled_first_branch_equiv
    {M N : LabeledMolecule} (gain : InitialGainSet M.data) {d : ℕ}
    (full : M.data.IsFull) (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed)) :
    (actualNonweakProfileAssembledWord gain full trace splitting measurable phases).preSplit.Branch ≃
      Fin splitting.numCases where
  toFun first := by
    cases first with
    | split code rest => cases rest; exact code
  invFun code := .split code .leaf
  left_inv := by
    intro first
    cases first with
    | split code rest => cases rest; rfl
  right_inv _ := rfl

private theorem sparse_assembled_word_card
    {M N : LabeledMolecule} (gain : InitialGainSet M.data) {d : ℕ}
    (full : M.data.IsFull) (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (measurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed)) :
    Fintype.card (Leaf (actualNonweakProfileAssembledWord gain full trace splitting measurable phases)) =
      ∑ code : Fin splitting.numCases, (CutStaged.normalize (phases code)).subCases := by
  rw [Proposition97Blueprint.card_leaf_eq_sum]
  refine Fintype.sum_equiv
    (sparse_assembled_first_branch_equiv gain full trace splitting measurable phases) _ _ ?_
  intro first
  cases first with
  | split code rest => cases rest; exact card_branch _

/-- One natural tally selection, followed by one sparse-before-owner phase
per active coarse code, assembled into a single actual original Word. Empty
qualified codes keep a literal leaf. The cardinal is the real sum of phase
cases, so the later sparse fee is charged without an extra binary split. -/
theorem q97_actual_some_nonweak_sparse_word_of_source_clauses_with_budget_layers
    {parameters : MoleculeData.Definition320Parameters} {factorFamily : Family} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
    (one : AtomLayer M.data.layers.bounds)
    (budgetLayers : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ budgetLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) (sparseThreshold : ℕ) :
    let presentations := input.presentations
    let tau := input.tau
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let _atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let _ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let _bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet sourceD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData sourceD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              sourceD.eps) ∧
      ∃ partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            splitting.Part code state},
      ∃ phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed),
        (∀ code : Fin splitting.numCases,
          (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phases code = .leaf) ∨
          q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
            originalD input.presentations tau cTwo cThree cFour sparseThreshold code (phases code)) ∧
        let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
        Fintype.card (Leaf word) = ∑ code : Fin splitting.numCases,
          (CutStaged.normalize (phases code)).subCases ∧
        (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
        (∀ leaf : Leaf word, GainPaidOnce (epsilon := originalD.eps) word leaf) ∧
        ∀ code : Fin splitting.numCases,
          qualified ∩ {state | splitting.Part code state} = ∅ →
          ∀ branch : (CutStaged.normalize (phases code)).Branch,
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹' qualified ∩
              originalCell input word
                (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                  partMeasurable phases code branch) = ∅ := by
  intro presentations tau sourceD D Y originalV G A band bandWf _atoms _ports _bandD bandReader splitting qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact, sources⟩ :=
    q97_actual_some_nonweak_sparse_cells_of_source_clauses_with_budget_layers M N gain sourceLowest sourceClauseB
      sourceForests sourceLayerCap tau one budgetLayers trace budget R empty cap ordered forests zero positive
      sel lower sameCutoff regular noTwo full reduction seven numericConstants thinConstants
      lowerLayer selected d originalD input.presentations cTwo cThree cFour threePower fourPower
      fivePower large sparseThreshold
  have choosePhase : ∀ code : Fin splitting.numCases,
      ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
        (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phase = .leaf) ∨
        q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
          originalD input.presentations tau cTwo cThree cFour sparseThreshold code phase := by
    intro code
    rcases sources code with emptyCell | produced
    · exact ⟨.leaf, Or.inl ⟨emptyCell, rfl⟩⟩
    · obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
        prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
        referenceGoodB, referenceUnionGain, referenceStaticGain, certificate, epsilon, clocks, referenceLayers,
        phases, portPhases, referenceLinks, history, portHistory, operation, physicalReaders,
        wholePart, pointUnionGain, phase, bound, execution⟩ := produced
      refine ⟨phase, Or.inr ?_⟩
      dsimp only [q97ActualSomeSparseProducedAtPhase]
      refine ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
        prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44, ?_⟩
      exact ⟨referenceGoodB, referenceUnionGain, referenceStaticGain, certificate, epsilon, clocks, referenceLayers,
        phases, portPhases, referenceLinks, history, portHistory, operation, physicalReaders,
        wholePart, pointUnionGain, bound, execution⟩
  choose phases chosen using choosePhase
  have phaseLegal : ∀ code : Fin splitting.numCases,
      ∀ branch : (CutStaged.normalize (phases code)).Branch,
        branch.Legal (initialState (d := d) N.data) := by
    intro code
    rcases chosen code with emptySlot | produced
    · obtain ⟨_emptyCell, phaseLeaf⟩ := emptySlot
      rw [phaseLeaf]
      intro branch
      cases branch
      exact True.intro
    · dsimp only [q97ActualSomeSparseProducedAtPhase] at produced
      obtain ⟨_reference, _qualifiedReference, _referencePart, _prefixRun, _tail, _complete,
        _prefixStart, _tailStart, _completeStart, _steps, _four, _prefixFour, _prefixShapes, _no44,
        _referenceGoodB, _referenceUnionGain, _referenceStaticGain, _certificate, _epsilon, _clocks, _referenceLayers,
        _phases, _portPhases, _referenceLinks, _history, _portHistory, _operation, _physicalReaders,
        _wholePart, _pointUnionGain, _bound, execution⟩ := produced
      obtain ⟨packet⟩ := execution
      exact fun branch => (packet.phaseRead branch).1
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    originalParts, phases, chosen, ?_⟩
  intro word
  have legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1)) := by
    rintro ⟨first, second⟩
    cases first with
    | split code rest => cases rest; exact phaseLegal code second
  refine ⟨sparse_assembled_word_card gain input.full trace splitting originalParts phases,
    legal, fun leaf => gainPaidOnce_of_legal input word leaf (legal leaf), ?_⟩
  intro code emptyCell branch
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro state ⟨insideQualified, insideLeaf⟩
  have insidePart : splitting.Part code
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state) :=
    insideLeaf.1.1
  have impossible : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state ∈
      qualified ∩ {state | splitting.Part code state} := ⟨insideQualified, insidePart⟩
  rw [emptyCell] at impossible
  exact impossible

/-- The original filtered-prefix entry projects the same core once. -/
theorem q97_actual_some_nonweak_sparse_word_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} {factorFamily : Family} (M N : LabeledMolecule) (gain : InitialGainSet M.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) (sparseThreshold : ℕ) :
    let presentations := input.presentations
    let tau := input.tau
    let sourceD := q97ActualFreeSparseSourceData M.data originalD
    let D := q1218_actual_prefix_splittingData trace sourceD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let _atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let _ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let _bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A sourceD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet sourceD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData sourceD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              sourceD.eps) ∧
      ∃ partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            splitting.Part code state},
      ∃ phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed),
        (∀ code : Fin splitting.numCases,
          (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phases code = .leaf) ∨
          q97ActualSomeSparseProducedAtPhase M N gain trace R sel lower full lowerLayer
            originalD input.presentations tau cTwo cThree cFour sparseThreshold code (phases code)) ∧
        let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
        Fintype.card (Leaf word) = ∑ code : Fin splitting.numCases,
          (CutStaged.normalize (phases code)).subCases ∧
        (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
        (∀ leaf : Leaf word, GainPaidOnce (epsilon := originalD.eps) word leaf) ∧
        ∀ code : Fin splitting.numCases,
          qualified ∩ {state | splitting.Part code state} = ∅ →
          ∀ branch : (CutStaged.normalize (phases code)).Branch,
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹' qualified ∩
              originalCell input word
                (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                  partMeasurable phases code branch) = ∅ := by
  exact q97_actual_some_nonweak_sparse_word_of_source_clauses_with_budget_layers (parameters := parameters) (factorFamily := factorFamily) M N gain sourceLowest sourceClauseB sourceForests
    sourceLayerCap one (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) trace budget R empty cap ordered
    forests zero positive (K := K) sel lower sameCutoff regular noTwo
    full reduction seven numericConstants thinConstants lowerLayer selected d originalD
    input cTwo cThree cFour threePower fourPower fivePower large sparseThreshold


end
end Boltzmann.HardSphere.Proposition97Qualified
