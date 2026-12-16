module

public import Boltzmann.Estimates.Prop97ActualFreeSparseStopping
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerFullFinish
public import Boltzmann.Estimates.Prop97ActualFixedTallySparseStopping
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses

/-!
# The actual sparse stopping backend for the selected physical tally

Execute the supplied whole tally on the same actual free molecule. Its
allowed raw shapes give the small initial inventory; each sparse cell
then receives one certified refinement and one final fixed-port profile.
The tally is fixed before these continuations and is never chosen again.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular ActualGeneralFreeFullness

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sourceData_link_iff (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (first second : data.incidence.BottomEnd) :
    (q97ActualFreeSparseSourceData data D).initialLink first.val second.val ↔
      Sym2.mk first second ∈ data.links.linkPairFinset := by
  constructor
  · rintro ⟨a, b, sameA, sameB, linked⟩
    have aEq : a = first := Subtype.ext sameA
    have bEq : b = second := Subtype.ext sameB
    simpa only [aEq, bEq] using linked
  · intro linked
    exact ⟨first, second, rfl, rfl, linked⟩

private theorem tally_exceptionalCounts_eq_zero {M : RawIncidence}
    (T : M.proposition1217Tally)
    (noExceptional : ∀ sa ∈ T.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2) :
    T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  constructor
  · change T.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (noExceptional sa member).1
  · change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (noExceptional sa member).2

private theorem compose_certified {M : RawIncidence} {V : Type} [MeasurableSpace V] :
    ∀ (tree : OperationTree M V) (next : tree.Branch → OperationTree M V),
      SplitCertified tree → (∀ branch, SplitCertified (next branch)) →
      SplitCertified (q1217RefinementTreeCompose tree next)
  | .leaf, _, _, certified => certified .leaf
  | .cut _ _ tree, next, certified, tails =>
      compose_certified tree (fun branch => next (.cut branch)) certified
        (fun branch => tails (.cut branch))
  | .split _ _ trees, next, certified, tails =>
      ⟨certified.1, certified.2.1, fun j =>
        compose_certified (trees j) (fun branch => next (.split j branch))
          (certified.2.2 j) (fun branch => tails (.split j branch))⟩

private def profileOperations (F : MoleculeData) (wf : F.WellFormed)
    (mol : F.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    OperationTree F.incidence (Definition94Variables d F.incidence) :=
  .split (q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).numCases
    (fun code => {state | (q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).Part code state})
    (fun _ => .leaf)

private theorem profileOperations_certified (F : MoleculeData) (wf : F.WellFormed)
    (mol : F.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    SplitCertified (profileOperations F wf mol d epsilon) :=
  ⟨(q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).existsUnique_part,
    fun code => (measurableSet_singleton code).preimage
      (q1217_actual_primitive_port_cell_splitting_measurable F wf mol d epsilon),
    fun _ => True.intro⟩

private theorem profileOperations_legal (F : MoleculeData) (wf : F.WellFormed)
    (mol : F.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ)
    (state : OperationTree.State F.incidence (Definition94Variables d F.incidence))
    (branch : (profileOperations F wf mol d epsilon).Branch) : branch.Legal state := by
  cases branch with
  | split _ branch =>
      cases branch
      exact ⟨(q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).existsUnique_part,
        True.intro⟩

private theorem profileOperations_cases (F : MoleculeData) (wf : F.WellFormed)
    (mol : F.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    (profileOperations F wf mol d epsilon).subCases =
      (q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).numCases := by
  simp only [profileOperations, OperationTree.subCases, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

private theorem elementary_card_le_two {M : RawIncidence} {X : M.CutComponent}
    (elementary : X.IsElementary) : X.atoms.card ≤ 2 := by
  rcases elementary with ⟨n, atoms, _⟩ | ⟨n, atoms, _⟩ | ⟨n, atoms, _⟩ |
    ⟨m, n, different, atoms, _⟩ | ⟨m, n, different, atoms, _⟩
  · rw [atoms]; simp
  · rw [atoms]; simp
  · rw [atoms]; simp
  · rw [atoms, Finset.card_pair different]
  · rw [atoms, Finset.card_pair different]

private theorem tally_small_inventory {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (T : M.proposition1217Tally)
    (noExceptional : ∀ sa ∈ T.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2) :
    ∀ X ∈ q1217TallyComponents T,
      X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour := by
  intro X member
  have elementary := q1217_actual_tally_component_elementary path acyclic regular T member
  obtain ⟨sa, atStep, rfl⟩ := List.mem_map.mp member
  refine ⟨elementary_card_le_two elementary, ?_, ?_⟩
  · intro bad
    exact (noExceptional sa atStep).1
      ((CutComponent.piece_remainderOf_isThirtyThreeB_iff M path acyclic regular sa.1 sa.2).mp bad)
  · intro bad
    exact (noExceptional sa atStep).2
      ((CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular sa.1 sa.2).mp bad)

private theorem good_positions_profile_mono {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (output : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (cell : Set (Definition94Variables d data.incidence)) :
    q1217ActualRefinementGoodPositions gain ctx output ⊆
      q1217ActualRefinementGoodPositions gain ctx ⟨output.molecule, output.restriction ∩ cell⟩ := by
  intro i member
  dsimp only [q1217ActualRefinementGoodPositions] at member ⊢
  obtain ⟨inRange, X, atX, good⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨inRange, X, atX,
    q1217_actual_corrected_good_restrict Set.inter_subset_left gain good⟩

private theorem initial_old_good_le_final_corrected
    {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (T : data.incidence.proposition1217Tally)
    (output : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (index : ℕ → ℕ) (increasing : StrictMono index)
    (kept : ∀ j Y, (q1217TallyComponents T)[j]? = some Y →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
        ∃ Z, output.molecule[index j]? = some Z ∧
          InitialGainGoodness.Component.IsGood gain
            ({ ctx with restriction := output.restriction } : GoodnessContext d data.incidence)
            (output.molecule.take (index j)) Z) :
    ctx.goodCount (q1217TallyComponents T) ≤
      (q1217ActualRefinementGoodPositions gain ctx output).card := by
  have imageSubset : (ctx.goodIndices (q1217TallyComponents T)).image index ⊆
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
  have cardinal := Finset.card_le_card imageSubset
  rw [Finset.card_image_of_injective _ increasing.injective] at cardinal
  exact (ctx.goodCount_eq_card_goodIndices (q1217TallyComponents T)).trans_le cardinal

/-- Continue the already selected actual whole tally through the bounded-rho
sparse classifier, certified refinement and final fixed-port profile. The
real parent phase has the same cases, cell pullback and mapped cut history.
A filled nonempty terminal cell pays the supplied scalar reward, strictly
below the SAME actual sparse integer threshold, in final corrected good positions. -/
theorem actual_leaf_fixed_tally_sparse_stopping_of_source_forests
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceForests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (k : ℕ) (reward : ℝ) (reward_lt_k : reward < (k : ℝ))
    (T : (generalCutOutputData (word.target leaf.1)
      (word.trace leaf.1).target_wellFormed A true).incidence.proposition1217Tally)
    (whole : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps,
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsTwo sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThree sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsFour sa.1 sa.2 ∨
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2) :
    let N := word.target leaf.1
    let wf : N.WellFormed := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let wfF : F.WellFormed := generalCutOutputData_wellFormed N wf A true
    let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) sourceD
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let R : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N wf A true d ∘ (word.trace leaf.1).stateTransport) '' originalBase
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    freeD.eps = epsilon ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (let splitting := q1217ActualSparseWitnessSplitting freeD T k
       let cell := fun index : Fin splitting.numCases =>
         R ∩ {state | splitting.Part index state}
       let ctx := fun index : Fin splitting.numCases =>
         (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
       splitting.numCases ≤
         (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ k ∧
       (∀ index, q1217SparseWitnessCount
           ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) < k →
         ∀ state ∈ cell index,
           T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD state) T) =
             q1217SparseWitnessCount
               ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) ∧
           ∀ sa ∈ T.steps, F.incidence.IsGoodPiece sa.1 sa.2
             (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD state) T) →
             ∃ (slot : Fin k) (step : T.steps.toFinset) (witness : q1217GoodWitness F.incidence),
               ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) slot =
                 some (step, witness) ∧ step.val = sa) ∧
       ∃ refiner : Fin splitting.numCases →
           OperationTree F.incidence (Definition94Variables d F.incidence),
         (∀ index, (refiner index).subCases ≤ 2 ^ Fintype.card F.incidence.Atom ∧
           SplitCertified (refiner index) ∧
           ∀ branch : (refiner index).Branch,
             let output := branch.run ⟨q1217TallyComponents T, cell index⟩
             let outputCtx : GoodnessContext d F.incidence :=
               { ctx index with restriction := output.restriction }
             branch.Legal ⟨q1217TallyComponents T, cell index⟩ ∧ output.molecule.Sound ∧
             output.restriction ⊆ cell index ∧
             (∀ X ∈ output.molecule, X.IsElementary) ∧
             GoodnessContext.fourCount output.molecule = T.fourCount ∧
             (q1217ActualRefinementChargedPositions gain (ctx index)
               ⟨q1217TallyComponents T, cell index⟩).card ≤
                 (q1217ActualRefinementChargedPositions gain (ctx index) output).card ∧
             (∀ (i : ℕ) (X : F.incidence.CutComponent),
               List.get?Internal output.molecule i = some X → X.IsThirtyThreeA →
               ∀ n n', X.atoms = {n, n'} → F.incidence.OvParent n n' →
                 ¬ F.incidence.PrimitivePair F.layers n n' →
                 InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
             (∃ position : ℕ → ℕ, StrictMono position ∧
               ∀ (j : ℕ) (Y : F.incidence.CutComponent),
               List.get?Internal (q1217TallyComponents T) j = some Y →
               InitialGainGoodness.Component.IsGood gain (ctx index)
                 ((q1217TallyComponents T).take j) Y →
                 ∃ Z : F.incidence.CutComponent,
                   List.get?Internal output.molecule (position j) = some Z ∧
                   InitialGainGoodness.Component.IsGood gain outputCtx
                     (output.molecule.take (position j)) Z)) ∧
         (let next := fun index : Fin splitting.numCases =>
            q1217RefinementTreeCompose (refiner index) (fun branch =>
              OperationTree.split
                (q1217ActualPrimitivePortCellSplitting F wfF
                  (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule d epsilon).numCases
                (fun code => {state | (q1217ActualPrimitivePortCellSplitting F wfF
                  (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule d epsilon).Part code state})
                (fun _ => .leaf))
          let program := q1217RefinementTreeCompose
            (OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
              (T.steps.map Prod.snd) 0)
            (fun _ => OperationTree.split splitting.numCases
              (fun index => {state | splitting.Part index state}) next)
          let initialFree : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
            ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩
          (∀ native : program.Branch,
            ∃ index : Fin splitting.numCases, ∃ refined : (refiner index).Branch,
              let refinedOutput := refined.run ⟨q1217TallyComponents T, cell index⟩
              ∃ profile : Fin (q1217ActualPrimitivePortCellSplitting F wfF
                  refinedOutput.molecule d epsilon).numCases,
                let output := native.run initialFree
                output = ⟨refinedOutput.molecule, refinedOutput.restriction ∩
                  {state | (q1217ActualPrimitivePortCellSplitting F wfF
                    refinedOutput.molecule d epsilon).Part profile state}⟩ ∧
                output.restriction ⊆ cell index ∧
                (∀ X ∈ output.molecule, X.atoms.card ≤ 2 ∧
                  ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour) ∧
                (∀ X ∈ output.molecule, X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) ∧
                (output.restriction.Nonempty →
                  q1217SparseWitnessCount
                    ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) = k →
                  reward <
                    ((q1217ActualRefinementGoodPositions gain (ctx index) output).card : ℝ))) ∧
          (let full := (word.trace leaf.1).target_isFull input.full
           let readAll := q1217ActualOutputState N wf A true d ∘
             definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
           ∃ phase : CutStaged d (.leaf N wf),
             (CutStaged.normalize phase).subCases = program.subCases ∧
             (CutStaged.normalize phase).subCases ≤
               splitting.numCases * 8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
             SplitCertified (CutStaged.normalize phase) ∧
             ∀ branch : (CutStaged.normalize phase).Branch,
               branch.Legal (initialState (d := d) N) ∧
               ∃ native : program.Branch,
                 native.Legal initialFree ∧
                 OperationTree.P818.Branch.cells branch =
                   readAll ⁻¹' OperationTree.P818.Branch.cells native ∧
                 OperationTree.P818.Branch.cutList branch =
                   (@ite (List (ℕ × Finset (word.target leaf.1).incidence.Atom))
                     ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅)
                     (Classical.propDecidable
                       ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅))
                     [(0, A)] []) ++
                     (OperationTree.P818.Branch.cutList native).map
                       (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))))) := by
  intro N wf F wfF sourceD nativeD freeD originalBase R gain
  obtain ⟨full, regular, forest, constant, monotone⟩ :=
    actual_leaf_free_refinement_inputs_of_source_forests sourceForests input word leaf A
  have regularF := generalCutOutputData_isRegular N wf A regular true
  have noExceptional : ∀ sa ∈ T.steps,
      ¬ F.incidence.PieceIsThirtyThreeB sa.1 sa.2 ∧
        ¬ F.incidence.PieceIsFortyFour sa.1 sa.2 :=
    fun sa member => p1218_lower_finish_noExceptional (shapes sa member)
  have zeroCounters := tally_exceptionalCounts_eq_zero T noExceptional
  have initialSmall :=
    tally_small_inventory wfF.linePathWellFormed wfF.parentAcyclic regularF T noExceptional
  have epsilonRead : freeD.eps = epsilon := by
    change originalD.eps = epsilon
    exact originalEpsilon
  have nativeLinks : ∀ e f : N.incidence.Edge, nativeD.initialLink e f →
      ∃ first second : N.incidence.BottomEnd, first.val = e ∧ second.val = f ∧
        Sym2.mk first second ∈ N.links.linkPairFinset := by
    rintro e f ⟨first, second, firstAt, secondAt, linked⟩
    refine ⟨first, second, firstAt, secondAt, ?_⟩
    apply (q1218_actual_prefix_splittingData_originalLinks (word.trace leaf.1) sourceD
      (sourceData_link_iff source.molecule.data originalD) first second).mp
    exact ⟨first, second, rfl, rfl, linked⟩
  have nativeLayers : ∀ atom : N.incidence.Atom,
      nativeD.layer atom = (N.layers.atomLayer atom).val := by
    intro atom
    change (source.molecule.data.layers.atomLayer
      ((word.trace leaf.1).retainedAtomEmbedding atom)).val = (N.layers.atomLayer atom).val
    obtain ⟨bounds, read⟩ := (word.trace leaf.1).atomLayer_retainedAtomEmbedding
    simpa only [AtomLayer.val_cast] using (congrArg Subtype.val (read atom)).symm
  have freeLinks : ∀ p q : F.incidence.Port,
      freeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
        LinksEdges F.links (F.incidence.portEdge p) (F.incidence.portEdge q) := by
    intro p q linked
    exact q1217_actual_output_linksEdges N wf A true nativeD nativeLinks _ _ linked
  have freeLayers : ∀ atom : F.incidence.Atom,
      freeD.layer atom = (F.layers.atomLayer atom).val :=
    q1217_actual_output_layer_reader N wf A true nativeD nativeLayers
  refine ⟨epsilonRead, zeroCounters.1, zeroCounters.2, ?_⟩
  intro splitting cell ctx
  have cellsSubset (index : Fin splitting.numCases) : cell index ⊆ R := Set.inter_subset_left
  have refinersExist (index : Fin splitting.numCases) :=
    q1217_actual_free_finite_ov_certified_charge_refinement N wf regular full forest A
      freeD epsilon (cell index) gain
      (fun state belongs e f same => constant state (cellsSubset index belongs) e f same)
      (fun state belongs => monotone state (cellsSubset index belongs)) T whole
  choose refiner refinerBound refinerCertified refinerOutputs using refinersExist
  refine ⟨q1217_actual_sparse_witness_splitting_cost freeD T k, ?_,
    refiner, fun index => ⟨refinerBound index, refinerCertified index, refinerOutputs index⟩, ?_⟩
  · intro index unfilled state belongs
    exact q1217_actual_sparse_witness_unfilled_cell_coverage freeD T k index unfilled
      state belongs.2
  intro next program initialFree
  let profiles := fun index : Fin splitting.numCases => fun branch : (refiner index).Branch =>
    profileOperations F wfF (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule d epsilon
  have nextCertified (index : Fin splitting.numCases) : SplitCertified (next index) :=
    compose_certified (refiner index) (profiles index) (refinerCertified index)
      (fun branch => profileOperations_certified F wfF
        (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule d epsilon)
  have nextLegal (index : Fin splitting.numCases) (branch : (next index).Branch) :
      branch.Legal ⟨q1217TallyComponents T, cell index⟩ := by
    obtain ⟨before, after, _same, legal⟩ := q1217_refinement_tree_compose_decode
      (refiner index) (profiles index) branch ⟨q1217TallyComponents T, cell index⟩
    exact legal.mpr ⟨(refinerOutputs index before).1,
      profileOperations_legal F wfF (before.run ⟨q1217TallyComponents T, cell index⟩).molecule
        d epsilon (before.run ⟨q1217TallyComponents T, cell index⟩) after⟩
  have nextCost (index : Fin splitting.numCases) :
      (next index).subCases ≤ 8 ^ Fintype.card F.incidence.Atom := by
    have profileCost : ∀ branch : (refiner index).Branch,
        (profiles index branch).subCases ≤ 4 ^ Fintype.card F.incidence.Atom := by
      intro branch
      rw [profileOperations_cases]
      exact q1217_actual_primitive_port_cell_splitting_cost F wfF
        (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule
        (refinerOutputs index branch).2.1 d epsilon
    calc
      (next index).subCases ≤ (refiner index).subCases * 4 ^ Fintype.card F.incidence.Atom :=
        q1217_refinement_tree_compose_subCases (refiner index) (profiles index) _ profileCost
      _ ≤ 2 ^ Fintype.card F.incidence.Atom * 4 ^ Fintype.card F.incidence.Atom :=
        Nat.mul_le_mul_right _ (refinerBound index)
      _ = 8 ^ Fintype.card F.incidence.Atom := by
        rw [← mul_pow]
        norm_num
  let sparse : OperationTree F.incidence (Definition94Variables d F.incidence) :=
    .split splitting.numCases (fun index => {state | splitting.Part index state}) next
  have sparseCertified : SplitCertified sparse :=
    ⟨splitting.existsUnique_part,
      fun index => (measurableSet_singleton index).preimage
        (q1217_actual_sparse_witness_splitting_measurable freeD T k), nextCertified⟩
  have sparseLegal (branch : sparse.Branch) : branch.Legal ⟨q1217TallyComponents T, R⟩ := by
    dsimp only [sparse] at branch ⊢
    cases branch with
    | split index tail => exact ⟨splitting.existsUnique_part, nextLegal index tail⟩
  have sparseCost : sparse.subCases ≤ splitting.numCases * 8 ^ Fintype.card F.incidence.Atom := by
    change (∑ index : Fin splitting.numCases, (next index).subCases) ≤ _
    calc
      (∑ index : Fin splitting.numCases, (next index).subCases) ≤
          ∑ _index : Fin splitting.numCases, 8 ^ Fintype.card F.incidence.Atom :=
        Finset.sum_le_sum (fun index _ => nextCost index)
      _ = splitting.numCases * 8 ^ Fintype.card F.incidence.Atom := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let tally := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
    (T.steps.map Prod.snd) 0
  obtain ⟨cutting, tallyCases, tallyLegal, tallyRun⟩ :=
    q1217_actual_tally_operation (Definition94Variables d F.incidence) T R
  rw [whole] at tallyLegal tallyRun
  have designated (branch : tally.Branch) :
      branch = OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
        (T.steps.map Prod.snd) 0 :=
    (eq_cuttingBranch tally cutting branch).trans
      (eq_cuttingBranch tally cutting
        (OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
          (T.steps.map Prod.snd) 0)).symm
  have programLegal (branch : program.Branch) : branch.Legal initialFree := by
    obtain ⟨before, after, _same, legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => sparse) branch initialFree
    rw [designated before] at legal
    exact legal.mpr ⟨tallyLegal, by rw [tallyRun]; exact sparseLegal after⟩
  have tallyCertified : SplitCertified tally := splitCertified_of_isCuttingSequence tally cutting
  have programCertified : SplitCertified program :=
    compose_certified tally (fun _ => sparse) tallyCertified (fun _ => sparseCertified)
  have programCost : program.subCases ≤ splitting.numCases * 8 ^ Fintype.card F.incidence.Atom := by
    have bound := q1217_refinement_tree_compose_subCases tally (fun _ => sparse)
      (splitting.numCases * 8 ^ Fintype.card F.incidence.Atom) (fun _ => sparseCost)
    change program.subCases ≤ tally.subCases *
      (splitting.numCases * 8 ^ Fintype.card F.incidence.Atom) at bound
    change tally.subCases = 1 at tallyCases
    simpa only [tallyCases, one_mul] using bound
  constructor
  · intro native
    obtain ⟨before, after, same, _legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => sparse) native initialFree
    rw [designated before, tallyRun] at same
    dsimp only [sparse] at after same
    cases after with
    | split index tail =>
        obtain ⟨refined, profiled, refinedSame, _refinedLegal⟩ :=
          q1217_refinement_tree_compose_decode (refiner index) (profiles index) tail
            ⟨q1217TallyComponents T, cell index⟩
        dsimp only [profiles, profileOperations] at profiled refinedSame
        cases profiled with
        | split profile last =>
            cases last
            let refinedOutput := refined.run ⟨q1217TallyComponents T, cell index⟩
            let profileCell := {state | (q1217ActualPrimitivePortCellSplitting F wfF
              refinedOutput.molecule d epsilon).Part profile state}
            have outputSame : native.run initialFree =
                ⟨refinedOutput.molecule, refinedOutput.restriction ∩ profileCell⟩ :=
              same.trans refinedSame
            obtain ⟨legal, _sound, restricted, elementary, _four, _charged, _finished,
              position, increasing, kept⟩ := refinerOutputs index refined
            have initialToRefined := initial_old_good_le_final_corrected gain (ctx index) T
              refinedOutput position increasing kept
            have profileMonotone := Finset.card_le_card
              (good_positions_profile_mono gain (ctx index) refinedOutput profileCell)
            have inventory := q1217_actual_legal_small_piece_preservation refined
              ⟨q1217TallyComponents T, cell index⟩ legal initialSmall
            have allowed := q1217_actual_legal_small_piece_allowed_shapes refined
              ⟨q1217TallyComponents T, cell index⟩ legal initialSmall elementary
            refine ⟨index, refined, profile, outputSame, ?_, ?_, ?_, ?_⟩
            · rw [outputSame]
              exact Set.inter_subset_left.trans restricted
            · rw [outputSame]
              exact inventory
            · rw [outputSame]
              exact allowed
            · intro present filled
              obtain ⟨point, belongs⟩ := present
              have pointCell : point ∈ cell index := by
                rw [outputSame] at belongs
                exact restricted belongs.1
              have uniform : ∀ state ∈ cell index,
                  q1217SparseWitnessAdmissible freeD T
                    ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) state :=
                fun state member => q1217_actual_sparse_witness_part_admissible
                  freeD T k index state member.2
              have initialCount := q1217_actual_sparse_count_le_context_good wfF.linePathWellFormed
                wfF.parentAcyclic regularF freeD T (ctx index) epsilonRead.symm freeLinks
                freeLayers shapes
                ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index)
                ⟨point, pointCell⟩ uniform
              rw [filled] at initialCount
              have finalCount : k ≤
                  (q1217ActualRefinementGoodPositions gain (ctx index) (native.run initialFree)).card := by
                rw [outputSame]
                exact initialCount.trans (initialToRefined.trans profileMonotone)
              exact reward_lt_k.trans_le
                (by exact_mod_cast finalCount)
  · intro originalFull readAll
    obtain ⟨phase, exactCases, certified, branches⟩ :=
      actual_free_program_staged_transport N wf originalFull A d R program programCertified programLegal
    let embed := (outputAtomEmbedding N wf A true).trans (word.trace leaf.1).retainedAtomEmbedding
    have atomBound : Fintype.card F.incidence.Atom ≤
        Fintype.card source.molecule.data.incidence.Atom :=
      Fintype.card_le_of_injective embed embed.injective
    refine ⟨phase, exactCases, ?_, certified, ?_⟩
    · rw [exactCases]
      exact programCost.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) atomBound))
    · intro branch
      obtain ⟨legal, native, nativeLegal, cells, cuts⟩ := branches branch
      refine ⟨legal, native, nativeLegal, cells, ?_⟩
      by_cases nonempty : (Finset.univ : Finset N.incidence.Atom) ≠ ∅
      · simpa only [N, ite_eq_left nonempty] using cuts
      · simpa only [N, ite_eq_right nonempty] using cuts



end
end Boltzmann.HardSphere.Proposition97Qualified
