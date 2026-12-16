module

public import Boltzmann.Estimates.Prop97ActualFixedTallySparseStopping
public import Boltzmann.Estimates.Prop97ActualHalfFixedContinuation
public import Boltzmann.Estimates.Prop97ActualFreeRefinementHistory
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssembly
public import Boltzmann.Molecule.Cutting.Prop122FourTree
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualFixedTallySparseStoppingSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses

/-!
# Complete the same actual half-band free phase

The supplied free tally is the one selected on the actual half band.
Run its sparse/refinement/profile backend once and append one original
UP continuation on the same band's fixed complement. Every continuation
starts after the final refined free prefix. The original support cells,
free cut history and case count are unchanged, including empty carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818 ActualTerminalCoordinateChart
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular ActualGeneralFreeFullness
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem recorded_cuts (M : RawIncidence)
    (steps : List (UpState M × Finset M.Atom)) :
    (M.proposition1218UpCutSteps steps).map Prod.snd = M.upRunCuts steps := by
  induction steps with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨st, A⟩
      by_cases empty : A = ∅
      · subst A
        rw [p1218_upCutSteps_cons_empty, upRunCuts_cons_of_empty]
        exact ih
      · rw [p1218_upCutSteps_cons_nonempty st empty, List.map_cons,
          upRunCuts_cons_of_ne M st empty]
        exact congrArg (List.cons A) ih

private theorem recorded_pieces (M : RawIncidence)
    (steps : List (UpState M × Finset M.Atom)) :
    (M.proposition1218UpCutSteps steps).map
      (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2) = M.upRunPieces steps := by
  induction steps with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨st, A⟩
      by_cases empty : A = ∅
      · subst A
        rw [p1218_upCutSteps_cons_empty, upRunPieces, ite_eq_left rfl]
        exact ih
      · rw [p1218_upCutSteps_cons_nonempty st empty, List.map_cons,
          upRunPieces, ite_eq_right empty]
        exact congrArg (List.cons ((CutComponent.remainderOf M st.remaining).piece A)) ih

private theorem fixed_prefix_readback {M : RawIncidence} (V : Type) [MeasurableSpace V]
    {A : Finset M.Atom} {steps : List (UpState M × Finset M.Atom)} {fin : UpState M}
    (trace : M.ToyUpRun (⟨A, ∅, ∅⟩ : UpState M) steps fin)
    (terminal : fin.remaining = ∅) (T : M.proposition1217Tally)
    (recorded : T.steps = M.proposition1218UpCutSteps steps)
    (prefix_ : M.CutMolecule) (restriction : Set V) :
    let tree := OperationTree.ofCuts M V (T.steps.map Prod.snd) prefix_.length
    let state : OperationTree.State M V :=
      ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M A), restriction⟩
    tree.subCases = 1 ∧ SplitCertified tree ∧
      ∀ branch : tree.Branch,
        Branch.cells branch = Set.univ ∧ branch.Legal state ∧
          branch.run state = ⟨prefix_ ++ q1217TallyComponents T, restriction⟩ := by
  intro tree state
  have invariant : M.UpInvariant (⟨A, ∅, ∅⟩ : UpState M) :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun atom equal => False.elim ((Finset.singleton_ne_empty atom) equal.symm)⟩
  have cuts : T.steps.map Prod.snd = M.upRunCuts steps := by
    rw [recorded, recorded_cuts]
  have pieces : q1217TallyComponents T = M.upRunPieces steps := by
    unfold q1217TallyComponents
    rw [recorded, recorded_pieces]
  have cutting := OperationTree.ofCuts_isCuttingSequence M V (T.steps.map Prod.snd) prefix_.length
  refine ⟨OperationTree.subCases_eq_one_of_isCuttingSequence tree cutting,
    splitCertified_of_isCuttingSequence tree cutting, ?_⟩
  intro branch
  let canonical := OperationTree.branchOfCuts M V (T.steps.map Prod.snd) prefix_.length
  have same : branch = canonical :=
    (eq_cuttingBranch tree cutting branch).trans
      (eq_cuttingBranch tree cutting canonical).symm
  rw [same]
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_cuttingBranch tree cutting canonical]
    exact cells_cuttingBranch tree cutting
  · change canonical.Legal state
    dsimp only [canonical, state]
    rw [cuts]
    exact trace.legal_ofCuts M V invariant prefix_ restriction
  · change canonical.run state = _
    dsimp only [canonical, state]
    rw [cuts, pieces]
    have run := trace.run_ofCuts M V invariant prefix_ restriction
    have lastEmpty : CutMolecule.optional (CutComponent.remainderOf M fin.remaining) = [] := by
      rw [terminal]
      exact CutMolecule.optional_of_eq _ rfl
    simpa only [lastEmpty, List.append_nil] using run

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

private theorem compose_decode {M : RawIncidence} {V : Type} :
    ∀ (tree : OperationTree M V)
      (next : tree.Branch → OperationTree M V)
      (branch : (q1217RefinementTreeCompose tree next).Branch),
      ∃ earlier : tree.Branch, ∃ tail : (next earlier).Branch,
        branch = q1217RefinementBranchCompose next earlier tail
  | .leaf, _, branch => ⟨.leaf, branch, rfl⟩
  | .cut _ _ tree, next, .cut branch => by
      obtain ⟨earlier, tail, same⟩ := compose_decode tree (fun b => next (.cut b)) branch
      refine ⟨.cut earlier, tail, ?_⟩
      cases same
      rfl
  | .split _ _ trees, next, .split j branch => by
      obtain ⟨earlier, tail, same⟩ := compose_decode (trees j) (fun b => next (.split j b)) branch
      refine ⟨.split j earlier, tail, ?_⟩
      cases same
      rfl

private theorem compose_cells {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (next : tree.Branch → OperationTree M V)
      (earlier : tree.Branch) (tail : (next earlier).Branch),
      Branch.cells (q1217RefinementBranchCompose next earlier tail) =
        Branch.cells earlier ∩ Branch.cells tail
  | .leaf, _, .leaf, _ => (Set.univ_inter _).symm
  | .cut _ _ _, next, .cut earlier, tail =>
      compose_cells (fun b => next (.cut b)) earlier tail
  | .split _ cells _, next, .split j earlier, tail => by
      change cells j ∩ Branch.cells (q1217RefinementBranchCompose
        (fun b => next (.split j b)) earlier tail) =
          (cells j ∩ Branch.cells earlier) ∩ Branch.cells tail
      rw [compose_cells, Set.inter_assoc]

private theorem compose_cuts {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (next : tree.Branch → OperationTree M V)
      (earlier : tree.Branch) (tail : (next earlier).Branch),
      Branch.cutList (q1217RefinementBranchCompose next earlier tail) =
        Branch.cutList earlier ++ Branch.cutList tail
  | .leaf, _, .leaf, _ => rfl
  | .cut k A _, next, .cut earlier, tail => by
      change (k, A) :: Branch.cutList (q1217RefinementBranchCompose
        (fun b => next (.cut b)) earlier tail) =
          ((k, A) :: Branch.cutList earlier) ++ Branch.cutList tail
      rw [compose_cuts]
      rfl
  | .split _ _ _, next, .split j earlier, tail =>
      compose_cuts (fun b => next (.split j b)) earlier tail

private theorem compose_cases_one {M : RawIncidence} {V : Type} :
    ∀ (tree : OperationTree M V) (next : tree.Branch → OperationTree M V),
      (∀ branch, (next branch).subCases = 1) →
      (q1217RefinementTreeCompose tree next).subCases = tree.subCases
  | .leaf, _, one => one .leaf
  | .cut _ _ tree, next, one =>
      compose_cases_one tree (fun b => next (.cut b)) (fun b => one (.cut b))
  | .split n _ trees, next, one => by
      change (∑ j : Fin n, (q1217RefinementTreeCompose (trees j)
        (fun b => next (.split j b))).subCases) = ∑ j : Fin n, (trees j).subCases
      exact Finset.sum_congr rfl (fun j _ => compose_cases_one (trees j)
        (fun b => next (.split j b)) (fun b => one (.split j b)))

private theorem legalCut_at_block {N : MoleculeData} {wf : N.WellFormed}
    {tree : CutTree N wf} {mol : N.incidence.CutMolecule} {k : ℕ}
    {B : Finset N.incidence.Atom} (corresponds : Corresponds tree mol)
    (legal : mol.LegalCut k B) :
    ∃ bound : k < (blocks tree).length, B ⊆ List.get (blocks tree) ⟨k, bound⟩ := by
  obtain ⟨component, atComponent, subset⟩ := legal
  have position : k < mol.length := (List.getElem?_eq_some_iff.mp atComponent).1
  have atomsCorrespond : mol.map CutComponent.atoms = blocks tree := corresponds
  have bound : k < (blocks tree).length := by
    rw [← atomsCorrespond, List.length_map]
    exact position
  have block : (mol.map CutComponent.atoms)[k]'(by simpa using position) =
      (blocks tree)[k]'bound := List.getElem_of_eq atomsCorrespond _
  have value : mol[k]'position = component := (List.getElem?_eq_some_iff.mp atComponent).2
  rw [List.getElem_map, value] at block
  refine ⟨bound, ?_⟩
  change B ⊆ (blocks tree)[k]'bound
  rw [← block]
  exact subset

private theorem restage {N : MoleculeData} {wf : N.WellFormed} {d : ℕ} :
    ∀ (operations : OperationTree N.incidence (Definition73RealAssociatedVariables d N.incidence))
      (tree : CutTree N wf) (mol : N.incidence.CutMolecule)
      (restriction : Set (Definition73RealAssociatedVariables d N.incidence)),
      Corresponds tree mol → SplitCertified operations →
      (∀ branch : operations.Branch, branch.Legal ⟨mol, restriction⟩) →
      ∃ phase : CutStaged d tree, CutStaged.normalize phase = operations
  | .leaf, _, _, _, _, _, _ => ⟨.leaf, rfl⟩
  | .cut k B next, tree, mol, restriction, corresponds, certified, legal => by
      obtain ⟨branch, _, _⟩ := cells_existsUnique next certified
        (0 : Definition73RealAssociatedVariables d N.incidence)
      have firstCut : mol.LegalCut k B := (legal (.cut branch)).1
      obtain ⟨bound, legalSubset⟩ := legalCut_at_block corresponds firstCut
      have nextCorrespond : Corresponds (graftLeaf tree (blockLeaf tree k bound) B)
          (mol.cutAt k B) := by
        rw [← graftAt_eq_graftLeaf tree k bound B]
        exact corresponds_graftAt corresponds firstCut
      obtain ⟨phase, same⟩ := restage next (graftLeaf tree (blockLeaf tree k bound) B)
        (mol.cutAt k B) restriction nextCorrespond certified (fun branch => (legal (.cut branch)).2)
      refine ⟨.cut k bound B legalSubset phase, ?_⟩
      exact congrArg (OperationTree.cut k B) same
  | .split n cells next, tree, mol, restriction, corresponds, certified, legal => by
      let moved := fun j => (terminalMeasurableEquiv tree d).symm ⁻¹' cells j
      have movedPartition : OperationTree.SplitWellFormed moved :=
        fun state => certified.1 ((terminalMeasurableEquiv tree d).symm state)
      have movedMeasurable : ∀ j, MeasurableSet (moved j) := fun j =>
        (certified.2.1 j).preimage (terminalMeasurableEquiv tree d).symm.measurable
      have continuations : ∀ j : Fin n, ∃ phase : CutStaged d tree,
          CutStaged.normalize phase = next j := fun j =>
        restage (next j) tree mol (restriction ∩ cells j) corresponds
          (certified.2.2 j) (fun branch => (legal (.split j branch)).2)
      choose phases same using continuations
      refine ⟨.split n moved movedPartition movedMeasurable phases, ?_⟩
      have exactCells : (fun j => terminalCell d tree (moved j)) = cells := by
        funext j
        ext state
        change ((terminalMeasurableEquiv tree d).symm
          ((terminalMeasurableEquiv tree d) state) ∈ cells j) ↔ state ∈ cells j
        rw [MeasurableEquiv.symm_apply_apply]
      exact congrArg₂ (OperationTree.split n) exactCells (funext same)

private theorem state_eq_of_molecule {M : RawIncidence} {V : Type}
    (state : OperationTree.State M V) (mol : M.CutMolecule)
    (same : state.molecule = mol) : state = ⟨mol, state.restriction⟩ := by
  cases state
  cases same
  rfl

private def castBranch {M : RawIncidence} {V : Type} {first second : OperationTree M V}
    (same : first = second) (branch : first.Branch) : second.Branch := same ▸ branch

private theorem castBranch_run {M : RawIncidence} {V : Type} {first second : OperationTree M V}
    (same : first = second) (branch : first.Branch) (state : OperationTree.State M V) :
    (castBranch same branch).run state = branch.run state := by
  cases same
  rfl

private theorem castBranch_legal {M : RawIncidence} {V : Type} {first second : OperationTree M V}
    (same : first = second) (branch : first.Branch) (state : OperationTree.State M V) :
    (castBranch same branch).Legal state ↔ branch.Legal state := by
  cases same
  rfl

private theorem castBranch_cells {M : RawIncidence} {V : Type} {first second : OperationTree M V}
    (same : first = second) (branch : first.Branch) :
    Branch.cells (castBranch same branch) = Branch.cells branch := by
  cases same
  rfl

private theorem castBranch_cuts {M : RawIncidence} {V : Type} {first second : OperationTree M V}
    (same : first = second) (branch : first.Branch) :
    Branch.cutList (castBranch same branch) = Branch.cutList branch := by
  cases same
  rfl

private theorem staged_finalTree {N : MoleculeData} {wf : N.WellFormed} {d : ℕ}
    {tree : CutTree N wf} (phase : CutStaged d tree) (branch : (CutStaged.normalize phase).Branch) :
    CutStaged.finalTree (CutStaged.ofBranch phase branch) = graftFold tree (Branch.cutList branch) := by
  rw [← CutStaged.graftFold_cutList, ← CutStaged.cutList_toBranch, CutStaged.toBranch_ofBranch]

/-- Complete the supplied actual half-band tally on the same original
leaf. Its free backend and original fixed UP continuation are each chosen
once; the sparse witnesses, refiner/profile data, original cells and free
prefix are retained for the final same-word consumer. -/
theorem actual_half_completed_phase_of_source_clauses
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (sourceForests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (thinR : (word.target leaf.1).layers.Refinement)
    (empty : thinR.deleted = ∅)
    (ordered : ∀ a b, (word.target leaf.1).incidence.Parent a b →
      (thinR.thinLayer b).Le (thinR.thinLayer a))
    (upper : ThinLayer (word.target leaf.1).layers.bounds)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (sameBand : A = thinR.atomsThinIcc
      (layerSelectionLowestThin (word.target leaf.1).layers.bounds) upper)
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
           ∃ freePhase : CutStaged d (.leaf N wf),
             (CutStaged.normalize freePhase).subCases = program.subCases ∧
             (CutStaged.normalize freePhase).subCases ≤
               splitting.numCases * 8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
             SplitCertified (CutStaged.normalize freePhase) ∧
             (∀ branch : (CutStaged.normalize freePhase).Branch,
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
                       (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) ∧
             ∃ (fixedSteps : List (UpState N.incidence × Finset N.incidence.Atom))
                 (fixedFin : UpState N.incidence) (fixedT : N.incidence.proposition1217Tally),
               N.incidence.ToyUpRun (⟨Aᶜ, ∅, ∅⟩ : UpState N.incidence) fixedSteps fixedFin ∧
               fixedFin.remaining = ∅ ∧ fixedT.start = Aᶜ ∧
               fixedT.steps = N.incidence.proposition1218UpCutSteps fixedSteps ∧
               fixedT.thirtyThreeBCount = 0 ∧ fixedT.fortyFourCount = 0 ∧
               fixedT.fourCount ≤ (Finset.univ.filter
                 (fun c : N.incidence.BondComponent Finset.univ =>
                   (∀ a ∈ N.incidence.toyBondComponentAtoms Finset.univ c,
                     N.incidence.degreeIn Finset.univ a = 4) ∧
                   N.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card ∧
               (∀ sa ∈ fixedT.steps, N.incidence.PieceIsTwo sa.1 sa.2 ∨
                 N.incidence.PieceIsThree sa.1 sa.2 ∨ N.incidence.PieceIsFour sa.1 sa.2 ∨
                 N.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
               ∃ phase : CutStaged d (.leaf N wf),
                 (CutStaged.normalize phase).subCases = (CutStaged.normalize freePhase).subCases ∧
                 SplitCertified (CutStaged.normalize phase) ∧
                 ∀ branch : (CutStaged.normalize phase).Branch,
                   branch.Legal (initialState (d := d) N) ∧
                   ∃ earlier : (CutStaged.normalize freePhase).Branch,
                     Branch.cells branch = Branch.cells earlier ∧
                     (branch.run (initialState (d := d) N)).restriction =
                       (earlier.run (initialState (d := d) N)).restriction ∧
                     originalCell input word leaf ∩
                         stageMap (word.trace leaf.1) input.full ⁻¹' Branch.cells branch =
                       originalCell input word leaf ∩
                         stageMap (word.trace leaf.1) input.full ⁻¹' Branch.cells earlier ∧
                     ∃ native : program.Branch,
                       native.Legal initialFree ∧
                       Branch.cells earlier = readAll ⁻¹' Branch.cells native ∧
                       Branch.cutList earlier =
                         (@ite (List (ℕ × Finset (word.target leaf.1).incidence.Atom))
                           ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅)
                           (Classical.propDecidable
                             ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅))
                           [(0, A)] []) ++
                           (@Branch.cutList F.incidence
                             (Definition94Variables d F.incidence) program native).map
                             (fun cut : ℕ × Finset F.incidence.Atom =>
                               (cut.1, cut.2.map (outputAtomEmbedding N wf A true))) ∧
                       ∃ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
                         (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
                         let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                           (CutComponent.remainderOf F.incidence sa.1).piece sa.2
                         let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                           (CutComponent.remainderOf N.incidence
                             (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
                               (sa.2.map (outputAtomEmbedding N wf A true))
                         let prefix_ := history.map parentPiece
                         let suffix := OperationTree.branchOfCuts N.incidence
                           (Definition73RealAssociatedVariables d N.incidence)
                           (fixedT.steps.map Prod.snd) prefix_.length
                         let freeOutput := earlier.run (initialState (d := d) N)
                         let output := branch.run (initialState (d := d) N)
                         (native.run initialFree).molecule = history.map nativePiece ∧
                         freeOutput.molecule = prefix_ ++
                           CutMolecule.optional (CutComponent.remainderOf N.incidence Aᶜ) ∧
                         output.molecule = prefix_ ++ q1217TallyComponents fixedT ∧
                         Branch.cutList branch = Branch.cutList earlier ++ Branch.cutList suffix ∧
                         CutStaged.finalTree (CutStaged.ofBranch phase branch) =
                           graftFold (CutStaged.finalTree (CutStaged.ofBranch freePhase earlier))
                             (Branch.cutList suffix) ∧
                         (∀ i : ℕ, i ≤ history.length →
                           output.molecule.take i = (history.take i).map parentPiece ∧
                           output.molecule.take i = freeOutput.molecule.take i) ∧
                         (∀ (i : ℕ) (X : N.incidence.CutComponent),
                           i < history.length → freeOutput.molecule[i]? = some X →
                           output.molecule[i]? = some X ∧
                           let ctx : GoodnessContext d N.incidence :=
                             { (goodnessContext input word leaf) with restriction :=
                               ((goodnessContext input word leaf).restriction ∩
                                 (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm ⁻¹'
                                   (Branch.cells earlier)) }
                           InitialGainGoodness.Component.IsGood (inheritedGain word leaf) ctx
                               (freeOutput.molecule.take i) X →
                             InitialGainGoodness.Component.IsGood (inheritedGain word leaf) ctx
                               (output.molecule.take i) X))))
 := by
  intro N wf F wfF sourceD nativeD freeD originalBase R gain
  have backend := actual_leaf_fixed_tally_sparse_stopping_of_source_forests sourceForests input word leaf
    originalD originalEpsilon A k reward reward_lt_k T whole shapes
  obtain ⟨epsilonRead, freeNoB, freeNo44, sparse⟩ := backend
  refine ⟨epsilonRead, freeNoB, freeNo44, ?_⟩
  intro splitting cell ctx
  obtain ⟨sparseBound, underfilled, refiner, refinerRead, packet⟩ := sparse
  refine ⟨sparseBound, underfilled, refiner, refinerRead, ?_⟩
  intro next program initialFree
  obtain ⟨nativeRead, phasePacket⟩ := packet
  refine ⟨nativeRead, ?_⟩
  intro full readAll
  obtain ⟨freePhase, freeCases, freeBound, freeCertified, freeRead⟩ := phasePacket
  refine ⟨freePhase, freeCases, freeBound, freeCertified, freeRead, ?_⟩
  have half := actual_half_fixed_continuation N wf full
    (q1218_actual_prefix_noTwo (word.trace leaf.1) sourceNoTwo)
    thinR empty ordered upper
  dsimp only at half
  rw [← sameBand] at half
  obtain ⟨fixedSteps, fixedFin, fixedT, fixedTrace, fixedTerminal, fixedStart, fixedRecorded,
    fixedNoB, fixedNo44, fixedFour, fixedShapes, _fixedRead⟩ := half
  refine ⟨fixedSteps, fixedFin, fixedT, fixedTrace, fixedTerminal, fixedStart, fixedRecorded,
    fixedNoB, fixedNo44, fixedFour, fixedShapes, ?_⟩
  let initial := initialState (d := d) N
  let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf F.incidence sa.1).piece sa.2
  let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
    (CutComponent.remainderOf N.incidence
      (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
        (sa.2.map (outputAtomEmbedding N wf A true))
  let fixedRemainder := CutMolecule.optional (CutComponent.remainderOf N.incidence Aᶜ)
  have histories : ∀ earlier : (CutStaged.normalize freePhase).Branch,
      ∃ native : program.Branch,
        native.Legal initialFree ∧
        Branch.cells earlier = readAll ⁻¹' Branch.cells native ∧
        Branch.cutList earlier =
          (@ite (List (ℕ × Finset N.incidence.Atom))
            ((Finset.univ : Finset N.incidence.Atom) ≠ ∅)
            (Classical.propDecidable ((Finset.univ : Finset N.incidence.Atom) ≠ ∅))
            [(0, A)] []) ++
            (Branch.cutList native).map
              (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true))) ∧
        ∃ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
          (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
          (native.run initialFree).molecule = history.map nativePiece ∧
          (earlier.run initial).molecule = history.map parentPiece ++ fixedRemainder := by
    intro earlier
    obtain ⟨_legal, native, nativeLegal, cells, cuts⟩ := freeRead earlier
    obtain ⟨history, valid, nativeSame, originalSame, _prefixes, _positions⟩ :=
      actual_free_refinement_history N wf A native R nativeLegal
    refine ⟨native, nativeLegal, cells, cuts, history, valid, nativeSame, ?_⟩
    rw [Branch.run_molecule, cuts]
    by_cases nonempty : (Finset.univ : Finset N.incidence.Atom) ≠ ∅
    · simpa only [initial, initialState, Proposition97Blueprint.initialState, parentPiece,
        fixedRemainder, Finset.compl_eq_univ_sdiff,
        ite_eq_left nonempty] using originalSame
    · simpa only [initial, initialState, Proposition97Blueprint.initialState, parentPiece,
        fixedRemainder, Finset.compl_eq_univ_sdiff,
        ite_eq_right nonempty] using originalSame
  let offset := fun earlier : (CutStaged.normalize freePhase).Branch =>
    (earlier.run initial).molecule.length - fixedRemainder.length
  let tails := fun earlier : (CutStaged.normalize freePhase).Branch =>
    OperationTree.ofCuts N.incidence (Definition73RealAssociatedVariables d N.incidence)
      (fixedT.steps.map Prod.snd) (offset earlier)
  have tailsOne : ∀ earlier, (tails earlier).subCases = 1 := fun earlier =>
    OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence _ _ _ (offset earlier))
  have tailsCertified : ∀ earlier, SplitCertified (tails earlier) := fun earlier =>
    splitCertified_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence _ _ _ (offset earlier))
  have tailsLegal : ∀ earlier, ∀ tail : (tails earlier).Branch, tail.Legal (earlier.run initial) := by
    intro earlier tail
    obtain ⟨native, _nativeLegal, _cells, _cuts, history, _valid, _nativeSame, originalSame⟩ := histories earlier
    let prefix_ := history.map parentPiece
    have atPrefix : offset earlier = prefix_.length := by
      dsimp only [offset]
      rw [originalSame, List.length_append, Nat.add_sub_cancel]
    have sameTree : tails earlier = OperationTree.ofCuts N.incidence
        (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd) prefix_.length :=
      congrArg (OperationTree.ofCuts N.incidence
        (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd)) atPrefix
    have currentSame : earlier.run initial =
        ⟨prefix_ ++ fixedRemainder, (earlier.run initial).restriction⟩ :=
      state_eq_of_molecule _ _ originalSame
    have read := fixed_prefix_readback
      (Definition73RealAssociatedVariables d N.incidence) fixedTrace fixedTerminal fixedT
      fixedRecorded prefix_ (earlier.run initial).restriction
    have legal := (read.2.2 (castBranch sameTree tail)).2.1
    rw [← currentSame] at legal
    exact (castBranch_legal sameTree tail (earlier.run initial)).mp legal
  let joined := q1217RefinementTreeCompose (CutStaged.normalize freePhase) tails
  have joinedCertified : SplitCertified joined :=
    compose_certified _ tails freeCertified tailsCertified
  have joinedLegal : ∀ branch : joined.Branch, branch.Legal initial := by
    intro branch
    obtain ⟨earlier, tail, same⟩ := compose_decode _ tails branch
    rw [same, q1217_refinement_branch_compose_legal]
    exact ⟨(freeRead earlier).1, tailsLegal earlier tail⟩
  have initialCorrespond : Corresponds (.leaf N wf) initial.molecule :=
    map_atoms_optional (CutComponent.remainderOf N.incidence Finset.univ)
  obtain ⟨phase, normalizes⟩ := restage joined (.leaf N wf) initial.molecule initial.restriction
    initialCorrespond joinedCertified joinedLegal
  refine ⟨phase, ?_, CutStaged.splitCertified_normalize phase, ?_⟩
  · rw [normalizes]
    exact compose_cases_one _ tails tailsOne
  · intro branch
    let decoded := castBranch normalizes branch
    have decodedLegal := joinedLegal decoded
    refine ⟨(castBranch_legal normalizes branch initial).mp decodedLegal, ?_⟩
    obtain ⟨earlier, tail, same⟩ := compose_decode _ tails decoded
    dsimp only [decoded] at same
    obtain ⟨native, nativeLegal, freeCells, freeCuts, history, valid, nativeSame, originalSame⟩ :=
      histories earlier
    let prefix_ := history.map parentPiece
    let suffix := OperationTree.branchOfCuts N.incidence
      (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd) prefix_.length
    have atPrefix : offset earlier = prefix_.length := by
      dsimp only [offset]
      rw [originalSame, List.length_append, Nat.add_sub_cancel]
    have sameTree : tails earlier = OperationTree.ofCuts N.incidence
        (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd) prefix_.length :=
      congrArg (OperationTree.ofCuts N.incidence
        (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd)) atPrefix
    let moved := castBranch sameTree tail
    have cutting := OperationTree.ofCuts_isCuttingSequence N.incidence
      (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd) prefix_.length
    have forced : moved = suffix :=
      (eq_cuttingBranch _ cutting moved).trans (eq_cuttingBranch _ cutting suffix).symm
    have read := fixed_prefix_readback
      (Definition73RealAssociatedVariables d N.incidence) fixedTrace fixedTerminal fixedT
      fixedRecorded prefix_ (earlier.run initial).restriction
    have tailCells : Branch.cells tail = Set.univ :=
      (castBranch_cells sameTree tail).symm.trans (read.2.2 moved).1
    have tailCuts : Branch.cutList tail = Branch.cutList suffix :=
      (castBranch_cuts sameTree tail).symm.trans (congrArg Branch.cutList forced)
    have cellsSame : Branch.cells branch = Branch.cells earlier := by
      rw [← castBranch_cells normalizes branch, same, compose_cells, tailCells, Set.inter_univ]
    have cutsSame : Branch.cutList branch = Branch.cutList earlier ++ Branch.cutList suffix := by
      rw [← castBranch_cuts normalizes branch, same, compose_cuts, tailCuts]
    have currentSame : earlier.run initial =
        ⟨prefix_ ++ fixedRemainder, (earlier.run initial).restriction⟩ :=
      state_eq_of_molecule _ _ originalSame
    have tailRun := (read.2.2 moved).2.2
    rw [← currentSame] at tailRun
    have outputSame : branch.run initial =
        ⟨prefix_ ++ q1217TallyComponents fixedT, (earlier.run initial).restriction⟩ := by
      rw [← castBranch_run normalizes branch initial, same,
        q1217_refinement_branch_compose_run, ← castBranch_run sameTree tail (earlier.run initial)]
      exact tailRun
    have outputMol : (branch.run initial).molecule = prefix_ ++ q1217TallyComponents fixedT :=
      congrArg OperationTree.State.molecule outputSame
    have outputTake : ∀ i : ℕ, i ≤ history.length →
        (branch.run initial).molecule.take i = (history.take i).map parentPiece := by
      intro i bound
      rw [outputMol, List.take_append_of_le_length (by
        simpa only [prefix_, List.length_map] using bound)]
      exact List.map_take.symm
    have sameTake : ∀ i : ℕ, i ≤ history.length →
        (branch.run initial).molecule.take i = (earlier.run initial).molecule.take i := by
      intro i bound
      rw [outputMol, originalSame, List.take_append_of_le_length (by
        simpa only [prefix_, List.length_map] using bound),
        List.take_append_of_le_length (by simpa only [List.length_map] using bound)]
    have restrictionSame : (branch.run initial).restriction = (earlier.run initial).restriction := by
      simpa only using congrArg OperationTree.State.restriction outputSame
    refine ⟨earlier, cellsSame, restrictionSame, ?_, ?_⟩
    · rw [cellsSame]
    · refine ⟨native, nativeLegal, freeCells, freeCuts, history, valid, ?_⟩
      dsimp only
      refine ⟨nativeSame, originalSame, outputMol, cutsSame, ?_,
        (fun i bound => ⟨outputTake i bound, sameTake i bound⟩), ?_⟩
      · rw [staged_finalTree phase branch, staged_finalTree freePhase earlier, cutsSame]
        exact List.foldl_append
      · intro i X bound atX
        have position : i < prefix_.length := by
          simpa only [prefix_, List.length_map] using bound
        have inPrefix : prefix_[i]? = some X := by
          rw [originalSame, List.getElem?_append_left position] at atX
          exact atX
        refine ⟨?_, ?_⟩
        · rw [outputMol, List.getElem?_append_left position]
          exact inPrefix
        · intro good
          rw [sameTake i bound.le]
          exact good


/-- The original qualified entry projects its actual source facts and
calls the SAME natural construction once. Its original typed head is retained. -/
theorem actual_half_completed_phase
    {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters .regular source)
    (input : QualifiedSourceInput source .regular d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (thinR : (word.target leaf.1).layers.Refinement)
    (empty : thinR.deleted = ∅)
    (ordered : ∀ a b, (word.target leaf.1).incidence.Parent a b →
      (thinR.thinLayer b).Le (thinR.thinLayer a))
    (upper : ThinLayer (word.target leaf.1).layers.bounds)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (sameBand : A = thinR.atomsThinIcc
      (layerSelectionLowestThin (word.target leaf.1).layers.bounds) upper)
    (constants : CombinationConstants)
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
    let k := q97PrimitivePortWitnessRhoThreshold source constants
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
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) <
                    ((q1217ActualRefinementGoodPositions gain (ctx index) output).card : ℝ))) ∧
          (let full := (word.trace leaf.1).target_isFull input.full
           let readAll := q1217ActualOutputState N wf A true d ∘
             definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
           ∃ freePhase : CutStaged d (.leaf N wf),
             (CutStaged.normalize freePhase).subCases = program.subCases ∧
             (CutStaged.normalize freePhase).subCases ≤
               splitting.numCases * 8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
             SplitCertified (CutStaged.normalize freePhase) ∧
             (∀ branch : (CutStaged.normalize freePhase).Branch,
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
                       (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) ∧
             ∃ (fixedSteps : List (UpState N.incidence × Finset N.incidence.Atom))
                 (fixedFin : UpState N.incidence) (fixedT : N.incidence.proposition1217Tally),
               N.incidence.ToyUpRun (⟨Aᶜ, ∅, ∅⟩ : UpState N.incidence) fixedSteps fixedFin ∧
               fixedFin.remaining = ∅ ∧ fixedT.start = Aᶜ ∧
               fixedT.steps = N.incidence.proposition1218UpCutSteps fixedSteps ∧
               fixedT.thirtyThreeBCount = 0 ∧ fixedT.fortyFourCount = 0 ∧
               fixedT.fourCount ≤ (Finset.univ.filter
                 (fun c : N.incidence.BondComponent Finset.univ =>
                   (∀ a ∈ N.incidence.toyBondComponentAtoms Finset.univ c,
                     N.incidence.degreeIn Finset.univ a = 4) ∧
                   N.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card ∧
               (∀ sa ∈ fixedT.steps, N.incidence.PieceIsTwo sa.1 sa.2 ∨
                 N.incidence.PieceIsThree sa.1 sa.2 ∨ N.incidence.PieceIsFour sa.1 sa.2 ∨
                 N.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
               ∃ phase : CutStaged d (.leaf N wf),
                 (CutStaged.normalize phase).subCases = (CutStaged.normalize freePhase).subCases ∧
                 SplitCertified (CutStaged.normalize phase) ∧
                 ∀ branch : (CutStaged.normalize phase).Branch,
                   branch.Legal (initialState (d := d) N) ∧
                   ∃ earlier : (CutStaged.normalize freePhase).Branch,
                     Branch.cells branch = Branch.cells earlier ∧
                     (branch.run (initialState (d := d) N)).restriction =
                       (earlier.run (initialState (d := d) N)).restriction ∧
                     originalCell input word leaf ∩
                         stageMap (word.trace leaf.1) input.full ⁻¹' Branch.cells branch =
                       originalCell input word leaf ∩
                         stageMap (word.trace leaf.1) input.full ⁻¹' Branch.cells earlier ∧
                     ∃ native : program.Branch,
                       native.Legal initialFree ∧
                       Branch.cells earlier = readAll ⁻¹' Branch.cells native ∧
                       Branch.cutList earlier =
                         (@ite (List (ℕ × Finset (word.target leaf.1).incidence.Atom))
                           ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅)
                           (Classical.propDecidable
                             ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅))
                           [(0, A)] []) ++
                           (@Branch.cutList F.incidence
                             (Definition94Variables d F.incidence) program native).map
                             (fun cut : ℕ × Finset F.incidence.Atom =>
                               (cut.1, cut.2.map (outputAtomEmbedding N wf A true))) ∧
                       ∃ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
                         (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
                         let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                           (CutComponent.remainderOf F.incidence sa.1).piece sa.2
                         let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
                           (CutComponent.remainderOf N.incidence
                             (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
                               (sa.2.map (outputAtomEmbedding N wf A true))
                         let prefix_ := history.map parentPiece
                         let suffix := OperationTree.branchOfCuts N.incidence
                           (Definition73RealAssociatedVariables d N.incidence)
                           (fixedT.steps.map Prod.snd) prefix_.length
                         let freeOutput := earlier.run (initialState (d := d) N)
                         let output := branch.run (initialState (d := d) N)
                         (native.run initialFree).molecule = history.map nativePiece ∧
                         freeOutput.molecule = prefix_ ++
                           CutMolecule.optional (CutComponent.remainderOf N.incidence Aᶜ) ∧
                         output.molecule = prefix_ ++ q1217TallyComponents fixedT ∧
                         Branch.cutList branch = Branch.cutList earlier ++ Branch.cutList suffix ∧
                         CutStaged.finalTree (CutStaged.ofBranch phase branch) =
                           graftFold (CutStaged.finalTree (CutStaged.ofBranch freePhase earlier))
                             (Branch.cutList suffix) ∧
                         (∀ i : ℕ, i ≤ history.length →
                           output.molecule.take i = (history.take i).map parentPiece ∧
                           output.molecule.take i = freeOutput.molecule.take i) ∧
                         (∀ (i : ℕ) (X : N.incidence.CutComponent),
                           i < history.length → freeOutput.molecule[i]? = some X →
                           output.molecule[i]? = some X ∧
                           let ctx : GoodnessContext d N.incidence :=
                             { (goodnessContext input word leaf) with restriction :=
                               ((goodnessContext input word leaf).restriction ∩
                                 (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm ⁻¹'
                                   (Branch.cells earlier)) }
                           InitialGainGoodness.Component.IsGood (inheritedGain word leaf) ctx
                               (freeOutput.molecule.take i) X →
                             InitialGainGoodness.Component.IsGood (inheritedGain word leaf) ctx
                               (output.molecule.take i) X))))
 := by
  exact actual_half_completed_phase_of_source_clauses member.1.2.2.2.2.2.1.1
    member.2.noTwoOvSegments input word leaf originalD originalEpsilon thinR empty ordered
    upper A sameBand (q97PrimitivePortWitnessRhoThreshold source constants)
      (constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
      (q97_primitive_port_witness_rho_threshold_gt source constants) T whole shapes

end
end Boltzmann.HardSphere.Proposition97Qualified
