module

public import Boltzmann.Estimates.Prop97ActualFreeRefinementHistory
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentUpDownComposition
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses

/-!
Complete the fixed complement of the same actual nonweak-profile free program.
The free phase is restaged once; a genuine original current UP/DOWN tally on
its complement is appended at the final free-list offset.  This execution
transport supplies the full final component list and its native history.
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

private theorem tally_prefix_readback {M : RawIncidence} (V : Type) [MeasurableSpace V]
    (T : M.proposition1217Tally) (prefix_ : M.CutMolecule) (restriction : Set V) :
    let tree := OperationTree.ofCuts M V (T.steps.map Prod.snd) prefix_.length
    let state : OperationTree.State M V :=
      ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M T.start), restriction⟩
    tree.subCases = 1 ∧ SplitCertified tree ∧
      ∀ branch : tree.Branch,
        Branch.cells branch = Set.univ ∧ branch.Legal state ∧
          branch.run state = ⟨prefix_ ++ q1217TallyComponents T, restriction⟩ := by
  intro tree state
  obtain ⟨cutting, one, legal, run⟩ :=
    q1217_actual_tally_operation_after_prefix V T prefix_ restriction
  refine ⟨one, splitCertified_of_isCuttingSequence tree cutting, ?_⟩
  intro branch
  let canonical := OperationTree.branchOfCuts M V (T.steps.map Prod.snd) prefix_.length
  have same : branch = canonical :=
    (eq_cuttingBranch tree cutting branch).trans
      (eq_cuttingBranch tree cutting canonical).symm
  rw [same]
  exact ⟨by rw [eq_cuttingBranch tree cutting canonical]; exact cells_cuttingBranch tree cutting,
    legal, run⟩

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

/-- Run the supplied native program and finish its actual fixed complement.
All selections and both branches use this same closed thin band. -/
theorem actual_nonweak_profile_band_completed_phase
    (N : MoleculeData) (wf : N.WellFormed) (regular : N.incidence.IsRegular)
    (full : N.IsFull) (noTwo : N.incidence.NoTwoOvSegments)
    (thinR : N.layers.Refinement) (empty : thinR.deleted = ∅)
    (ordered : ∀ a b, N.incidence.Parent a b →
      (thinR.thinLayer b).Le (thinR.thinLayer a))
    (lower upper : ThinLayer N.layers.bounds) (loHi : lower.Le upper) (d : ℕ) :
    let A := thinR.atomsThinIcc lower upper
    let F := generalCutOutputData N wf A true
    ∀ (R : Set (Definition94Variables d F.incidence))
      (program : OperationTree F.incidence (Definition94Variables d F.incidence))
      (_certified : SplitCertified program)
      (_legal : ∀ native : program.Branch, native.Legal
        ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩),
    let initialFree : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
      ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩
    let readAll := q1217ActualOutputState N wf A true d ∘
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
    let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
    let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf N.incidence
        (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
        (sa.2.map (outputAtomEmbedding N wf A true))
    ∃ fixedT : N.incidence.proposition1217Tally,
      fixedT.start = Aᶜ ∧ fixedT.thirtyThreeBCount = 0 ∧ fixedT.fortyFourCount = 0 ∧
      fixedT.fourCount ≤ N.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
        (Finset.univ.filter (fun c : N.incidence.BondComponent Finset.univ =>
          (∀ a ∈ N.incidence.toyBondComponentAtoms Finset.univ c,
            N.incidence.degreeIn Finset.univ a = 4) ∧
          N.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card ∧
      (∀ sa ∈ fixedT.steps, N.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.incidence.PieceIsThree sa.1 sa.2 ∨ N.incidence.PieceIsFour sa.1 sa.2 ∨
        N.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ phase : CutStaged d (.leaf N wf),
        (CutStaged.normalize phase).subCases = program.subCases ∧
        SplitCertified (CutStaged.normalize phase) ∧
        ∀ branch : (CutStaged.normalize phase).Branch,
          branch.Legal (initialState (d := d) N) ∧
          ∃ native : program.Branch,
            native.Legal initialFree ∧
            Branch.cells branch = readAll ⁻¹' Branch.cells native ∧
            ∃ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
              (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
              (native.run initialFree).molecule = history.map nativePiece ∧
              (branch.run (initialState (d := d) N)).molecule =
                history.map parentPiece ++ q1217TallyComponents fixedT := by
  intro A F R program certified legal initialFree readAll nativePiece parentPiece
  obtain ⟨freePhase, freeCases, freeCertified, freeRead⟩ :=
    actual_free_program_staged_transport N wf full A d R program certified legal
  have partition := N.incidence.q1215_actual_thin_band_partition thinR empty lower upper loHi
  obtain ⟨noTop, noBottom⟩ := N.incidence.q1215_actual_thin_band_no_fixed_sides thinR
    wf.linePathWellFormed full empty ordered lower upper loHi
  obtain ⟨_upSteps, _upFin, _upT, _downFin, _t, _f, _p, _downT,
      _P, _Q, _nativeT, fixedT, _upRun, _upEmpty, _upStart, _recorded,
      _downRun, _downEmpty, _downStart, _downFour, _pStart, _pEnd, _pSteps,
      _qStart, _qSteps, _tStart, _tSteps, _cost, _noB, _no44,
      fixedStart, _fixedSteps, _fixedFour, fixedNoB, fixedNo44, fixedBudget, fixedShapes⟩ :=
    q1215_actual_current_up_down_source_tally N wf regular noTwo Aᶜ
      (thinR.atomsThinIoi upper) partition.2.2.1 noTop noBottom
  refine ⟨fixedT, fixedStart, fixedNoB, fixedNo44, fixedBudget, fixedShapes, ?_⟩
  let initial := initialState (d := d) N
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
    refine ⟨native, nativeLegal, cells, (by
      by_cases nonempty : (Finset.univ : Finset N.incidence.Atom) ≠ ∅
      · simpa only [ite_eq_left nonempty] using cuts
      · simpa only [ite_eq_right nonempty] using cuts), history, valid, nativeSame, ?_⟩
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
    obtain ⟨_native, _nativeLegal, _cells, _cuts, history, _valid, _nativeSame, originalSame⟩ := histories earlier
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
    have read := tally_prefix_readback
      (Definition73RealAssociatedVariables d N.incidence) fixedT
      prefix_ (earlier.run initial).restriction
    rw [fixedStart] at read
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
    exact (compose_cases_one _ tails tailsOne).trans freeCases
  · intro branch
    let decoded := castBranch normalizes branch
    have decodedLegal := joinedLegal decoded
    refine ⟨(castBranch_legal normalizes branch initial).mp decodedLegal, ?_⟩
    obtain ⟨earlier, tail, same⟩ := compose_decode _ tails decoded
    dsimp only [decoded] at same
    obtain ⟨native, nativeLegal, freeCells, _freeCuts, history, valid, nativeSame, originalSame⟩ :=
      histories earlier
    let prefix_ := history.map parentPiece
    have atPrefix : offset earlier = prefix_.length := by
      dsimp only [offset]
      rw [originalSame, List.length_append, Nat.add_sub_cancel]
    have sameTree : tails earlier = OperationTree.ofCuts N.incidence
        (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd) prefix_.length :=
      congrArg (OperationTree.ofCuts N.incidence
        (Definition73RealAssociatedVariables d N.incidence) (fixedT.steps.map Prod.snd)) atPrefix
    let moved := castBranch sameTree tail
    have read := tally_prefix_readback
      (Definition73RealAssociatedVariables d N.incidence) fixedT
      prefix_ (earlier.run initial).restriction
    rw [fixedStart] at read
    have tailCells : Branch.cells tail = Set.univ :=
      (castBranch_cells sameTree tail).symm.trans (read.2.2 moved).1
    have cellsSame : Branch.cells branch = Branch.cells earlier := by
      rw [← castBranch_cells normalizes branch, same, compose_cells, tailCells, Set.inter_univ]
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
    refine ⟨native, nativeLegal, cellsSame.trans freeCells, history, valid, nativeSame, outputMol⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
