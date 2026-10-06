module

public import Boltzmann.Molecule.ActualOperationWholeCutTransport
public import Boltzmann.Molecule.ActualGeneralFreeFullness
public import Boltzmann.Estimates.Prop97ActualCutStagedLegality
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputs
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinement
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Estimates.Prop1217ActualInitialGainTransport
public import Boltzmann.Estimates.Prop1217ActualLegalSmallPiecePreservation
public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpRun
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Transport of the actual free refinement into its parent cutting phase

The free output is the literal child of the same original selection. Its
nonempty blocks occupy the initial parent block positions. Each local cut
is decoded by the actual output atom embedding and leaves the fixed child
in its original position.

The private splice facts are used by the actual finite-refiner graft.
Its public producer constructs the whole UP tally internally, executes
that tally once, refines it and profiles each actual final list. The full
clock/edge reader pulls every cell to the same parent real carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualProfileCutTree.P818
open ActualTerminalCoordinateChart
open Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents
open GeneralCutOutputRegular
open ActualGeneralFreeFullness

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem childSelection_free_map
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    (B : Finset (generalCutOutputData N wf A true).incidence.Atom) :
    childSelection N wf A true (B.map (outputAtomEmbedding N wf A true)) = B := by
  ext atom
  simp only [childSelection, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map']

private theorem freeIndex_lt_parent
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    (free : CutTree (generalCutOutputData N wf A true)
      (generalCutOutputData_wellFormed N wf A true))
    (fixed : CutTree (generalCutOutputData N wf A false)
      (generalCutOutputData_wellFormed N wf A false))
    (k : ℕ) (bound : k < (blocks free).length) :
    k < (blocks (CutTree.cut A free fixed)).length := by
  rw [blocks_length_cut]
  exact Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _)

private theorem blockLeaf_free_splice
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    (free : CutTree (generalCutOutputData N wf A true)
      (generalCutOutputData_wellFormed N wf A true))
    (fixed : CutTree (generalCutOutputData N wf A false)
      (generalCutOutputData_wellFormed N wf A false))
    (k : ℕ) (bound : k < (blocks free).length) :
    blockLeaf (CutTree.cut A free fixed) k (freeIndex_lt_parent N wf A free fixed k bound) =
      Sum.inl (blockLeaf free k bound) := by
  simp only [blockLeaf, dite_eq_left bound]

private theorem freeBlock_splice
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    (free : CutTree (generalCutOutputData N wf A true)
      (generalCutOutputData_wellFormed N wf A true))
    (fixed : CutTree (generalCutOutputData N wf A false)
      (generalCutOutputData_wellFormed N wf A false))
    (k : ℕ) (bound : k < (blocks free).length) :
    List.get (blocks (CutTree.cut A free fixed))
        ⟨k, freeIndex_lt_parent N wf A free fixed k bound⟩ =
      (List.get (blocks free) ⟨k, bound⟩).map (outputAtomEmbedding N wf A true) := by
  have appendBound : k < ((blocks free).map (Finset.map (outputAtomEmbedding N wf A true)) ++
      (blocks fixed).map (Finset.map (outputAtomEmbedding N wf A false))).length := by
    simp only [List.length_append, List.length_map]
    exact Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _)
  change (((blocks free).map (Finset.map (outputAtomEmbedding N wf A true)) ++
      (blocks fixed).map (Finset.map (outputAtomEmbedding N wf A false)))[k]'appendBound) =
    ((blocks free)[k]'bound).map (outputAtomEmbedding N wf A true)
  rw [List.getElem_append_left (by simpa only [List.length_map] using bound), List.getElem_map]

private theorem graftLeaf_free_splice
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    (free : CutTree (generalCutOutputData N wf A true)
      (generalCutOutputData_wellFormed N wf A true))
    (fixed : CutTree (generalCutOutputData N wf A false)
      (generalCutOutputData_wellFormed N wf A false))
    (k : ℕ) (bound : k < (blocks free).length)
    (B : Finset (generalCutOutputData N wf A true).incidence.Atom) :
    graftLeaf (CutTree.cut A free fixed)
        (blockLeaf (CutTree.cut A free fixed) k (freeIndex_lt_parent N wf A free fixed k bound))
        (B.map (outputAtomEmbedding N wf A true)) =
      CutTree.cut A (graftLeaf free (blockLeaf free k bound) B) fixed := by
  rw [blockLeaf_free_splice]
  change CutTree.cut A (graftLeaf free (blockLeaf free k bound)
    (childSelection N wf A true (B.map (outputAtomEmbedding N wf A true)))) fixed = _
  rw [childSelection_free_map]

private def castPhase {N : MoleculeData} {wf : N.WellFormed} {d : ℕ}
    {tree target : CutTree N wf} (same : tree = target)
    (phase : CutStaged d target) : CutStaged d tree := same.symm ▸ phase

private theorem normalize_castPhase {N : MoleculeData} {wf : N.WellFormed} {d : ℕ}
    {tree target : CutTree N wf} (same : tree = target) (phase : CutStaged d target) :
    CutStaged.normalize (castPhase same phase) = CutStaged.normalize phase := by
  cases same
  rfl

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
  have value : mol[k]'position = component :=
    (List.getElem?_eq_some_iff.mp atComponent).2
  rw [List.getElem_map, value] at block
  refine ⟨bound, ?_⟩
  change B ⊆ (blocks tree)[k]'bound
  rw [← block]
  exact subset

private theorem staged_of_legal_tree {N : MoleculeData} {wf : N.WellFormed} {d : ℕ} :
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
      obtain ⟨phase, same⟩ := staged_of_legal_tree next
        (graftLeaf tree (blockLeaf tree k bound) B) (mol.cutAt k B) restriction
        nextCorrespond certified (fun branch => (legal (.cut branch)).2)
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
        staged_of_legal_tree (next j) tree mol (restriction ∩ cells j)
          corresponds (certified.2.2 j) (fun branch => (legal (.split j branch)).2)
      choose phases same using continuations
      refine ⟨.split n moved movedPartition movedMeasurable phases, ?_⟩
      have exactCells : (fun j => terminalCell d tree (moved j)) = cells := by
        funext j
        ext state
        change ((terminalMeasurableEquiv tree d).symm
          ((terminalMeasurableEquiv tree d) state) ∈ cells j) ↔ state ∈ cells j
        rw [MeasurableEquiv.symm_apply_apply]
      exact congrArg₂ (OperationTree.split n) exactCells (funext same)

private def pullbackOperations {M : RawIncidence} {V W : Type} (read : W → V) :
    OperationTree M V → OperationTree M W
  | .leaf => .leaf
  | .cut k B next => .cut k B (pullbackOperations read next)
  | .split n cells next => .split n (fun j => read ⁻¹' cells j)
      (fun j => pullbackOperations read (next j))

private def decodePullbackBranch {M : RawIncidence} {V W : Type} (read : W → V) :
    ∀ {operations : OperationTree M V},
      (pullbackOperations read operations).Branch → operations.Branch
  | .leaf, .leaf => .leaf
  | .cut _ _ _, .cut branch => .cut (decodePullbackBranch read branch)
  | .split _ _ _, .split j branch => .split j (decodePullbackBranch read branch)

private theorem pullbackOperations_certified {M : RawIncidence} {V W : Type}
    [MeasurableSpace V] [MeasurableSpace W] (read : W → V) (measurable : Measurable read) :
    ∀ (operations : OperationTree M V), SplitCertified operations →
      SplitCertified (pullbackOperations read operations)
  | .leaf, _ => True.intro
  | .cut _ _ next, certified => pullbackOperations_certified read measurable next certified
  | .split _ _ next, certified =>
      ⟨fun state => certified.1 (read state),
        fun j => (certified.2.1 j).preimage measurable,
        fun j => pullbackOperations_certified read measurable (next j) (certified.2.2 j)⟩

private theorem pullbackOperations_legal {M : RawIncidence} {V W : Type}
    [MeasurableSpace V] (read : W → V) :
    ∀ (operations : OperationTree M V) (mol : M.CutMolecule)
      (restriction : Set V) (newRestriction : Set W), SplitCertified operations →
      (∀ branch : operations.Branch, branch.Legal ⟨mol, restriction⟩) →
      ∀ branch : (pullbackOperations read operations).Branch,
        branch.Legal ⟨mol, newRestriction⟩
  | .leaf, _, _, _, _, _, .leaf => True.intro
  | .cut k B next, mol, restriction, newRestriction, certified, legal, .cut branch =>
      ⟨(legal (.cut (decodePullbackBranch read branch))).1,
        pullbackOperations_legal read next (mol.cutAt k B) restriction newRestriction certified
          (fun branch => (legal (.cut branch)).2) branch⟩
  | .split _ cells next, mol, restriction, newRestriction, certified, legal, .split j branch =>
      ⟨fun state => certified.1 (read state),
        pullbackOperations_legal read (next j) mol (restriction ∩ cells j)
          (newRestriction ∩ read ⁻¹' cells j) (certified.2.2 j)
          (fun branch => (legal (.split j branch)).2) branch⟩

private theorem pullbackOperations_cells {M : RawIncidence} {V W : Type} (read : W → V) :
    ∀ {operations : OperationTree M V} (branch : (pullbackOperations read operations).Branch),
      OperationTree.P818.Branch.cells branch =
        read ⁻¹' OperationTree.P818.Branch.cells (decodePullbackBranch read branch)
  | .leaf, .leaf => Set.preimage_univ.symm
  | .cut _ _ _, .cut branch => pullbackOperations_cells read branch
  | .split _ _ _, .split _ branch => by
      change _ ∩ OperationTree.P818.Branch.cells branch = _
      rw [pullbackOperations_cells read branch]
      rfl

private theorem pullbackOperations_cases {M : RawIncidence} {V W : Type} (read : W → V) :
    ∀ operations : OperationTree M V,
      (pullbackOperations read operations).subCases = operations.subCases
  | .leaf => rfl
  | .cut _ _ next => pullbackOperations_cases read next
  | .split n _ next => by
      change (∑ j : Fin n, (pullbackOperations read (next j)).subCases) =
        ∑ j : Fin n, (next j).subCases
      exact Finset.sum_congr rfl (fun j _ => pullbackOperations_cases read (next j))

private def mapAtomOperations {M P : RawIncidence} {V : Type} (embed : M.Atom ↪ P.Atom) :
    OperationTree M V → OperationTree P V
  | .leaf => .leaf
  | .cut k B next => .cut k (B.map embed) (mapAtomOperations embed next)
  | .split n cells next => .split n cells (fun j => mapAtomOperations embed (next j))

private theorem mapAtomOperations_cases {M P : RawIncidence} {V : Type}
    (embed : M.Atom ↪ P.Atom) : ∀ operations : OperationTree M V,
      (mapAtomOperations embed operations).subCases = operations.subCases
  | .leaf => rfl
  | .cut _ _ next => mapAtomOperations_cases embed next
  | .split n _ next => by
      change (∑ j : Fin n, (mapAtomOperations embed (next j)).subCases) =
        ∑ j : Fin n, (next j).subCases
      exact Finset.sum_congr rfl (fun j _ => mapAtomOperations_cases embed (next j))

private theorem mapAtomOperations_certified {M P : RawIncidence} {V : Type}
    [MeasurableSpace V] (embed : M.Atom ↪ P.Atom) :
    ∀ operations : OperationTree M V, SplitCertified operations →
      SplitCertified (mapAtomOperations embed operations)
  | .leaf, _ => True.intro
  | .cut _ _ next, certified => mapAtomOperations_certified embed next certified
  | .split _ _ next, certified =>
      ⟨certified.1, certified.2.1,
        fun j => mapAtomOperations_certified embed (next j) (certified.2.2 j)⟩

private def decodeMapAtomBranch {M P : RawIncidence} {V : Type} (embed : M.Atom ↪ P.Atom) :
    ∀ {operations : OperationTree M V}, (mapAtomOperations embed operations).Branch → operations.Branch
  | .leaf, .leaf => .leaf
  | .cut _ _ _, .cut branch => .cut (decodeMapAtomBranch embed branch)
  | .split _ _ _, .split j branch => .split j (decodeMapAtomBranch embed branch)

private theorem mapAtomOperations_cells {M P : RawIncidence} {V : Type}
    (embed : M.Atom ↪ P.Atom) :
    ∀ {operations : OperationTree M V} (branch : (mapAtomOperations embed operations).Branch),
      OperationTree.P818.Branch.cells branch =
        OperationTree.P818.Branch.cells (decodeMapAtomBranch embed branch)
  | .leaf, .leaf => rfl
  | .cut _ _ _, .cut branch => mapAtomOperations_cells embed branch
  | .split _ _ _, .split _ branch =>
      congrArg (fun tail => _ ∩ tail) (mapAtomOperations_cells embed branch)

private theorem mapAtomOperations_cuts {M P : RawIncidence} {V : Type}
    (embed : M.Atom ↪ P.Atom) :
    ∀ {operations : OperationTree M V} (branch : (mapAtomOperations embed operations).Branch),
      OperationTree.P818.Branch.cutList branch =
        (OperationTree.P818.Branch.cutList (decodeMapAtomBranch embed branch)).map
          (fun cut => (cut.1, cut.2.map embed))
  | .leaf, .leaf => rfl
  | .cut _ _ _, .cut branch =>
      congrArg (List.cons _) (mapAtomOperations_cuts embed branch)
  | .split _ _ _, .split _ branch => mapAtomOperations_cuts embed branch

private theorem pullbackOperations_cuts {M : RawIncidence} {V W : Type} (read : W → V) :
    ∀ {operations : OperationTree M V} (branch : (pullbackOperations read operations).Branch),
      OperationTree.P818.Branch.cutList branch =
        OperationTree.P818.Branch.cutList (decodePullbackBranch read branch)
  | .leaf, .leaf => rfl
  | .cut _ _ _, .cut branch =>
      congrArg (List.cons _) (pullbackOperations_cuts read branch)
  | .split _ _ _, .split _ branch => pullbackOperations_cuts read branch

private theorem mapAtomOperations_empty_legal {M P : RawIncidence} {V : Type}
    [MeasurableSpace V] (embed : M.Atom ↪ P.Atom) :
    ∀ (operations : OperationTree M V) (restriction newRestriction : Set V),
      (∀ branch : operations.Branch, branch.Legal ⟨[], restriction⟩) →
      ∀ branch : (mapAtomOperations embed operations).Branch,
        branch.Legal ⟨[], newRestriction⟩
  | .leaf, _, _, _, .leaf => True.intro
  | .cut _ _ _, _restriction, _newRestriction, legal, .cut branch => by
      obtain ⟨component, atComponent, _subset⟩ :=
        (legal (.cut (decodeMapAtomBranch embed branch))).1
      change (none : Option M.CutComponent) = some component at atComponent
      cases atComponent
  | .split _ cells next, restriction, newRestriction, legal, .split j branch =>
      ⟨(legal (.split j (decodeMapAtomBranch embed branch))).1,
        mapAtomOperations_empty_legal embed (next j) (restriction ∩ cells j)
          (newRestriction ∩ cells j) (fun branch => (legal (.split j branch)).2) branch⟩

private theorem staged_free_tree
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom) (d : ℕ) :
    ∀ (operations : OperationTree (generalCutOutputData N wf A true).incidence
        (Definition73RealAssociatedVariables d N.incidence))
      (free : CutTree (generalCutOutputData N wf A true)
        (generalCutOutputData_wellFormed N wf A true))
      (fixed : CutTree (generalCutOutputData N wf A false)
        (generalCutOutputData_wellFormed N wf A false))
      (freeMol : (generalCutOutputData N wf A true).incidence.CutMolecule)
      (parentMol : N.incidence.CutMolecule)
      (restriction : Set (Definition73RealAssociatedVariables d N.incidence)),
      Corresponds free freeMol → Corresponds (CutTree.cut A free fixed) parentMol →
      SplitCertified operations →
      (∀ branch : operations.Branch, branch.Legal ⟨freeMol, restriction⟩) →
      ∃ phase : CutStaged d (CutTree.cut A free fixed),
        CutStaged.normalize phase = mapAtomOperations (outputAtomEmbedding N wf A true) operations
  | .leaf, _, _, _, _, _, _, _, _, _ => ⟨.leaf, rfl⟩
  | .cut k B next, free, fixed, freeMol, parentMol, restriction,
      freeCorrespond, parentCorrespond, certified, legal => by
      obtain ⟨branch, _, _⟩ := cells_existsUnique next certified
        (0 : Definition73RealAssociatedVariables d N.incidence)
      have firstCut : freeMol.LegalCut k B := (legal (.cut branch)).1
      obtain ⟨bound, subset⟩ := legalCut_at_block freeCorrespond firstCut
      let parentBound := freeIndex_lt_parent N wf A free fixed k bound
      have parentSubset : B.map (outputAtomEmbedding N wf A true) ⊆
          List.get (blocks (CutTree.cut A free fixed)) ⟨k, parentBound⟩ := by
        rw [freeBlock_splice N wf A free fixed k bound]
        exact Finset.map_subset_map.mpr subset
      let oneCut : CutStaged d (CutTree.cut A free fixed) :=
        .cut k parentBound (B.map (outputAtomEmbedding N wf A true)) parentSubset .leaf
      have parentFirstCut : parentMol.LegalCut k (B.map (outputAtomEmbedding N wf A true)) :=
        (CutStaged.legal_toBranch (cs := oneCut) (.cut .leaf) parentMol restriction
          parentCorrespond).1
      have freeNext : Corresponds (graftLeaf free (blockLeaf free k bound) B)
          (freeMol.cutAt k B) := by
        rw [← graftAt_eq_graftLeaf free k bound B]
        exact corresponds_graftAt freeCorrespond firstCut
      have parentNext : Corresponds
          (CutTree.cut A (graftLeaf free (blockLeaf free k bound) B) fixed)
          (parentMol.cutAt k (B.map (outputAtomEmbedding N wf A true))) := by
        rw [← graftLeaf_free_splice N wf A free fixed k bound B,
          ← graftAt_eq_graftLeaf (CutTree.cut A free fixed) k parentBound]
        exact corresponds_graftAt parentCorrespond parentFirstCut
      obtain ⟨phase, same⟩ := staged_free_tree N wf A d next
        (graftLeaf free (blockLeaf free k bound) B) fixed (freeMol.cutAt k B)
        (parentMol.cutAt k (B.map (outputAtomEmbedding N wf A true))) restriction
        freeNext parentNext certified (fun branch => (legal (.cut branch)).2)
      let splice := graftLeaf_free_splice N wf A free fixed k bound B
      refine ⟨.cut k parentBound (B.map (outputAtomEmbedding N wf A true)) parentSubset
        (castPhase splice phase), ?_⟩
      exact congrArg (OperationTree.cut k (B.map (outputAtomEmbedding N wf A true)))
        ((normalize_castPhase splice phase).trans same)
  | .split n cells next, free, fixed, freeMol, parentMol, restriction,
      freeCorrespond, parentCorrespond, certified, legal => by
      let tree := CutTree.cut A free fixed
      let moved := fun j => (terminalMeasurableEquiv tree d).symm ⁻¹' cells j
      have movedPartition : OperationTree.SplitWellFormed moved :=
        fun state => certified.1 ((terminalMeasurableEquiv tree d).symm state)
      have movedMeasurable : ∀ j, MeasurableSet (moved j) := fun j =>
        (certified.2.1 j).preimage (terminalMeasurableEquiv tree d).symm.measurable
      have continuations : ∀ j : Fin n, ∃ phase : CutStaged d tree,
          CutStaged.normalize phase = mapAtomOperations (outputAtomEmbedding N wf A true)
            (next j) := fun j =>
        staged_free_tree N wf A d (next j) free fixed freeMol parentMol
          (restriction ∩ cells j) freeCorrespond parentCorrespond (certified.2.2 j)
          (fun branch => (legal (.split j branch)).2)
      choose phases same using continuations
      refine ⟨.split n moved movedPartition movedMeasurable phases, ?_⟩
      have exactCells : (fun j => terminalCell d tree (moved j)) = cells := by
        funext j
        ext state
        change ((terminalMeasurableEquiv tree d).symm
          ((terminalMeasurableEquiv tree d) state) ∈ cells j) ↔ state ∈ cells j
        rw [MeasurableEquiv.symm_apply_apply]
      exact congrArg₂ (OperationTree.split n) exactCells (funext same)

private def wholeFreeOperations (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom) {V : Type}
    (operations : OperationTree (generalCutOutputData N wf A true).incidence V) :
    OperationTree N.incidence V :=
  if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then
    .cut 0 A (mapAtomOperations (outputAtomEmbedding N wf A true) operations)
  else mapAtomOperations (outputAtomEmbedding N wf A true) operations

private theorem staged_whole_free_tree
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom) (d : ℕ)
    (operations : OperationTree (generalCutOutputData N wf A true).incidence
      (Definition73RealAssociatedVariables d N.incidence))
    (certified : SplitCertified operations)
    (legal : ∀ branch : operations.Branch, branch.Legal
      ⟨CutMolecule.optional (CutComponent.remainderOf
        (generalCutOutputData N wf A true).incidence Finset.univ), Set.univ⟩) :
    ∃ phase : CutStaged d (.leaf N wf),
      CutStaged.normalize phase = wholeFreeOperations N wf A operations := by
  let F := generalCutOutputData N wf A true
  let G := generalCutOutputData N wf A false
  let free : CutTree F (generalCutOutputData_wellFormed N wf A true) := .leaf F _
  let fixed : CutTree G (generalCutOutputData_wellFormed N wf A false) := .leaf G _
  let initial := CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ)
  let initialFree := CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ)
  have initialCorrespond : Corresponds (.leaf N wf) initial :=
    map_atoms_optional (CutComponent.remainderOf N.incidence Finset.univ)
  have freeCorrespond : Corresponds free initialFree :=
    map_atoms_optional (CutComponent.remainderOf F.incidence Finset.univ)
  by_cases nonempty : (Finset.univ : Finset N.incidence.Atom) ≠ ∅
  · have bound : 0 < (blocks (.leaf N wf)).length := by
      change 0 < (optionalAtoms (Finset.univ : Finset N.incidence.Atom)).length
      rw [optionalAtoms_of_ne nonempty]
      simp only [List.length_cons, List.length_nil]
      decide
    have subset : A ⊆ List.get (blocks (.leaf N wf)) ⟨0, bound⟩ := by
      change A ⊆ (optionalAtoms (Finset.univ : Finset N.incidence.Atom))[0]'bound
      simp only [optionalAtoms_of_ne nonempty, List.getElem_cons_zero]
      exact Finset.subset_univ A
    have selected : (Finset.univ.filter (· ∈ A) : Finset N.incidence.Atom) = A := by
      ext atom
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have graft : graftLeaf (.leaf N wf) (blockLeaf (.leaf N wf) 0 bound) A =
        CutTree.cut A free fixed := by
      exact congrArg (fun B : Finset N.incidence.Atom => CutTree.cut B
        (.leaf (generalCutOutputData N wf B true) (generalCutOutputData_wellFormed N wf B true))
        (.leaf (generalCutOutputData N wf B false) (generalCutOutputData_wellFormed N wf B false))) selected
    let oneCut : CutStaged d (.leaf N wf) := .cut 0 bound A subset .leaf
    have firstCut : initial.LegalCut 0 A :=
      (CutStaged.legal_toBranch (cs := oneCut) (.cut .leaf) initial Set.univ
        initialCorrespond).1
    have parentCorrespond : Corresponds (CutTree.cut A free fixed) (initial.cutAt 0 A) := by
      rw [← graft, ← graftAt_eq_graftLeaf (.leaf N wf) 0 bound A]
      exact corresponds_graftAt initialCorrespond firstCut
    obtain ⟨phase, same⟩ := staged_free_tree N wf A d operations free fixed initialFree
      (initial.cutAt 0 A) Set.univ freeCorrespond parentCorrespond certified legal
    refine ⟨.cut 0 bound A subset (castPhase graft phase), ?_⟩
    change OperationTree.cut 0 A (CutStaged.normalize (castPhase graft phase)) = _
    rw [normalize_castPhase, same]
    exact (ite_eq_left nonempty).symm
  · have empty : (Finset.univ : Finset N.incidence.Atom) = ∅ := not_ne_iff.mp nonempty
    have freeEmpty : (Finset.univ : Finset F.incidence.Atom) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro atom _member
      have original : (outputAtomEmbedding N wf A true atom) ∈
          (Finset.univ : Finset N.incidence.Atom) := Finset.mem_univ _
      rw [empty] at original
      exact Finset.notMem_empty _ original
    have initialEmpty : initial = [] := CutMolecule.optional_of_eq _ empty
    have initialFreeEmpty : initialFree = [] := CutMolecule.optional_of_eq _ freeEmpty
    have mappedLegal : ∀ branch :
        (mapAtomOperations (outputAtomEmbedding N wf A true) operations).Branch,
        branch.Legal ⟨initial, Set.univ⟩ := by
      rw [initialEmpty]
      apply mapAtomOperations_empty_legal (outputAtomEmbedding N wf A true) operations Set.univ Set.univ
      simpa only [← initialFreeEmpty] using legal
    have mappedCertified : SplitCertified
        (mapAtomOperations (outputAtomEmbedding N wf A true) operations) :=
      mapAtomOperations_certified (outputAtomEmbedding N wf A true) operations certified
    obtain ⟨phase, same⟩ := staged_of_legal_tree
      (mapAtomOperations (outputAtomEmbedding N wf A true) operations) (.leaf N wf)
      initial Set.univ initialCorrespond mappedCertified mappedLegal
    exact ⟨phase, same.trans (ite_eq_right nonempty).symm⟩

private theorem wholeFreeOperations_cases
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    {V : Type} (operations : OperationTree (generalCutOutputData N wf A true).incidence V) :
    (wholeFreeOperations N wf A operations).subCases = operations.subCases := by
  unfold wholeFreeOperations
  split <;> exact mapAtomOperations_cases (outputAtomEmbedding N wf A true) operations

private theorem wholeFreeOperations_decode
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    {V : Type} (operations : OperationTree (generalCutOutputData N wf A true).incidence V)
    (branch : (wholeFreeOperations N wf A operations).Branch) :
    ∃ native : operations.Branch,
      OperationTree.P818.Branch.cells branch = OperationTree.P818.Branch.cells native ∧
      OperationTree.P818.Branch.cutList branch =
        (if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then [(0, A)] else []) ++
          (OperationTree.P818.Branch.cutList native).map
            (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true))) := by
  revert branch
  let property := fun tree : OperationTree N.incidence V =>
    ∀ branch : tree.Branch, ∃ native : operations.Branch,
      OperationTree.P818.Branch.cells branch = OperationTree.P818.Branch.cells native ∧
      OperationTree.P818.Branch.cutList branch =
        (if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then [(0, A)] else []) ++
          (OperationTree.P818.Branch.cutList native).map
            (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))
  change property (wholeFreeOperations N wf A operations)
  by_cases nonempty : (Finset.univ : Finset N.incidence.Atom) ≠ ∅
  · have explicit : property (OperationTree.cut 0 A
        (mapAtomOperations (outputAtomEmbedding N wf A true) operations)) := by
      intro branch
      cases branch with
      | cut tail =>
        refine ⟨decodeMapAtomBranch (outputAtomEmbedding N wf A true) tail,
          mapAtomOperations_cells (outputAtomEmbedding N wf A true) tail, ?_⟩
        change (0, A) :: OperationTree.P818.Branch.cutList tail = _
        rw [mapAtomOperations_cuts, ite_eq_left nonempty]
        rfl
    have same : wholeFreeOperations N wf A operations = OperationTree.cut 0 A
        (mapAtomOperations (outputAtomEmbedding N wf A true) operations) := ite_eq_left nonempty
    exact same.symm ▸ explicit
  · have explicit : property (mapAtomOperations (outputAtomEmbedding N wf A true) operations) := by
      intro branch
      refine ⟨decodeMapAtomBranch (outputAtomEmbedding N wf A true) branch,
        mapAtomOperations_cells (outputAtomEmbedding N wf A true) branch, ?_⟩
      rw [mapAtomOperations_cuts, ite_eq_right nonempty, List.nil_append]
    have same : wholeFreeOperations N wf A operations =
        mapAtomOperations (outputAtomEmbedding N wf A true) operations := ite_eq_right nonempty
    exact same.symm ▸ explicit

private def castOperationBranch {M : RawIncidence} {V : Type}
    {tree target : OperationTree M V} (same : tree = target) (branch : tree.Branch) :
    target.Branch := same ▸ branch

private theorem castOperationBranch_cells {M : RawIncidence} {V : Type}
    {tree target : OperationTree M V} (same : tree = target) (branch : tree.Branch) :
    OperationTree.P818.Branch.cells branch =
      OperationTree.P818.Branch.cells (castOperationBranch same branch) := by
  cases same
  rfl

private theorem castOperationBranch_cuts {M : RawIncidence} {V : Type}
    {tree target : OperationTree M V} (same : tree = target) (branch : tree.Branch) :
    OperationTree.P818.Branch.cutList branch =
      OperationTree.P818.Branch.cutList (castOperationBranch same branch) := by
  cases same
  rfl

private theorem full_no_top_fixed (M : RawIncidence) (full : M.IsFull) :
    M.NoCTopFixedEndIn Finset.univ Finset.univ := by
  intro port _member _kind _side fixed
  rw [M.portForm_of_intact (M.segmentIntact_univ _)] at fixed
  exact M.isFull_iff_no_fixedEnd.mp full _ fixed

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

/-- Graft the supplied actual free program through the complete original
ALL-variable reader.  This is the transport used for the sparse stopping
cells and for their literal refinement histories.  Its cost is exactly the
number of leaves of that same program, including the atom-empty case. -/
theorem actual_free_program_staged_transport
    (N : MoleculeData) (wf : N.WellFormed) (full : N.incidence.IsFull)
    (A : Finset N.incidence.Atom) (d : ℕ)
    (R : Set (Definition94Variables d (generalCutOutputData N wf A true).incidence))
    (program : OperationTree (generalCutOutputData N wf A true).incidence
      (Definition94Variables d (generalCutOutputData N wf A true).incidence))
    (certified : SplitCertified program)
    (legal : ∀ native : program.Branch, native.Legal
      ⟨CutMolecule.optional (CutComponent.remainderOf
        (generalCutOutputData N wf A true).incidence Finset.univ), R⟩) :
    let readAll := q1217ActualOutputState N wf A true d ∘
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
    ∃ phase : CutStaged d (.leaf N wf),
      (CutStaged.normalize phase).subCases = program.subCases ∧
      SplitCertified (CutStaged.normalize phase) ∧
      ∀ branch : (CutStaged.normalize phase).Branch,
        branch.Legal (initialState (d := d) N) ∧
        ∃ native : program.Branch,
          native.Legal ⟨CutMolecule.optional (CutComponent.remainderOf
            (generalCutOutputData N wf A true).incidence Finset.univ), R⟩ ∧
          OperationTree.P818.Branch.cells branch =
            readAll ⁻¹' OperationTree.P818.Branch.cells native ∧
          OperationTree.P818.Branch.cutList branch =
            (if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then [(0, A)] else []) ++
              (OperationTree.P818.Branch.cutList native).map
                (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true))) := by
  intro readAll
  have measurableRead : Measurable readAll :=
    (q1217_actual_output_state_measurable N wf A true d).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable
  let pulled := pullbackOperations readAll program
  have pulledCertified : SplitCertified pulled :=
    pullbackOperations_certified readAll measurableRead program certified
  have pulledLegal : ∀ branch : pulled.Branch, branch.Legal
      ⟨CutMolecule.optional (CutComponent.remainderOf
        (generalCutOutputData N wf A true).incidence Finset.univ), Set.univ⟩ :=
    pullbackOperations_legal readAll program _ R Set.univ certified legal
  obtain ⟨phase, same⟩ := staged_whole_free_tree N wf A d pulled pulledCertified pulledLegal
  refine ⟨phase, ?_, CutStaged.splitCertified_normalize phase, ?_⟩
  · rw [same, wholeFreeOperations_cases, pullbackOperations_cases]
  · intro branch
    have originalLegal := actual_cut_staged_initial_legal N wf d phase (CutStaged.ofBranch phase branch)
    rw [CutStaged.toBranch_ofBranch] at originalLegal
    refine ⟨originalLegal, ?_⟩
    obtain ⟨native, cells, cuts⟩ := wholeFreeOperations_decode N wf A pulled
      (castOperationBranch same branch)
    refine ⟨decodePullbackBranch readAll native, legal _, ?_, ?_⟩
    · exact (castOperationBranch_cells same branch).trans
        (cells.trans (pullbackOperations_cells readAll native))
    · rw [pullbackOperations_cuts readAll native] at cuts
      exact (castOperationBranch_cuts same branch).trans cuts

/-- Construct the same whole free tally, certified finite refinement and
final port profiles, and graft their literal schedule into the original
target's actual cutting phase. All physical refinement inputs come from
the qualified original support. The phase keeps every EMPTY coordinate.

The final bad-profile family and its original small-rho budget must be
consumed on these same refiner outputs and codes; no Blueprint badCount
identity or final gain lower bound is asserted here. -/
theorem actual_leaf_free_refinement_transport
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (word.target leaf.1).incidence.Atom) :
    let N := word.target leaf.1
    let wf : N.WellFormed := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let wfF : F.WellFormed := generalCutOutputData_wellFormed N wf A true
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) originalD
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let R : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N wf A true d ∘ (word.trace leaf.1).stateTransport) '' originalBase
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let ctx : GoodnessContext d F.incidence := ⟨epsilon, R, F.links, F.layers⟩
    freeD.eps = epsilon ∧ ∃ T : F.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      ∃ refiner : OperationTree F.incidence (Definition94Variables d F.incidence),
        refiner.subCases ≤ 2 ^ Fintype.card F.incidence.Atom ∧ SplitCertified refiner ∧
        (∀ branch : refiner.Branch,
          branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
          (branch.run ⟨q1217TallyComponents T, R⟩).molecule.Sound ∧
          (branch.run ⟨q1217TallyComponents T, R⟩).restriction ⊆ R ∧
          (∀ X ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule, X.IsElementary) ∧
          GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, R⟩).molecule = T.fourCount ∧
          (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
            (q1217ActualRefinementChargedPositions gain ctx
              (branch.run ⟨q1217TallyComponents T, R⟩)).card ∧
          (let output := branch.run ⟨q1217TallyComponents T, R⟩
           let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
           (∀ i X, List.get?Internal output.molecule i = some X → X.IsThirtyThreeA →
             ∀ n n', X.atoms = {n, n'} → F.incidence.OvParent n n' →
               ¬ F.incidence.PrimitivePair ctx.layers n n' →
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
           ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
             List.get?Internal (q1217TallyComponents T) j = some Y →
             InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
               ∃ Z, List.get?Internal output.molecule (index j) = some Z ∧
                 InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z)) ∧
        (∀ branch : refiner.Branch,
          (∀ X ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule,
            X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour) ∧
          (∀ X ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule,
            X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA)) ∧
        (let program := q1217RefinementTreeCompose
          (OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
            (T.steps.map Prod.snd) 0)
          (fun _ => q1217RefinementTreeCompose refiner (fun branch =>
            OperationTree.split
              (q1217ActualPrimitivePortCellSplitting F wfF
                (branch.run ⟨q1217TallyComponents T, R⟩).molecule d epsilon).numCases
              (fun code => {state | (q1217ActualPrimitivePortCellSplitting F wfF
                (branch.run ⟨q1217TallyComponents T, R⟩).molecule d epsilon).Part code state})
              (fun _ => .leaf)))
         let full := (word.trace leaf.1).target_isFull input.full
         let readAll := q1217ActualOutputState N wf A true d ∘
           definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
         ∃ phase : CutStaged d (.leaf N wf),
           (CutStaged.normalize phase).subCases = program.subCases ∧
           (CutStaged.normalize phase).subCases ≤
             8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
           SplitCertified (CutStaged.normalize phase) ∧
           ∀ branch : (CutStaged.normalize phase).Branch,
             branch.Legal (initialState (d := d) N) ∧
             ∃ native : program.Branch,
               OperationTree.P818.Branch.cells branch =
                 readAll ⁻¹' OperationTree.P818.Branch.cells native ∧
               OperationTree.P818.Branch.cutList branch =
                 (@ite (List (ℕ × Finset (word.target leaf.1).incidence.Atom))
                   ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅)
                   (Classical.propDecidable
                     ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅))
                   [(0, A)] []) ++
                   (OperationTree.P818.Branch.cutList native).map
                     (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))) := by
  intro N wf F wfF nativeD freeD originalBase R gain ctx
  obtain ⟨full, regular, forest, constant, monotone⟩ :=
    actual_leaf_free_refinement_inputs parameters member input word leaf A
  have fullF := generalCutOutput_free_isFull N wf A full
  have regularF := generalCutOutputData_isRegular N wf A regular true
  have noTwo := q1218_actual_prefix_noTwo (word.trace leaf.1) member.2.noTwoOvSegments
  have noTwoF := p1218_actual_output_noTwoOvSegments N wf noTwo A true
  have noTop := full_no_top_fixed F.incidence fullF
  obtain ⟨steps, fin, T, trace, _terminal, whole, recorded, _four, _good⟩ :=
    proposition1218_up_exists_complete_tally wfF.linePathWellFormed wfF.parentAcyclic
      regularF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts noTwoF Finset.univ noTop
  have inv : F.incidence.UpInvariant (⟨Finset.univ, ∅, ∅⟩ : UpState F.incidence) :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun atom equal => False.elim ((Finset.singleton_ne_empty atom) equal.symm)⟩
  have mono : F.incidence.MonoProperty (⟨Finset.univ, ∅, ∅⟩ : UpState F.incidence) := by
    constructor
    · intro port member
      simp only [Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  have zeroCounters := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    wfF.linePathWellFormed wfF.parentAcyclic regularF wfF.atomsHaveTwoTopPorts
      wfF.atomsHaveTwoBottomPorts noTwoF trace inv mono recorded
  have noExceptional := proposition1218_upRun_tally_noExceptional wfF.linePathWellFormed
    wfF.parentAcyclic regularF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts
      noTwoF trace inv mono recorded
  have initialSmall := tally_small_inventory wfF.linePathWellFormed wfF.parentAcyclic regularF T noExceptional
  obtain ⟨refiner, bound, certified, outputs⟩ :=
    q1217_actual_free_finite_ov_certified_charge_refinement N wf regular full forest A
      freeD epsilon R gain constant monotone T whole
  have epsilonRead : freeD.eps = epsilon := by
    change originalD.eps = epsilon
    exact originalEpsilon
  have finalInventory : ∀ branch : refiner.Branch,
      (∀ X ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule,
        X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour) ∧
      (∀ X ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule,
        X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) := by
    intro branch
    exact ⟨q1217_actual_legal_small_piece_preservation branch
        ⟨q1217TallyComponents T, R⟩ (outputs branch).1 initialSmall,
      q1217_actual_legal_small_piece_allowed_shapes branch
        ⟨q1217TallyComponents T, R⟩ (outputs branch).1 initialSmall
        (outputs branch).2.2.2.1⟩
  refine ⟨epsilonRead, T, whole, zeroCounters.1, zeroCounters.2,
    refiner, bound, certified, outputs, finalInventory, ?_⟩
  let next := fun branch : refiner.Branch => profileOperations F wfF
    (branch.run ⟨q1217TallyComponents T, R⟩).molecule d epsilon
  let profiled := q1217RefinementTreeCompose refiner next
  let tally := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
    (T.steps.map Prod.snd) 0
  let program := q1217RefinementTreeCompose tally (fun _ => profiled)
  have profileCertified : ∀ branch, SplitCertified (next branch) := fun branch =>
    profileOperations_certified F wfF (branch.run ⟨q1217TallyComponents T, R⟩).molecule d epsilon
  have profiledCertified : SplitCertified profiled :=
    compose_certified refiner next certified profileCertified
  have profiledLegal : ∀ branch : profiled.Branch,
      branch.Legal ⟨q1217TallyComponents T, R⟩ := by
    intro branch
    obtain ⟨before, after, _same, legal⟩ :=
      q1217_refinement_tree_compose_decode refiner next branch ⟨q1217TallyComponents T, R⟩
    exact legal.mpr ⟨(outputs before).1,
      profileOperations_legal F wfF (before.run ⟨q1217TallyComponents T, R⟩).molecule
        d epsilon (before.run ⟨q1217TallyComponents T, R⟩) after⟩
  have profileCost : ∀ branch, (next branch).subCases ≤ 4 ^ Fintype.card F.incidence.Atom := by
    intro branch
    rw [profileOperations_cases]
    exact q1217_actual_primitive_port_cell_splitting_cost F wfF
      (branch.run ⟨q1217TallyComponents T, R⟩).molecule (outputs branch).2.1 d epsilon
  have profiledCost := q1217_refinement_tree_compose_subCases refiner next
    (4 ^ Fintype.card F.incidence.Atom) profileCost
  obtain ⟨cutting, tallyCases, tallyLegal, tallyRun⟩ :=
    q1217_actual_tally_operation (Definition94Variables d F.incidence) T R
  rw [whole] at tallyLegal tallyRun
  let initialFree : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩
  have designated (branch : tally.Branch) :
      branch = OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
        (T.steps.map Prod.snd) 0 :=
    (eq_cuttingBranch tally cutting branch).trans
      (eq_cuttingBranch tally cutting
        (OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
          (T.steps.map Prod.snd) 0)).symm
  have programLegal : ∀ branch : program.Branch, branch.Legal initialFree := by
    intro branch
    obtain ⟨before, after, _same, legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => profiled) branch initialFree
    rw [designated before] at legal
    exact legal.mpr ⟨tallyLegal, by rw [tallyRun]; exact profiledLegal after⟩
  have tallyCertified : SplitCertified tally := splitCertified_of_isCuttingSequence tally cutting
  have programCertified : SplitCertified program :=
    compose_certified tally (fun _ => profiled) tallyCertified (fun _ => profiledCertified)
  have programCost : program.subCases ≤ 8 ^ Fintype.card F.incidence.Atom := by
    calc
      program.subCases ≤ tally.subCases * (refiner.subCases * 4 ^ Fintype.card F.incidence.Atom) :=
        q1217_refinement_tree_compose_subCases tally (fun _ => profiled) _ (fun _ => profiledCost)
      _ = refiner.subCases * 4 ^ Fintype.card F.incidence.Atom := by rw [tallyCases, one_mul]
      _ ≤ 2 ^ Fintype.card F.incidence.Atom * 4 ^ Fintype.card F.incidence.Atom :=
        Nat.mul_le_mul_right _ bound
      _ = 8 ^ Fintype.card F.incidence.Atom := by
        rw [← mul_pow]
        norm_num
  let readAll := q1217ActualOutputState N wf A true d ∘
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
  have measurableRead : Measurable readAll :=
    (q1217_actual_output_state_measurable N wf A true d).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable
  let pulled := pullbackOperations readAll program
  have pulledCertified : SplitCertified pulled :=
    pullbackOperations_certified readAll measurableRead program programCertified
  have pulledLegal : ∀ branch : pulled.Branch, branch.Legal
      ⟨initialFree.molecule, Set.univ⟩ :=
    pullbackOperations_legal readAll program initialFree.molecule R Set.univ programCertified programLegal
  obtain ⟨phase, same⟩ := staged_whole_free_tree N wf A d pulled pulledCertified pulledLegal
  have exactCases : (CutStaged.normalize phase).subCases = program.subCases := by
    rw [same, wholeFreeOperations_cases, pullbackOperations_cases]
  let embed := (outputAtomEmbedding N wf A true).trans (word.trace leaf.1).retainedAtomEmbedding
  have atomBound : Fintype.card F.incidence.Atom ≤ Fintype.card source.molecule.data.incidence.Atom :=
    Fintype.card_le_of_injective embed embed.injective
  refine ⟨phase, exactCases, ?_, CutStaged.splitCertified_normalize phase, ?_⟩
  · rw [exactCases]
    exact programCost.trans (Nat.pow_le_pow_right (by decide) atomBound)
  · intro branch
    have legal := actual_cut_staged_initial_legal N wf d phase (CutStaged.ofBranch phase branch)
    rw [CutStaged.toBranch_ofBranch] at legal
    refine ⟨legal, ?_⟩
    obtain ⟨native, cells, cuts⟩ := wholeFreeOperations_decode N wf A pulled
      (castOperationBranch same branch)
    refine ⟨decodePullbackBranch readAll native, ?_, ?_⟩
    · exact (castOperationBranch_cells same branch).trans
        (cells.trans (pullbackOperations_cells readAll native))
    · rw [pullbackOperations_cuts readAll native] at cuts
      have joined := (castOperationBranch_cuts same branch).trans cuts
      by_cases nonempty : (Finset.univ : Finset N.incidence.Atom) ≠ ∅
      · simpa only [program, tally, profiled, next, profileOperations, ite_eq_left nonempty] using joined
      · simpa only [program, tally, profiled, next, profileOperations, ite_eq_right nonempty] using joined

end
end Boltzmann.HardSphere.Proposition97Qualified
