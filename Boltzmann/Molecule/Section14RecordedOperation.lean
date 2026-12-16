module

public import Boltzmann.Molecule.Section14ReferenceNearFar
public import Boltzmann.Molecule.Cutting.Prop125Choice1

/-!
# The same elementary record is a legal operation sequence

Replay the literal recorded cuts. The run's head, chain, subset and
nonempty elementary-piece fields determine every emitted component and
leave exactly its recorded final remainder. This supplies Definition 8.10
for the actual Section 14 near/far count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem chain_operation (M : RawIncidence) (V : Type)
    (steps : List (Finset M.Atom × Finset M.Atom)) :
    ∀ (start : Finset M.Atom),
      steps.IsChain (fun s t => t.1 = s.1 \ s.2) →
      (∀ entry ∈ steps.head?, entry.1 = start) →
      (∀ entry ∈ steps, entry.2 ⊆ entry.1) →
      (∀ entry ∈ steps, entry.2.Nonempty) →
      ∀ (prior : M.CutMolecule) (restriction : Set V),
        let branch := OperationTree.branchOfCuts M V (steps.map Prod.snd) prior.length
        let state : OperationTree.State M V :=
          ⟨prior ++ CutMolecule.optional (CutComponent.remainderOf M start), restriction⟩
        branch.Legal state ∧ branch.run state =
          ⟨prior ++ M.section14RecordedPieces steps ++
            CutMolecule.optional (CutComponent.remainderOf M (M.proposition1217Remaining start steps)), restriction⟩ := by
  induction steps with
  | nil =>
      intro start _ _ _ _ prior restriction
      refine ⟨True.intro, ?_⟩
      rw [List.map_nil]
      simp [OperationTree.branchOfCuts, OperationTree.Branch.run,
        section14RecordedPieces, proposition1217Remaining]
  | cons entry rest ih =>
      intro start chain head subsets nonempty prior restriction
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have first := head entry (by simp)
      have subset := subsets entry List.mem_cons_self
      have cutNonempty := nonempty entry List.mem_cons_self
      have startNonempty : start.Nonempty := first ▸ cutNonempty.mono subset
      have tailResult := ih (entry.1 \ entry.2) tail link
        (fun e h => subsets e (List.mem_cons_of_mem _ h))
        (fun e h => nonempty e (List.mem_cons_of_mem _ h))
        (prior ++ [(CutComponent.remainderOf M entry.1).piece entry.2]) restriction
      have length : (prior ++ [(CutComponent.remainderOf M entry.1).piece entry.2]).length =
          prior.length + 1 := by simp
      dsimp only at tailResult ⊢
      rw [CutMolecule.optional_of_ne _ startNonempty.ne_empty, ← first]
      constructor
      · apply M.branchOfCuts_cons_legal V cutNonempty.ne_empty subset _ prior restriction
        rw [← length]
        exact tailResult.1
      · rw [List.map_cons, M.branchOfCuts_cons_run V cutNonempty.ne_empty, ← length, tailResult.2]
        simp only [section14RecordedPieces, List.map_cons, List.append_assoc,
          List.cons_append, List.nil_append, proposition1217Remaining, List.foldl_cons]

/-- A complete recorded elementary run is a legal cutting sequence and
its exact output is the component list used by the good-count theorem. -/
theorem section14_recorded_complete_operation (M : RawIncidence) (V : Type)
    (R : M.proposition1217Run) (nonempty : R.start.Nonempty) (complete : R.remaining = ∅)
    (restriction : Set V) :
    let branch := OperationTree.branchOfCuts M V (R.steps.map Prod.snd) 0
    let state : OperationTree.State M V := ⟨[CutComponent.remainderOf M R.start], restriction⟩
    branch.Legal state ∧ branch.run state = ⟨M.section14RecordedPieces R.steps, restriction⟩ := by
  have result := chain_operation M V R.steps R.start R.chain R.head R.piece_subset
    (fun entry member => M.proposition1217_pieceIsElementary_nonempty (R.elementary entry member)) [] restriction
  have empty : M.proposition1217Remaining R.start R.steps = ∅ := complete
  simpa only [List.length_nil, List.nil_append, empty,
    CutMolecule.optional_of_ne (CutComponent.remainderOf M R.start) nonempty.ne_empty,
    CutMolecule.optional_of_eq (CutComponent.remainderOf M ∅) rfl, List.append_nil] using result

/-- The two reference subcases followed by the same recorded cuts are a
legal two-branch operation tree. Its final component order and restriction
are exactly those used by the previously proved good counts. -/
theorem section14_recorded_split_operation (M : RawIncidence)
    (R : M.proposition1217Run) (start : R.start = Finset.univ) (complete : R.remaining = ∅)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty)
    {d : ℕ} (epsilon : ℝ) (support : Set (Definition94Variables d M)) (first second : M.Edge)
    (links : InitialLinkData M) (layers : LayerData M)
    (good : ∀ index : Fin 2,
      (1 : ℕ) ≤ (GoodnessContext.mk epsilon
        (support ∩ nearFarCases d M epsilon first second index) links layers).goodCount
          (M.section14RecordedPieces R.steps)) :
    let tree := prop122FourTree d M epsilon first second (R.steps.map Prod.snd)
    tree.subCases = 2 ∧ ∀ branch : OperationTree.Branch tree,
      branch.Legal (baseState M support) ∧
      (branch.run (baseState M support)).molecule = M.section14RecordedPieces R.steps ∧
      1 ≤ (GoodnessContext.mk epsilon (branch.run (baseState M support)).restriction links layers).goodCount
        (branch.run (baseState M support)).molecule := by
  intro tree
  refine ⟨prop122FourTree_subCases _ _ _ _ _ _, ?_⟩
  intro branch
  dsimp only [tree, prop122FourTree] at branch ⊢
  cases branch with
  | split index cutting =>
      have forced : cutting = OperationTree.branchOfCuts M (Definition94Variables d M)
          (R.steps.map Prod.snd) 0 := OperationTree.Branch.eq_branchOfCuts M _ _ 0 cutting
      subst forced
      have execution := M.section14_recorded_complete_operation (Definition94Variables d M) R
        (start.symm ▸ nonempty) complete (support ∩ nearFarCases d M epsilon first second index)
      have whole : CutComponent.remainderOf M R.start = CutComponent.whole M := by rw [start]; rfl
      dsimp only at execution
      rw [whole] at execution
      refine ⟨⟨nearFarCases_wellFormed d M epsilon first second, execution.1⟩, ?_, ?_⟩
      · change ((OperationTree.branchOfCuts M _ (R.steps.map Prod.snd) 0).run
          ⟨[CutComponent.whole M], support ∩ nearFarCases d M epsilon first second index⟩).molecule = _
        rw [execution.2]
      · change 1 ≤ (GoodnessContext.mk epsilon
          ((OperationTree.branchOfCuts M _ (R.steps.map Prod.snd) 0).run
            ⟨[CutComponent.whole M], support ∩ nearFarCases d M epsilon first second index⟩).restriction
          links layers).goodCount
          ((OperationTree.branchOfCuts M _ (R.steps.map Prod.snd) 0).run
            ⟨[CutComponent.whole M], support ∩ nearFarCases d M epsilon first second index⟩).molecule
        rw [execution.2]
        exact good index

end
end Boltzmann.Molecule.RawIncidence
