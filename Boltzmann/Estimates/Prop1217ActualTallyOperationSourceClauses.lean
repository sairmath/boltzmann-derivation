module

public import Boltzmann.Estimates.Prop1217ActualTallyComponents
public import Boltzmann.Estimates.Prop1217ActualTallyOperation

/-!
# Execute the recorded tally as an actual cutting sequence

Cut exactly the recorded pieces, in their recorded order.  The chain and
subset laws prove legality at every step and identify the resulting
components with the actual tally list.  No new cut or history is selected;
this cutting tree has one sub-case and preserves the support restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem execute_steps {M : RawIncidence} (V : Type)
    (steps : List (Finset M.Atom × Finset M.Atom)) (S : Finset M.Atom)
    (chain : steps.IsChain fun sa sb => sb.1 = sa.1 \ sa.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = S)
    (subset : ∀ sa ∈ steps, sa.2 ⊆ sa.1)
    (nonempty : ∀ sa ∈ steps, sa.2.Nonempty)
    (prefix_ : M.CutMolecule) (restriction : Set V) :
    let branch := OperationTree.branchOfCuts M V (steps.map Prod.snd) prefix_.length
    let state : OperationTree.State M V :=
      ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M S), restriction⟩
    branch.Legal state ∧ branch.run state =
      ⟨prefix_ ++ steps.map (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2) ++
        CutMolecule.optional (CutComponent.remainderOf M (M.proposition1217Remaining S steps)), restriction⟩ := by
  induction steps generalizing S prefix_ with
  | nil =>
    dsimp only
    rw [List.map_nil]
    simp [OperationTree.branchOfCuts, OperationTree.Branch.Legal, OperationTree.Branch.run,
      proposition1217Remaining]
  | cons sa rest ih =>
    obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
    have atHead : sa.1 = S := head sa (by simp)
    have pieceSubset := subset sa (List.mem_cons_self ..)
    have pieceNonempty := (nonempty sa (List.mem_cons_self ..)).ne_empty
    have stateNonempty : S ≠ ∅ := by
      intro empty
      obtain ⟨a, member⟩ := nonempty sa (List.mem_cons_self ..)
      have alive := pieceSubset member
      rw [atHead, empty] at alive
      exact Finset.notMem_empty a alive
    have tailHead : ∀ sb ∈ rest.head?, sb.1 = S \ sa.2 := by
      intro sb member
      exact (link sb member).trans (congrArg (fun H => H \ sa.2) atHead)
    let R := CutComponent.remainderOf M S
    have optional : CutMolecule.optional R = [R] := CutMolecule.optional_of_ne R stateNonempty
    have get : (prefix_ ++ [R])[prefix_.length]? = some R := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have cut : (prefix_ ++ [R]).cutAt prefix_.length sa.2 =
        (prefix_ ++ [R.piece sa.2]) ++ CutMolecule.optional (CutComponent.remainderOf M (S \ sa.2)) := by
      rw [CutMolecule.cutAt_eq_append _ get, List.take_left,
        List.drop_eq_nil_of_le (by simp), CutMolecule.optional_of_ne _ pieceNonempty]
      rw [show R.remainder sa.2 = CutComponent.remainderOf M (S \ sa.2) from
        CutComponent.remainder_remainderOf M S sa.2]
      simp
    have tail := ih (S \ sa.2) tailChain tailHead
      (fun sb member => subset sb (List.mem_cons_of_mem _ member))
      (fun sb member => nonempty sb (List.mem_cons_of_mem _ member))
      (prefix_ ++ [R.piece sa.2])
    have length : (prefix_ ++ [R.piece sa.2]).length = prefix_.length + 1 := by simp
    rw [length] at tail
    change _ ∧ _
    constructor
    · change (prefix_ ++ CutMolecule.optional R).LegalCut prefix_.length sa.2 ∧ _
      rw [optional]
      refine ⟨⟨R, get, by change sa.2 ⊆ S; rwa [← atHead]⟩, ?_⟩
      change (OperationTree.branchOfCuts M V (rest.map Prod.snd) (prefix_.length + 1)).Legal
        ⟨(prefix_ ++ [R]).cutAt prefix_.length sa.2, restriction⟩
      rw [cut]
      exact tail.1
    · change (OperationTree.branchOfCuts M V (rest.map Prod.snd) (prefix_.length + 1)).run
        ⟨(prefix_ ++ CutMolecule.optional R).cutAt prefix_.length sa.2, restriction⟩ = _
      rw [optional, cut, tail.2]
      simp only [List.map_cons, proposition1217Remaining, atHead, R, List.append_assoc,
        List.singleton_append]
      rfl

/-- Execute the same complete tally after a literal unchanged prefix.  The
index offset is its actual length; no execution or count is supplied. -/
theorem q1217_actual_tally_operation_after_prefix {M : RawIncidence} (V : Type)
    (T : M.proposition1217Tally) (prefix_ : M.CutMolecule) (restriction : Set V) :
    let tree := OperationTree.ofCuts M V (T.steps.map Prod.snd) prefix_.length
    let branch := OperationTree.branchOfCuts M V (T.steps.map Prod.snd) prefix_.length
    let state : OperationTree.State M V :=
      ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M T.start), restriction⟩
    tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
      branch.run state = ⟨prefix_ ++ q1217TallyComponents T, restriction⟩ := by
  have cutting := OperationTree.ofCuts_isCuttingSequence M V (T.steps.map Prod.snd) prefix_.length
  have actual := execute_steps V T.steps T.start T.chain T.head T.piece_subset
    (fun sa member => proposition1217_pieceIsElementary_nonempty (T.elementary sa member)) prefix_ restriction
  have empty : CutMolecule.optional (CutComponent.remainderOf M ∅) = [] :=
    CutMolecule.optional_of_eq _ rfl
  refine ⟨cutting, OperationTree.subCases_eq_one_of_isCuttingSequence _ cutting, actual.1, ?_⟩
  simpa only [T.complete, empty, List.append_nil, q1217TallyComponents] using actual.2


/-- Execute the same partial Run after a literal prefix. The remaining
component is retained with its exact atoms; no terminal exhaustion or
output-shape premise is added. -/
theorem q1217_actual_run_operation_after_prefix {M : RawIncidence} (V : Type)
    (R : M.proposition1217Run) (prefix_ : M.CutMolecule) (restriction : Set V) :
    let tree := OperationTree.ofCuts M V (R.steps.map Prod.snd) prefix_.length
    let branch := OperationTree.branchOfCuts M V (R.steps.map Prod.snd) prefix_.length
    let state : OperationTree.State M V :=
      ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M R.start), restriction⟩
    tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
      branch.run state = ⟨prefix_ ++ R.steps.map
        (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2) ++
          CutMolecule.optional (CutComponent.remainderOf M R.remaining), restriction⟩ := by
  have cutting := OperationTree.ofCuts_isCuttingSequence M V (R.steps.map Prod.snd) prefix_.length
  have actual := execute_steps V R.steps R.start R.chain R.head R.piece_subset
    (fun sa member => proposition1217_pieceIsElementary_nonempty (R.elementary sa member)) prefix_ restriction
  exact ⟨cutting, OperationTree.subCases_eq_one_of_isCuttingSequence _ cutting,
    actual.1, actual.2⟩

/-- The same partial Run is a one-case legal actual operation, including
its literal optional remainder and unchanged restriction. -/
theorem q1217_actual_run_operation {M : RawIncidence} (V : Type)
    (R : M.proposition1217Run) (restriction : Set V) :
    let tree := OperationTree.ofCuts M V (R.steps.map Prod.snd) 0
    let branch := OperationTree.branchOfCuts M V (R.steps.map Prod.snd) 0
    let state : OperationTree.State M V :=
      ⟨CutMolecule.optional (CutComponent.remainderOf M R.start), restriction⟩
    tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
      branch.run state = ⟨R.steps.map
        (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2) ++
          CutMolecule.optional (CutComponent.remainderOf M R.remaining), restriction⟩ := by
  have produced := q1217_actual_run_operation_after_prefix V R [] restriction
  simpa only [List.length_nil, List.nil_append] using produced

end Boltzmann.HardSphere
