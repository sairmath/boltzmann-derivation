module

public import Boltzmann.Molecule.Cutting.ToyCutUpEncoding
public import Boltzmann.Molecule.Cutting.ToyTwoConnRun
public import Boltzmann.Molecule.Cutting.ToyCutMainExecution

/-!
# Same-run encoding and actual replay of Model III

Locked source: Definitions 11.20--11.21 and Proposition 11.22, printed
pages 119--120. The lower phase retains its actual cross-layer pair priority;
it is not replaced by a DOWN run. Only each actual upper UP step reuses the
existing UP encoding. Empty phase transitions remain in the original record.

Existing action labels record the literal free single or whole-pair cut,
with no inner refinement. They do not assert another algorithm's selection
rules. Actual replay calls the existing complete-molecule executor and uses
its constructed certificates. No new executor or output hypothesis is used.
These carrier results alone do not prove the elementary shapes or gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Encode original Definition 11.21 witnesses without replacing the lower
phase by DOWN. The existing pair label is used only for its literal whole
pair free cut, not for the selection rules of a different algorithm. -/
theorem ToyTwoConnStep.toyCut_exists_mainAction {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') :
    ∃ op : ToyMainAction M, op.atoms = A ∧
      op.refinement = (if A = ∅ then [] else [A]) := by
  classical
  cases step with
  | @lowerTwo n _ _ _ _ =>
      refine ⟨.lowerSingle n, rfl, ?_⟩
      simp [ToyMainAction.refinement]
  | lowerChooseThree =>
      exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | lowerChooseAny =>
      exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | @lowerSingle m _ _ _ =>
      refine ⟨.lowerSingle m, rfl, ?_⟩
      simp [ToyMainAction.refinement]
  | @lowerPair m p _ _ _ _ _ _ =>
      refine ⟨.upperPair m p, rfl, ?_⟩
      simp [ToyMainAction.refinement]
  | finishLower =>
      exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | upper _ upStep => exact upStep.toyCut_exists_mainAction

/-- The same recorded run has the same chronological cut list and exact
terminal survivor fold. Empty phase-selection positions are retained. -/
theorem ToyTwoConnRun.toyCut_exists_mainActions {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M}
    {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) :
    ∃ ops : List (ToyMainAction M),
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops ∧
      ops.map ToyMainAction.atoms = steps.map Prod.snd ∧
      ops.foldl (fun remaining op => remaining \ op.atoms) st.up.remaining = fin.up.remaining := by
  classical
  induction run with
  | nil => exact ⟨[], List.Forall₂.nil, rfl, rfl⟩
  | @cons st st' fin A steps step _ ih =>
      obtain ⟨op, hatoms, hrefinement⟩ := step.toyCut_exists_mainAction
      obtain ⟨ops, paired, cuts, remaining⟩ := ih
      refine ⟨op :: ops, List.Forall₂.cons ⟨hatoms, hrefinement⟩ paired, ?_, ?_⟩
      · simp only [List.map_cons, hatoms, cuts]
      · rw [List.foldl_cons, hatoms, ← step.remaining_eq]
        exact remaining

/-- Each encoded action selects only its original current surviving atoms.
All nonempty recorded cuts are whole free outputs with no inner cut, and
administrative entries are empty bookkeeping. This is cut legality, not an
assertion that the actions form a ToyMainRun. -/
theorem ToyTwoConnRun.toyCut_actions_legal {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M}
    {steps : List (ToyTwoConnState M × Finset M.Atom)}
    {ops : List (ToyMainAction M)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hinv : M.ToyTwoConnCarrierInvariant U D st) :
    List.Forall₂ (fun entry op => op.atoms ⊆ entry.1.up.remaining ∧
      op.refinement.Pairwise Disjoint ∧ op.refinement.dropLast = []) steps ops := by
  classical
  induction run generalizing ops with
  | nil =>
      have hops := List.forall₂_nil_left_iff.mp paired
      subst ops
      exact List.Forall₂.nil
  | @cons st st' fin A steps step _ ih =>
      obtain ⟨op, ops, code, rest, rfl⟩ := List.forall₂_cons_left_iff.mp paired
      refine List.Forall₂.cons ⟨?_, ?_, ?_⟩ (ih rest (step.carrierInvariant hinv))
      · rw [code.1]
        exact step.atoms_subset hinv
      · rw [code.2]
        split_ifs <;> simp
      · rw [code.2]
        split_ifs <;> simp

/-- The chosen record can be replayed by the existing actual complete
molecule executor, with certificates constructed by that executor and the
exact final original atom carrier. No output well-formedness is assumed. -/
theorem ToyTwoConnRun.toyCut_exists_actual_replay (hC : M.IsCMolecule)
    {U D : Finset M.Atom} {st fin : ToyTwoConnState M}
    {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    (data : Boltzmann.Molecule.MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.up.remaining st.up.remaining).ToyCutIncidenceMap
      data.incidence) :
    ∃ ops : List (ToyMainAction M),
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops ∧
      List.Forall₂ (fun entry op => op.atoms ⊆ entry.1.up.remaining ∧
        op.refinement.Pairwise Disjoint ∧ op.refinement.dropLast = []) steps ops ∧
      ops.map ToyMainAction.atoms = steps.map Prod.snd ∧
      ops.foldl (fun remaining op => remaining \ op.atoms) st.up.remaining = fin.up.remaining ∧
      let actual := M.toyCutMainActions hC st.up.remaining data hdata stateMap ops
      (∀ output ∈ actual.outputs, output.WellFormed) ∧
      actual.remainder.WellFormed ∧ actual.remainder.incidence.atomCount = fin.up.remaining.card := by
  obtain ⟨ops, paired, cuts, remaining⟩ := run.toyCut_exists_mainActions
  let actual := M.toyCutMainActions hC st.up.remaining data hdata stateMap ops
  refine ⟨ops, paired, run.toyCut_actions_legal paired hinv, cuts, remaining,
    actual.outputsWellFormed, actual.remainderWellFormed, ?_⟩
  exact (M.toyCutMainResult_atomCount _ actual).trans (congrArg Finset.card remaining)

end Boltzmann.Molecule.RawIncidence
