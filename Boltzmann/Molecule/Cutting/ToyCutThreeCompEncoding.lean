module

public import Boltzmann.Molecule.Cutting.ToyCutUpEncoding
public import Boltzmann.Molecule.Cutting.ToyThreeCompPartition
public import Boltzmann.Molecule.Cutting.ToyCutMainExecution

/-!
# Same-run encoding and actual replay of 3COMPUP

Locked source: Definition 11.17 and Proposition 11.19, printed pages
115--119. A supplied 3COMPUP run retains its selected regions, one-mark
component choices, cleanup stages, and every original cut position. Only
the actual active UP steps reuse the existing UP step encoding; the whole
run is not replaced by a UP run.

Empty control transitions remain bookkeeping entries. Each nonempty cut
uses its original atom witnesses as one whole free cut, with no inner
refinement. Replay uses the existing complete-molecule cut executor and
its constructed well-formedness certificates. Shape and gain results are
separate from this carrier encoding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Encode each original Definition 11.17 transition. Region and phase
control entries are empty; active steps retain the actual UP witnesses. -/
theorem ToyThreeCompStep.toyCut_exists_mainAction {st st' : ToyThreeCompState M}
    {A : Finset M.Atom} (step : M.ToyThreeCompStep st A st') :
    ∃ op : ToyMainAction M, op.atoms = A ∧
      op.refinement = (if A = ∅ then [] else [A]) := by
  classical
  cases step with
  | select => exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | chooseThree => exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | chooseAnyInOne => exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | cutActive _ _ _ upStep => exact upStep.toyCut_exists_mainAction
  | @cutTwo n _ _ _ _ =>
      refine ⟨.lowerSingle n, rfl, ?_⟩
      simp [ToyMainAction.refinement]
  | finishSweep => exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | chooseOneComponent => exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | finishCleanup => exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩

/-- The supplied run admits a position-preserving action encoding with
the exact chronological cuts and the exact final survivor fold. -/
theorem ToyThreeCompRun.toyCut_exists_mainActions {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) :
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

/-- Each encoded action selects currently surviving atoms. The only
carrier prerequisite is focus inclusion, propagated along the same run.
This proves literal cut legality, not the selection rules of ToyMainRun. -/
theorem ToyThreeCompRun.toyCut_actions_legal {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    {ops : List (ToyMainAction M)} (run : M.ToyThreeCompRun st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hinv : st.up.focus ⊆ st.up.remaining) :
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
      refine List.Forall₂.cons ⟨?_, ?_, ?_⟩ (ih rest (step.focus_subset hinv))
      · rw [code.1]
        exact step.atoms_subset hinv
      · rw [code.2]
        split_ifs <;> simp
      · rw [code.2]
        split_ifs <;> simp

/-- Replay the supplied run with the existing actual cut executor. All
output and remainder certificates are constructed, and the terminal atom
count is transported through the actual survivor map. -/
theorem ToyThreeCompRun.toyCut_exists_actual_replay (hC : M.IsCMolecule)
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin)
    (hinv : st.up.focus ⊆ st.up.remaining)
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
