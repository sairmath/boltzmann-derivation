module

public import Boltzmann.Molecule.Cutting.ToyRunChronology

/-!
# Encoding the actual UP cuts for the existing main cut executor

The actual atom witnesses of each `UpStep` give one existing action label.
Phase selection is bookkeeping; singletons and pairs retain their original
atom identities and have exactly one refinement. The encoding is constructed
inside existential propositions, without extracting data by elimination from
an arbitrary proof into `Type`.

A supplied `ToyUpRun` yields a position-by-position action list with the same
cut sets and final survivors. This does not assert a `ToyMainRun`: its
selection rules differ. No cut executor or output molecule is defined here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Encode the actual constructor witnesses. Empty selection steps perform
no cut; each nonempty UP cut has the same singleton refinement. -/
theorem UpStep.toyCut_exists_mainAction {st st' : UpState M} {A : Finset M.Atom}
    (step : M.UpStep st A st') :
    ∃ op : ToyMainAction M, op.atoms = A ∧
      op.refinement = (if A = ∅ then [] else [A]) := by
  classical
  cases step with
  | @degTwo n _ _ _ =>
      refine ⟨.lowerSingle n, rfl, ?_⟩
      simp [ToyMainAction.refinement]
  | chooseDegThree _ _ _ =>
      exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | chooseAny _ _ _ _ =>
      exact ⟨.bookkeeping, rfl, by simp [ToyMainAction.refinement]⟩
  | @cutSingle m _ _ =>
      refine ⟨.lowerSingle m, rfl, ?_⟩
      simp [ToyMainAction.refinement]
  | @cutPair m k _ _ _ _ _ _ =>
      refine ⟨.upperPair m k, rfl, ?_⟩
      simp [ToyMainAction.refinement]

/-- Encode every supplied UP step in its original order, retaining empty
bookkeeping positions. The action cuts equal the actual cut list, and their
fold has the actual final surviving atoms, for complete or partial runs. -/
theorem ToyUpRun.toyCut_exists_mainActions {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (run : M.ToyUpRun st steps fin) :
    ∃ ops : List (ToyMainAction M),
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops ∧
      ops.map ToyMainAction.atoms = steps.map Prod.snd ∧
      ops.foldl (fun remaining op => remaining \ op.atoms) st.remaining = fin.remaining := by
  classical
  induction run with
  | nil => exact ⟨[], List.Forall₂.nil, rfl, rfl⟩
  | @cons st st' fin A steps step _ ih =>
      obtain ⟨op, hatoms, hrefinement⟩ := step.toyCut_exists_mainAction
      obtain ⟨ops, hpaired, hcuts, hremaining⟩ := ih
      refine ⟨op :: ops, List.Forall₂.cons ⟨hatoms, hrefinement⟩ hpaired, ?_, ?_⟩
      · simp only [List.map_cons, hatoms, hcuts]
      · rw [List.foldl_cons, hatoms, ← toyUpStep_remaining_eq_sdiff step]
        exact hremaining

end Boltzmann.Molecule.RawIncidence
