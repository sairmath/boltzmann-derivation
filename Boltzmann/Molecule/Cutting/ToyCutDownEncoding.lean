module

public import Boltzmann.Molecule.Cutting.ToyRunChronology
public import Boltzmann.Molecule.Cutting.ToyDown

/-!
# Encoding actual DOWN cuts on the original incidence

DOWN reverses the algorithm's selection relation, while each encoded action
is an action on the original incidence `M`. The original atoms, ports,
layers and readers are retained by the existing actual cut executor.

Each existing DOWN constructor supplies its actual atom witnesses. Empty
selection steps remain bookkeeping; each nonempty cut has one refinement.
No reversed output molecule or replacement algorithm is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Encode the actual constructor witnesses. Empty selection steps perform
no cut; each nonempty DOWN cut has the same singleton refinement. -/
theorem ToyDownStep.toyCut_exists_mainAction (M : RawIncidence)
    {st st' : UpState M.toyReverse} {A : Finset M.Atom}
    (step : M.ToyDownStep st A st') :
    ∃ op : ToyMainAction M, op.atoms = A ∧
      op.refinement = (if A = ∅ then [] else [A]) := by
  classical
  induction step using @UpStep.rec M.toyReverse st with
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

/-- Encode every supplied DOWN step in its original order, retaining empty
bookkeeping positions. The action cuts equal the actual cut list, and their
fold has the actual final surviving atoms, for complete or partial runs. -/
theorem ToyDownRun.toyCut_exists_mainActions (M : RawIncidence)
    {st fin : UpState M.toyReverse}
    {steps : List (UpState M.toyReverse × Finset M.Atom)}
    (run : M.ToyDownRun st steps fin) :
    ∃ ops : List (ToyMainAction M),
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops ∧
      ops.map ToyMainAction.atoms = steps.map Prod.snd ∧
      ops.foldl (fun remaining op => remaining \ op.atoms) st.remaining = fin.remaining := by
  classical
  induction run with
  | nil => exact ⟨[], List.Forall₂.nil, rfl, rfl⟩
  | @cons st st' fin A steps step _ ih =>
      obtain ⟨op, hatoms, hrefinement⟩ := ToyDownStep.toyCut_exists_mainAction M step
      obtain ⟨ops, hpaired, hcuts, hremaining⟩ := ih
      refine ⟨op :: ops, List.Forall₂.cons ⟨hatoms, hrefinement⟩ hpaired, ?_, ?_⟩
      · simp only [List.map_cons, hatoms, hcuts]
      · rw [List.foldl_cons, hatoms, ← toyUpStep_remaining_eq_sdiff step]
        exact hremaining

end Boltzmann.Molecule.RawIncidence
