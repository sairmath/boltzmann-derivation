module

public import Boltzmann.Molecule.Cutting.Section15TransDn
public import Boltzmann.Molecule.Cutting.ToyCutMainExecution

/-!
# Replay a recorded TRANSDN prefix on complete actual molecules

Locked source: arXiv:2408.07818v3, Definition 15.5(1)--(3), printed page 182.
The existing complete-molecule free/fixed cut executor is reused without
changing its carrier maps. On the proved initial/focus-invariant runs, every
non-bookkeeping transition cuts the actual recorded singleton or pair,
without an additional internal split. The generic replay still computes
the literal surviving-set fold even without that invariant; exact local
selection is asserted below only when the invariant is supplied.

This replay proves well-formed actual outputs and the final carrier. It
does not infer elementary shape, goodness or Proposition 15.6 counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- Each central TRANS step is either bookkeeping or its actual unsplit
singleton/pair free cut, in the already verified complete-molecule executor. -/
theorem Section15TransDnStep.exists_actual_action {M : RawIncidence}
    {A Q C : Finset M.Atom} {st next : M.Section15TransState}
    (step : M.Section15TransDnStep A Q st C next) :
    ∃ op : ToyMainAction M, op.atoms = C ∧
      (op = .bookkeeping ∨ op.refinement = [C]) := by
  cases step with
  | @degTwo n _ _ _ => exact ⟨.upperSingle n, rfl, Or.inr rfl⟩
  | chooseThree _ _ _ => exact ⟨.bookkeeping, rfl, Or.inl rfl⟩
  | chooseFour _ _ _ => exact ⟨.bookkeeping, rfl, Or.inl rfl⟩
  | @cutSingle m _ _ => exact ⟨.upperSingle m, rfl, Or.inr rfl⟩
  | @cutPair m p _ _ _ => exact ⟨.upperPair m p, rfl, Or.inr rfl⟩

/-- Ordered actual operations are constructed from the legal trace. -/
theorem Section15TransDnRun.exists_actual_actions {M : RawIncidence}
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin) :
    ∃ ops : List (ToyMainAction M), ops.map ToyMainAction.atoms = steps.map Prod.snd ∧
      ∀ op ∈ ops, op = .bookkeeping ∨ op.refinement = [op.atoms] := by
  induction run with
  | nil => exact ⟨[], rfl, by simp⟩
  | @cons st next fin C steps step _ ih =>
      obtain ⟨op, atoms, unsplit⟩ := step.exists_actual_action
      obtain ⟨ops, shapes, rest⟩ := ih
      refine ⟨op :: ops, by simp only [List.map_cons, atoms, shapes], ?_⟩
      intro action member
      rcases List.mem_cons.mp member with rfl | member
      · simpa only [atoms] using unsplit
      · exact rest action member

/-- Every recorded cut in an invariant-valid run is contained in its
actual pre-state. This is proved, not inferred from a final carrier fold. -/
theorem Section15TransDnRun.cuts_live {M : RawIncidence}
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st) :
    ∀ entry ∈ steps, entry.2 ⊆ entry.1.remaining := by
  induction run with
  | nil => simp
  | cons step _ ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact step.cut_subset inv
      · exact ih (step.invariant inv) entry member

/-- At any actual state map for an invariant-valid recorded pre-state,
the chosen actual atoms decode to exactly the recorded original cut. -/
theorem Section15TransDnRun.actual_selection_exact {M : RawIncidence}
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st)
    (entry : M.Section15TransState × Finset M.Atom) (member : entry ∈ steps)
    (data : MoleculeData)
    (stateMap : (M.toyRefinementPiece entry.1.remaining entry.1.remaining).ToyCutIncidenceMap
      data.incidence) :
    (M.toyCutStateSelection entry.1.remaining stateMap entry.2).image
      (fun a => (M.toyFreeAtomEquiv entry.1.remaining (stateMap.atoms.symm a)).1) = entry.2 :=
  M.toyCutStateSelection_original entry.1.remaining stateMap entry.2
    (run.cuts_live inv entry member)

/-- Construct the actual complete-molecule replay with the exact final
original surviving carrier. No final-state map is assumed as an output. -/
def section15TransDn_actual_replay (M : RawIncidence) (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (initialMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap
      data.incidence) : M.ToyCutMainResult fin.remaining := by
  let ops := Classical.choose run.exists_actual_actions
  have atoms := (Classical.choose_spec run.exists_actual_actions).1
  have finalCarrier : ops.foldl (fun S op => S \ op.atoms) st.remaining = fin.remaining := by
    have original := run.remaining_fold
    rw [← atoms, List.foldl_map] at original
    exact original
  exact finalCarrier ▸ M.toyCutMainActions allC st.remaining data wellFormed initialMap ops

end

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- Replay from the original full input with the existing proved initial
incidence map. The actual final atoms correspond to the recorded remainder. -/
noncomputable def section15TransDn_initial_actual_replay (data : MoleculeData)
    (wellFormed : data.WellFormed) (allC : data.IsCMolecule)
    {A Q : Finset data.incidence.Atom} {fin : data.incidence.Section15TransState}
    {steps : List (data.incidence.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransDnRun A Q
      data.incidence.section15InitialTransState steps fin) :
    data.incidence.ToyCutMainResult fin.remaining :=
  data.incidence.section15TransDn_actual_replay allC run data wellFormed
    data.incidence.toyCutInitialStateMap

end Boltzmann.Molecule.MoleculeData
