module

public import Boltzmann.Molecule.Cutting.Section15TraceFixedEndpoint
public import Boltzmann.Molecule.Cutting.Section15MaintrCore

/-!
# Exact saved endpoint of a selectively repaired MAINTR core

Source: Definition 15.9 Option 2 and Lemma 12.6. The literal core has
no empty bookkeeping actions. Its recorded outer cuts therefore have
exactly the same final complete molecule AND original-coordinate reader
as the existing main-action executor. Refining a free branch does not
change this saved endpoint. This identity does not assert output gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

theorem Section15MaintrCoreRun.outer_records {M : RawIncidence}
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T) :
    steps.map (fun entry => (entry.1, entry.2.atoms)) =
      M.section15GrowthOriginalRecords S
        ((steps.map Prod.snd).filter fun op => decide (op.atoms ≠ ∅)) := by
  induction run with
  | nil => rfl
  | @cons S T V op steps step tail ih =>
    have nonempty := step.atoms_nonempty.ne_empty
    simp only [List.map_cons, List.filter_cons, decide_eq_true nonempty, ite_true,
      section15GrowthOriginalRecords]
    rw [← step.remaining_eq, ← ih]

/-- The complete dependent saved reader pair, not only the atom carrier,
agrees with the actual original core executor. -/
theorem Section15MaintrCoreRun.fixed_endpoint {M : RawIncidence}
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T)
    (layers : LayerData M) (d : ℕ) (allC : M.IsCMolecule)
    (current : MoleculeData) (wf : current.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : M.Section15MaintrWeakReader layers d S current stateMap) :
    M.section15TraceFixedEndpoint layers d allC S
        (steps.map fun entry => (entry.1, entry.2.atoms)) current wf stateMap reader =
      (M.toyCutMainActionsReaders allC S current wf stateMap
        (steps.map Prod.snd) M d reader.read).2 := by
  rw [run.outer_records]
  exact M.section15TraceFixedEndpoint_eq_mainReaders layers d allC S
    (steps.map Prod.snd) current wf stateMap reader

end
end Boltzmann.Molecule.RawIncidence
