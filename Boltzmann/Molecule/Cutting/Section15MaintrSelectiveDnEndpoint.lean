module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveEndpoint
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreActual

/-!
# The exact original saved endpoint for selective MAINTRDN

Source: dual Definition 15.9 Option 2 and Lemma 12.6. Each reverse-control
action is executed on the original data. Changing its free-branch
refinement leaves the same original fixed molecule and composed reader.
The record equality and endpoint identity retain literal ordered cuts,
not merely their atom union or final cardinality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Unreversing control preserves the pair/greedy event indicator. -/
theorem section15MaintrSelectiveDn_isPairOrGreedy (op : ToyMainAction M.toyReverse) :
    (M.section15UnreverseAction op).isPairOrGreedy = op.isPairOrGreedy := by
  cases op with
  | lowerGreedy action => cases action <;> rfl
  | _ => rfl

/-- Actual original outer records are exactly the nonempty cut records
of the unchanged DN main-action executor. -/
theorem section15MaintrSelectiveDn_outer_records
    {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T) :
    steps.map (fun entry => (entry.1, (M.section15UnreverseAction entry.2).atoms)) =
      M.section15GrowthOriginalRecords S
        ((M.section15MaintrDnOriginalActions steps).filter fun op => decide (op.atoms ≠ ∅)) := by
  induction run using @Section15MaintrCoreRun.rec M.toyReverse A U with
  | nil => rfl
  | @cons S T V op steps step tail ih =>
    have nonempty := step.atoms_nonempty.ne_empty
    simp only [List.map_cons, section15MaintrDnOriginalActions, M.section15UnreverseAction_atoms,
      List.filter_cons, decide_eq_true nonempty, ite_true, section15GrowthOriginalRecords]
    congr 1
    simpa only [step.remaining_eq, section15MaintrDnOriginalActions,
      M.section15UnreverseAction_atoms] using ih

/-- The full dependent original molecule-reader pair equals the saved
endpoint of the original DN executor. No reversed physical output appears. -/
theorem section15MaintrSelectiveDn_fixed_endpoint
    {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T)
    (layers : LayerData M) (d : ℕ) (allC : M.IsCMolecule)
    (current : MoleculeData) (wf : current.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : M.Section15MaintrWeakReader layers d S current stateMap) :
    M.section15TraceFixedEndpoint layers d allC S
        (steps.map fun entry => (entry.1, (M.section15UnreverseAction entry.2).atoms))
        current wf stateMap reader =
      (M.toyCutMainActionsReaders allC S current wf stateMap
        (M.section15MaintrDnOriginalActions steps) M d reader.read).2 := by
  rw [section15MaintrSelectiveDn_outer_records run]
  exact M.section15TraceFixedEndpoint_eq_mainReaders layers d allC S
    (M.section15MaintrDnOriginalActions steps) current wf stateMap reader

end
end Boltzmann.Molecule.RawIncidence
