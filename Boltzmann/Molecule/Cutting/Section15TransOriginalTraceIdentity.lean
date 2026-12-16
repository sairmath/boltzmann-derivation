module

public import Boltzmann.Molecule.Cutting.Section15TransOriginalTraceShapes
public import Boltzmann.Molecule.Cutting.Section15TraceFixedEndpoint

/-!
# Exact fixed endpoint reader of the original TRANSDN records

Source: Definition 15.5(1)--(3), page 182, and Definition 8.16.
The original records and the SAME chosen actual central action list have
identical ordered nonempty cut carriers. Therefore they yield the identical
saved complete molecule together with its common-source reader, as a
dependent pair. Equality of only surviving atoms or output cardinalities
is not substituted. No terminal sweep or physical-goodness claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem originalRecords_cuts (S : Finset M.Atom) (ops : List (ToyMainAction M)) :
    (M.section15GrowthOriginalRecords S ops).map Prod.snd = ops.map ToyMainAction.atoms := by
  induction ops generalizing S with
  | nil => rfl
  | cons op rest ih =>
    simp only [section15GrowthOriginalRecords, List.map_cons, ih]

/-- The chosen replay keeps exactly the same ordered nonempty original
cut carriers; before-state annotations are not used to fabricate a match. -/
theorem Section15TransDnRun.original_cut_carriers
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin) :
    (M.section15TransOriginalRecords steps).map Prod.snd =
      (M.section15GrowthOriginalRecords st.remaining
        ((Classical.choose run.exists_actual_actions).filter
          fun op => decide (op.atoms ≠ ∅))).map Prod.snd := by
  rw [originalRecords_cuts]
  simp only [section15TransOriginalRecords, List.map_map, Function.comp_def]
  have atoms := (Classical.choose_spec run.exists_actual_actions).1
  calc
    (steps.filter fun entry => decide (entry.2 ≠ ∅)).map (fun entry => entry.2) =
        (steps.map Prod.snd).filter (fun C => decide (C ≠ ∅)) :=
      (List.filter_map (f := Prod.snd) (p := fun C : Finset M.Atom => decide (C ≠ ∅))
        (l := steps)).symm
    _ = ((Classical.choose run.exists_actual_actions).map ToyMainAction.atoms).filter
        (fun C => decide (C ≠ ∅)) := by rw [atoms]
    _ = _ := List.filter_map (f := ToyMainAction.atoms)
      (p := fun C : Finset M.Atom => decide (C ≠ ∅))
      (l := Classical.choose run.exists_actual_actions)

/-- Literal Sigma equality of the actual saved fixed molecule AND its
reader. The chosen actions are exactly those used in the central replay. -/
theorem Section15TransDnRun.original_endpoint_eq_replayReader
    (layers : LayerData M) (d : ℕ) (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (current : MoleculeData) (wf : current.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap current.incidence)
    (reader : M.Section15MaintrWeakReader layers d st.remaining current stateMap) :
    M.section15TraceFixedEndpoint layers d allC st.remaining
        (M.section15TransOriginalRecords steps) current wf stateMap reader =
      (M.toyCutMainActionsReaders allC st.remaining current wf stateMap
        (Classical.choose run.exists_actual_actions) M d reader.read).2 := by
  exact (M.section15TraceFixedEndpoint_eq_of_cuts layers d allC st.remaining _ _
    run.original_cut_carriers current wf stateMap reader).trans
    (M.section15TraceFixedEndpoint_eq_mainReaders layers d allC st.remaining
      (Classical.choose run.exists_actual_actions) current wf stateMap reader)

end
end Boltzmann.Molecule.RawIncidence
