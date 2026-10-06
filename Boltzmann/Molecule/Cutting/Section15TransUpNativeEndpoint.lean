module

public import Boltzmann.Molecule.Cutting.Section15TransUpNativeOriginal
public import Boltzmann.Molecule.Cutting.Section15TraceFixedEndpoint
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryReaderIdentity

/-!
# Exact original-data saved reader of TRANSUP

Source: Definition 15.5 and Definition 8.16. The chosen actions are the
ones used by the existing unreversed actual replay. Their nonempty cut
carriers agree with the extracted original records, hence both the saved
molecule and its common-source reader are identical. Control reversal
does not reverse layers, phases, support or the associated trajectory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem chosen_remaining
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin) :
    (Classical.choose (section15TransUpRun_exists_original_actions run)).foldl
      (fun S op => S \ op.atoms) st.remaining = fin.remaining := by
  have fold := run.remaining_fold
  rw [← (Classical.choose_spec (section15TransUpRun_exists_original_actions run)).1,
    List.foldl_map] at fold
  exact fold

private theorem originalRecords_cuts (S : Finset M.Atom) (ops : List (ToyMainAction M)) :
    (M.section15GrowthOriginalRecords S ops).map Prod.snd = ops.map ToyMainAction.atoms := by
  induction ops generalizing S with
  | nil => rfl
  | cons op rest ih => simp only [section15GrowthOriginalRecords, List.map_cons, ih]

private theorem original_cut_carriers
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin) :
    (M.toyReverse.section15TransOriginalRecords steps).map Prod.snd =
      (M.section15GrowthOriginalRecords st.remaining
        ((Classical.choose (section15TransUpRun_exists_original_actions run)).filter
          fun op => decide (op.atoms ≠ ∅))).map Prod.snd := by
  rw [originalRecords_cuts]
  simp only [section15TransOriginalRecords, List.map_map, Function.comp_def]
  have atoms := (Classical.choose_spec (section15TransUpRun_exists_original_actions run)).1
  calc
    (steps.filter fun entry => decide (entry.2 ≠ ∅)).map (fun entry => entry.2) =
        (steps.map Prod.snd).filter (fun C => decide (C ≠ ∅)) :=
      (List.filter_map (f := Prod.snd) (p := fun C : Finset M.Atom => decide (C ≠ ∅))
        (l := steps)).symm
    _ = ((Classical.choose (section15TransUpRun_exists_original_actions run)).map ToyMainAction.atoms).filter
        (fun C => decide (C ≠ ∅)) := by rw [atoms]
    _ = _ := List.filter_map (f := ToyMainAction.atoms)
      (p := fun C : Finset M.Atom => decide (C ≠ ∅))
      (l := Classical.choose (section15TransUpRun_exists_original_actions run))

def section15TransUp_nativeReader (M : RawIncidence)
    {layers : LayerData M} {d : ℕ} (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    {current : MoleculeData} (wf : current.WellFormed)
    {stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap current.incidence}
    (reader : M.Section15MaintrWeakReader layers d st.remaining current stateMap) :
    let result := M.section15TransUp_actual_replay allC run current wf stateMap
    M.Section15MaintrWeakReader layers d fin.remaining result.remainder result.stateMap :=
  Section15MaintrWeakReader.transport (M := M)
    (chosen_remaining (M := M) run)
    (M.toyCutMainActions allC st.remaining current wf stateMap
      (Classical.choose (section15TransUpRun_exists_original_actions run)))
    (reader.mainActions allC wf (Classical.choose (section15TransUpRun_exists_original_actions run)))

theorem section15TransUp_nativeReader_pair (M : RawIncidence)
    {layers : LayerData M} {d : ℕ} (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    {current : MoleculeData} (wf : current.WellFormed)
    {stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap current.incidence}
    (reader : M.Section15MaintrWeakReader layers d st.remaining current stateMap) :
    (⟨(M.section15TransUp_actual_replay allC run current wf stateMap).remainder,
      (M.section15TransUp_nativeReader allC run wf reader).read⟩ : ToyCutReadOutput M d) =
      (M.toyCutMainActionsReaders allC st.remaining current wf stateMap
        (Classical.choose (section15TransUpRun_exists_original_actions run)) M d reader.read).2 := by
  unfold section15TransUp_nativeReader section15TransUp_actual_replay
  dsimp only
  rw [Section15MaintrWeakReader.transport_pair]
  exact reader.mainActions_pair allC wf (Classical.choose (section15TransUpRun_exists_original_actions run))

theorem section15TransUp_original_endpoint_eq_nativeReader (M : RawIncidence)
    {layers : LayerData M} {d : ℕ} (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.toyReverse.Section15TransDnRun A Q st steps fin)
    {current : MoleculeData} (wf : current.WellFormed)
    {stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap current.incidence}
    (reader : M.Section15MaintrWeakReader layers d st.remaining current stateMap) :
    M.section15TraceFixedEndpoint layers d allC st.remaining
        (M.toyReverse.section15TransOriginalRecords steps) current wf stateMap reader =
      ⟨(M.section15TransUp_actual_replay allC run current wf stateMap).remainder,
        (M.section15TransUp_nativeReader allC run wf reader).read⟩ := by
  have endpoint := (M.section15TraceFixedEndpoint_eq_of_cuts layers d allC st.remaining _ _
    (original_cut_carriers run) current wf stateMap reader).trans
    (M.section15TraceFixedEndpoint_eq_mainReaders layers d allC st.remaining
      (Classical.choose (section15TransUpRun_exists_original_actions run)) current wf stateMap reader)
  exact endpoint.trans (M.section15TransUp_nativeReader_pair allC run wf reader).symm

end
end Boltzmann.Molecule.RawIncidence
