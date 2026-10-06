module

public import Boltzmann.Molecule.Cutting.Section15TransOriginalTraceIdentity
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryReaderIdentity

/-!
# Exact saved reader for repaired TRANSDN continuation

Source: Definition 15.5(1)--(4) and Definition 8.16. This module constructs
the structured reader on the SAME central replay's actual fixed remainder.
The final identity includes both the actual molecule and its reader.
No terminal tree or final native count is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem chosen_remaining
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin) :
    (Classical.choose run.exists_actual_actions).foldl
      (fun S op => S \ op.atoms) st.remaining = fin.remaining := by
  have fold := run.remaining_fold
  rw [← (Classical.choose_spec run.exists_actual_actions).1, List.foldl_map] at fold
  exact fold

def Section15TransDnRun.nativeReader
    {layers : LayerData M} {d : ℕ} (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    {current : MoleculeData} (wf : current.WellFormed)
    {stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap current.incidence}
    (reader : M.Section15MaintrWeakReader layers d st.remaining current stateMap) :
    let result := M.section15TransDn_actual_replay allC run current wf stateMap
    M.Section15MaintrWeakReader layers d fin.remaining result.remainder result.stateMap :=
  (reader.mainActions allC wf (Classical.choose run.exists_actual_actions)).transport
    (chosen_remaining run)
    (M.toyCutMainActions allC st.remaining current wf stateMap
      (Classical.choose run.exists_actual_actions))

theorem Section15TransDnRun.nativeReader_pair
    {layers : LayerData M} {d : ℕ} (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    {current : MoleculeData} (wf : current.WellFormed)
    {stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap current.incidence}
    (reader : M.Section15MaintrWeakReader layers d st.remaining current stateMap) :
    (⟨(M.section15TransDn_actual_replay allC run current wf stateMap).remainder,
      (run.nativeReader allC wf reader).read⟩ : ToyCutReadOutput M d) =
      (M.toyCutMainActionsReaders allC st.remaining current wf stateMap
        (Classical.choose run.exists_actual_actions) M d reader.read).2 := by
  unfold nativeReader section15TransDn_actual_replay
  dsimp only
  rw [Section15MaintrWeakReader.transport_pair]
  exact reader.mainActions_pair allC wf (Classical.choose run.exists_actual_actions)

theorem Section15TransDnRun.original_endpoint_eq_nativeReader
    {layers : LayerData M} {d : ℕ} (allC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    {current : MoleculeData} (wf : current.WellFormed)
    {stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap current.incidence}
    (reader : M.Section15MaintrWeakReader layers d st.remaining current stateMap) :
    M.section15TraceFixedEndpoint layers d allC st.remaining
        (M.section15TransOriginalRecords steps) current wf stateMap reader =
      ⟨(M.section15TransDn_actual_replay allC run current wf stateMap).remainder,
        (run.nativeReader allC wf reader).read⟩ :=
  (run.original_endpoint_eq_replayReader layers d allC current wf stateMap reader).trans
    (run.nativeReader_pair allC wf reader).symm

end
end Boltzmann.Molecule.RawIncidence
