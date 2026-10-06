module

public import Boltzmann.Estimates.Prop1217ActualOriginalSparseContextCounts
public import Boltzmann.Estimates.Prop1217ActualSparseFarSplitting

/-!
# Actual sparse classifiers retain the original physical readers

Physical evaluation overwrites only phase and clocks. It commutes with
the SAME actual deletion prefix and native cut, preserving epsilon,
original links/layers and history. The sparse and sparse/far classifiers
are unchanged by evaluating their base physical state: their scores
already read the tested state and the same fixed metadata. These exact
identities permit a fixed partition on the original pre-O domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- Evaluating a new physical state retains the original fixed metadata. -/
theorem q1217_physical_state_data_overwrite {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (first second : Definition73AllEdgeRealAssociatedVariables d M) :
    q1217PhysicalStateData (q1217PhysicalStateData D first) second =
      q1217PhysicalStateData D second := rfl

/-- Physical evaluation commutes with the original actual prefix. -/
theorem q1217_actual_prefix_physical_state_data {source target : MoleculeData}
    (trace : ODeletionPrefix source target) {d : ℕ} (D : source.incidence.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    q1218_actual_prefix_splittingData trace (q1217PhysicalStateData D state) =
      q1217PhysicalStateData (q1218_actual_prefix_splittingData trace D)
        (trace.stateTransport state) := rfl

/-- The sparse partition depends on original metadata and tested states,
not on the redundant physical fields of its fixed base reader. -/
theorem q1217_actual_sparse_splitting_physical_data {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    q1217ActualSparseWitnessSplitting (q1217PhysicalStateData D state) T k =
      q1217ActualSparseWitnessSplitting D T k := rfl

/-- The SAME decoded witness choice is retained at every tested state. -/
theorem q1217_actual_sparse_choice_physical_data {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (k : ℕ)
    (first tested : Definition73AllEdgeRealAssociatedVariables d M) :
    q1217ActualSparseWitnessChoice (q1217PhysicalStateData D first) T k tested =
      q1217ActualSparseWitnessChoice D T k tested := rfl

/-- The actual joint sparse/far partition also retains its fixed code
family and every original-state cell under base physical evaluation. -/
theorem q1217_actual_sparse_far_splitting_physical_data (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) (k : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
    q1217ActualSparseFarSplitting M lowest A candidate (q1217PhysicalStateData D state) T k =
      q1217ActualSparseFarSplitting M lowest A candidate D T k := rfl

/-- Both actual operations read the SAME original state without changing
any link, layer or actual history field. -/
theorem q1217_actual_prefix_output_physical_state_data {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (A : Finset target.incidence.Atom) (side : Bool)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    p1218_actual_output_splittingData target trace.target_wellFormed A side
      (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData D state)) =
      q1217PhysicalStateData (p1218_actual_output_splittingData target trace.target_wellFormed A side
        (q1218_actual_prefix_splittingData trace D))
        (q1217ActualOutputState target trace.target_wellFormed A side d (trace.stateTransport state)) := rfl

end Boltzmann.HardSphere
