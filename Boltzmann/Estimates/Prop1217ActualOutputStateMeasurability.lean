module

public import Boltzmann.Estimates.Prop1217ActualGoodEventMeasurability
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData
public import Boltzmann.Molecule.Definition812GeneralCutPhaseEmbedding

/-!
# Pull actual cut-output states back to the original physical carrier

Use the existing general-cut phase reader and literal retained atom
clocks. The resulting physical map is measurable. Evaluating original
splitting data and then cutting agrees exactly with first reading this
output state and then evaluating native data, including all fixed link,
layer and history metadata.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents OvSegment.GeneralCutPhaseReader OvSegment.GeneralCutPhaseEmbedding

/-- Literal original phases and retained clocks on the actual output. -/
noncomputable def q1217ActualOutputState (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf selection side).incidence :=
  (p1218_actual_output_phase_reader data wf selection side d state.1,
    fun atom => state.2 (generalCutOutputAtomEquiv data wf selection side atom).val)

/-- Measurability follows from the original cut phase map and finite
coordinate projections, not an assumed output-state certificate. -/
theorem q1217_actual_output_state_measurable (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (d : ℕ) :
    Measurable (q1217ActualOutputState data wf selection side d) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro edge
    exact (measurable_pi_apply (generalCutOutputEdgeEquiv data wf selection side edge).val).comp
      ((measurable_generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d).comp measurable_fst)
  · apply measurable_pi_lambda
    intro atom
    exact (measurable_pi_apply (generalCutOutputAtomEquiv data wf selection side atom).val).comp measurable_snd

/-- Actual cutting and literal physical-state evaluation commute
exactly; all metadata are those of the original actual output. -/
theorem q1217_actual_output_physical_state_data (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    p1218_actual_output_splittingData data wf selection side (q1217PhysicalStateData D state) =
      q1217PhysicalStateData (p1218_actual_output_splittingData data wf selection side D)
        (q1217ActualOutputState data wf selection side d state) := rfl

/-- At the original source state the measurable map reads exactly the
phase and clock fields of the existing native splitting data. -/
theorem q1217_actual_output_state_self (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d) :
    q1217ActualOutputState data wf selection side d ((fun e => (D.x e, D.v e)), D.t) =
      ((fun e => ((p1218_actual_output_splittingData data wf selection side D).x e,
        (p1218_actual_output_splittingData data wf selection side D).v e)),
        (p1218_actual_output_splittingData data wf selection side D).t) := rfl

end Boltzmann.HardSphere
