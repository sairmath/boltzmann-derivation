module

public import Boltzmann.Estimates.Prop1217ActualMeasurableTallyChoice
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability

/-!
# Actual cut-tally selection on the original physical integration domain

Pull the native finite maximum classifier back through the proved actual
cut-state map. Its measurability follows by composition, and literal
state-data commutation transports maximality back to the original source
physical variables. The selected object is always an actual complete
tally with its original starting set and its own generated history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Concrete finite cutting classifier on the original source carrier. -/
noncomputable def q1217ActualOutputTallySplitting (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (seed : (generalCutOutputData data wf selection side).incidence.proposition1217Tally) :
    Splitting (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  let native := q1217ActualMaximumSplitting (generalCutOutputData data wf selection side).incidence
    (p1218_actual_output_splittingData data wf selection side D) seed
  { numCases := native.numCases
    subCase := fun state => native.subCase (q1217ActualOutputState data wf selection side d state) }

/-- Measurability is proved for the actual source-domain cutting code. -/
theorem q1217_actual_output_tally_splitting_measurable (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (seed : (generalCutOutputData data wf selection side).incidence.proposition1217Tally) :
    Measurable (q1217ActualOutputTallySplitting data wf selection side D seed).subCase :=
  (q1217_actual_maximum_splitting_measurable (generalCutOutputData data wf selection side).incidence
    (p1218_actual_output_splittingData data wf selection side D) seed).comp
      (q1217_actual_output_state_measurable data wf selection side d)

/-- A source-domain classifier cell fixes the actual complete tally,
and therefore fixes its literal cut sequence and generated history. -/
theorem q1217_actual_output_tally_constant_on_part (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (seed : (generalCutOutputData data wf selection side).incidence.proposition1217Tally)
    (first second : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (code : Fin (q1217ActualOutputTallySplitting data wf selection side D seed).numCases)
    (firstPart : (q1217ActualOutputTallySplitting data wf selection side D seed).Part code first)
    (secondPart : (q1217ActualOutputTallySplitting data wf selection side D seed).Part code second) :
    q1217ActualMaximumTally (generalCutOutputData data wf selection side).incidence
      (p1218_actual_output_splittingData data wf selection side D) seed
      (q1217ActualOutputState data wf selection side d first) =
    q1217ActualMaximumTally (generalCutOutputData data wf selection side).incidence
      (p1218_actual_output_splittingData data wf selection side D) seed
      (q1217ActualOutputState data wf selection side d second) := by
  unfold q1217ActualMaximumTally
  exact congrArg _ (firstPart.trans secondPart.symm)

/-- Every original-state source witness with the same starting set is
dominated by the selected actual tally, using the unchanged native data. -/
theorem q1217_actual_output_maximum_gain (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (seed : (generalCutOutputData data wf selection side).incidence.proposition1217Tally)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let native := (generalCutOutputData data wf selection side).incidence
    let base := p1218_actual_output_splittingData data wf selection side D
    let selected := q1217ActualMaximumTally native base seed (q1217ActualOutputState data wf selection side d state)
    let current := p1218_actual_output_splittingData data wf selection side (q1217PhysicalStateData D state)
    selected.start = seed.start ∧
      ∀ T : native.proposition1217Tally, T.start = seed.start →
        proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData current T)) T.fourCount ≤
          proposition1217Gain d
            (selected.goodCount (q1217_actual_tally_splittingData current selected)) selected.fourCount := by
  intro native base selected current
  have identical : current = q1217PhysicalStateData base (q1217ActualOutputState data wf selection side d state) :=
    q1217_actual_output_physical_state_data data wf selection side D state
  rw [identical]
  exact q1217_actual_maximum_tally_spec native base seed (q1217ActualOutputState data wf selection side d state)

end Boltzmann.HardSphere
