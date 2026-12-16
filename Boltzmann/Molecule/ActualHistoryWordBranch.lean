module

public import Boltzmann.Molecule.ActualHistoryWordFilter

/-!
# Restrict the existing collision word by a measurable history filter

The forward map, inverse map, original phases, contact clocks and volume
normalization are unchanged. The source is exactly the combined gate and
the target is the original target intersected with its inverse gate reader.
The original restricted-volume theorem supplies the new restricted law;
no independent measure or dynamics hypothesis is introduced.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Set
noncomputable section

private theorem gateMeasurable
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (enabled : Definition73HistoryWordRule M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    MeasurableSet {phases : Definition73LinePhaseConfiguration d M |
      definition73HistoryWordGate positive enabled word past start stop phases} := by
  have coordinates : Measurable (fun phases : Definition73LinePhaseConfiguration d M =>
      ((start, stop), phases)) := measurable_const.prodMk measurable_id
  exact (measurableSet_definition73HistoryWordGate_joint positive enabled word past).preimage coordinates

/-- The original partial equivalence with only its domains restricted. -/
def definition73HistoryWordBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (enabled : Definition73HistoryWordRule M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    PartialEquiv (Definition73LinePhaseConfiguration d M) (Definition73LinePhaseConfiguration d M) :=
  (definition73ActualCollisionWordBranch positive word).restr
    {phases | definition73HistoryWordGate positive enabled word past start stop phases}

/-- The combined filter already supplies every original word-source test. -/
theorem definition73HistoryWordBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (enabled : Definition73HistoryWordRule M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    (definition73HistoryWordBranch (d := d) positive enabled word past start stop).source =
      {phases | definition73HistoryWordGate positive enabled word past start stop phases} := by
  apply Set.inter_eq_right.mpr
  intro phases admitted
  exact definition73ActualCollisionWordChronologicalGate_subset_source
    positive word start stop admitted.1

/-- Both SAME maps and both exact restricted domains are measurable. -/
theorem definition73HistoryWordBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (enabled : Definition73HistoryWordRule M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    let branch := definition73HistoryWordBranch (d := d) positive enabled word past start stop
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have original := definition73ActualCollisionWordBranch_measurableData (d := d) positive word
  have gate := gateMeasurable (d := d) positive enabled word past start stop
  exact ⟨original.1, original.2.1, original.2.2.1.inter gate,
    original.2.2.2.inter (gate.preimage original.2.1)⟩

/-- The existing actual word's volume law survives precisely this new
measurable restriction, with all original phase coordinates retained. -/
theorem measurePreserving_definition73HistoryWordBranch_restrict
    {M : RawIncidence} {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (enabled : Definition73HistoryWordRule M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    let branch := definition73HistoryWordBranch (d := d) positive enabled word past start stop
    MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) := by
  let branch := definition73ActualCollisionWordBranch (d := d) positive word
  let gate : Set (Definition73LinePhaseConfiguration d M) :=
    {phases | definition73HistoryWordGate positive enabled word past start stop phases}
  have measurableGate : MeasurableSet gate := gateMeasurable positive enabled word past start stop
  have original := definition73ActualCollisionWordBranch_measurableData (d := d) positive word
  have forward := measurePreserving_definition73ActualCollisionWordBranch_restrict dimension positive word
  have restricted := forward.restrict_preimage (measurableGate.preimage original.2.1)
  rw [Measure.restrict_restrict ((measurableGate.preimage original.2.1).preimage original.1),
    Measure.restrict_restrict (measurableGate.preimage original.2.1)] at restricted
  have sourceEq : branch ⁻¹' (branch.symm ⁻¹' gate) ∩ branch.source = branch.source ∩ gate := by
    rw [Set.inter_comm, branch.source_inter_preimage_inv_preimage]
  rw [sourceEq] at restricted
  change MeasurePreserving branch (volume.restrict (branch.source ∩ gate))
    (volume.restrict (branch.target ∩ branch.symm ⁻¹' gate))
  simpa only [Set.inter_comm] using restricted

end
end Boltzmann.Molecule
