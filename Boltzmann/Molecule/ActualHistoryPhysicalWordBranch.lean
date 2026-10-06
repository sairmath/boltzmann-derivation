module

public import Boltzmann.Molecule.ActualHistoryWordBranch
public import Boltzmann.Molecule.PhysicalOpenGapWordChoice

/-!
# History-filter branches in the original physical configuration coordinates

Restrict the existing physical collision-word partial equivalence by the
proved history gate in its original initial chart. Both clocks, every phase
coordinate and the original label equivalence remain explicit. Exact source,
target, joint source measurability and restricted-volume law follow from
existing chronology, charts and physical word laws. The physical maps are
unchanged; only their history-dependent domains are restricted.

The joint map theorem reuses the existing physical word's forward map,
which is independent of its restriction. No all-pair open-gap source or
causal cap rule is substituted for the supplied history rule.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Set Boltzmann.HardSphere
noncomputable section

/-- Restrict the SAME physical word by its history gate, with all original
phase coordinates read through its own actual initial chart. -/
def definition73HistoryPhysicalWordBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    PartialEquiv (Configuration d M.lineCount) (Configuration d M.lineCount) :=
  (definition73PhysicalCollisionWordBranch he labels start stop word).restr
    {initial | definition73HistoryWordGate he rule word past start stop
      (definition73PhysicalLineClockMeasurableEquiv labels start initial)}

/-- The exact physical source is the history gate, since that gate already
implies the original collision-word source. -/
theorem definition73HistoryPhysicalWordBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73HistoryPhysicalWordBranch (d := d) he rule
      labels start stop word past).source =
      {initial | definition73HistoryWordGate he rule word past start stop
        (definition73PhysicalLineClockMeasurableEquiv labels start initial)} := by
  apply Set.inter_eq_right.mpr
  intro initial admitted
  exact definition73ActualCollisionWordChronologicalGate_subset_source he word start stop admitted.1

/-- The exact target keeps the original inverse and the actual source
gate; it is not asserted to equal the original source or all configurations. -/
theorem definition73HistoryPhysicalWordBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73HistoryPhysicalWordBranch (d := d) he rule
      labels start stop word past).target =
      (definition73PhysicalCollisionWordBranch he labels start stop word).target ∩
        (definition73PhysicalCollisionWordBranch he labels start stop word).symm ⁻¹'
          {initial | definition73HistoryWordGate he rule word past start stop
            (definition73PhysicalLineClockMeasurableEquiv labels start initial)} := rfl

/-- The restriction changes no actual physical forward value. -/
theorem definition73HistoryPhysicalWordBranch_apply
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (initial : Configuration d M.lineCount) :
    definition73HistoryPhysicalWordBranch he rule labels start stop word past initial =
      definition73PhysicalCollisionWordBranch he labels start stop word initial := rfl

/-- Source measurability with BOTH clocks and every original physical
coordinate varying, including the genuinely variable initial free chart. -/
theorem measurableSet_definition73HistoryPhysicalWordBranch_source_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (labels : NormalizedLineLabeling M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Configuration d M.lineCount |
      state.2 ∈ (definition73HistoryPhysicalWordBranch he rule
        labels state.1.1 state.1.2 word past).source} := by
  let State := (ℝ × ℝ) × Configuration d M.lineCount
  have chartMeasurable : Measurable (fun state : State =>
      definition73PhysicalLineClockMeasurableEquiv labels state.1.1 state.2) := by
    apply Measurable.of_eval
    intro line
    have particle : Measurable (fun state : State => state.2 (labels line)) :=
      (measurable_pi_apply (labels line)).comp measurable_snd
    have clock : Measurable (fun state : State => -state.1.1) :=
      (measurable_fst.comp measurable_fst).neg
    change Measurable (fun state : State =>
      ((state.2 (labels line)).1 + (-state.1.1) • (state.2 (labels line)).2,
        (state.2 (labels line)).2))
    exact (particle.fst.add (clock.smul particle.snd)).prodMk particle.snd
  have coordinatesMeasurable : Measurable (fun state : State =>
      (state.1, definition73PhysicalLineClockMeasurableEquiv labels state.1.1 state.2)) :=
    measurable_fst.prodMk chartMeasurable
  have pulled := (measurableSet_definition73HistoryWordGate_joint
    (M := M) (d := d) he rule word past).preimage coordinatesMeasurable
  simpa only [definition73HistoryPhysicalWordBranch_source, Set.mem_ofPred_eq,
    Set.preimage_ofPred_eq] using pulled

/-- Both original maps and both exact restricted domains are measurable. -/
theorem definition73HistoryPhysicalWordBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73HistoryPhysicalWordBranch (d := d) he rule
      labels start stop word past
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have original := definition73PhysicalCollisionWordBranch_measurableData
    (d := d) he labels start stop word
  have gate := (measurableSet_definition73HistoryWordGate_joint
    (M := M) (d := d) he rule word past).preimage
      ((show Measurable (fun _ : Configuration d M.lineCount => (start, stop)) from
        measurable_const).prodMk (definition73PhysicalLineClockMeasurableEquiv labels start).measurable)
  exact ⟨original.1, original.2.1, original.2.2.1.inter gate,
    original.2.2.2.inter (gate.preimage original.2.1)⟩

/-- Genuine forward restricted-volume law on the unchanged physical
configuration carrier, obtained by restricting its already proved word law. -/
theorem measurePreserving_definition73HistoryPhysicalWordBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73HistoryPhysicalWordBranch (d := d) he rule
      labels start stop word past
    MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) := by
  let branch := definition73PhysicalCollisionWordBranch (d := d) he labels start stop word
  let gate : Set (Configuration d M.lineCount) :=
    {initial | definition73HistoryWordGate he rule word past start stop
      (definition73PhysicalLineClockMeasurableEquiv labels start initial)}
  have gateMeasurable : MeasurableSet gate :=
    (measurableSet_definition73HistoryWordGate_joint he rule word past).preimage
      ((show Measurable (fun _ : Configuration d M.lineCount => (start, stop)) from
        measurable_const).prodMk (definition73PhysicalLineClockMeasurableEquiv labels start).measurable)
  have original := definition73PhysicalCollisionWordBranch_measurableData (d := d) he labels start stop word
  have forward := measurePreserving_definition73PhysicalCollisionWordBranch_restrict
    hd he labels start stop word
  have restricted := forward.restrict_preimage (gateMeasurable.preimage original.2.1)
  rw [Measure.restrict_restrict ((gateMeasurable.preimage original.2.1).preimage original.1),
    Measure.restrict_restrict (gateMeasurable.preimage original.2.1)] at restricted
  have sourceEq : branch ⁻¹' (branch.symm ⁻¹' gate) ∩ branch.source = branch.source ∩ gate := by
    rw [Set.inter_comm, branch.source_inter_preimage_inv_preimage]
  rw [sourceEq] at restricted
  change MeasurePreserving branch (volume.restrict (branch.source ∩ gate))
    (volume.restrict (branch.target ∩ branch.symm ⁻¹' gate))
  simpa only [Set.inter_comm] using restricted

/-- The unchanged physical map has the already proved joint measurability
in both clocks and the whole physical input; no all-pair source is used. -/
theorem measurable_definition73HistoryPhysicalWordBranch_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M) (labels : NormalizedLineLabeling M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    Measurable (fun state : (ℝ × ℝ) × Configuration d M.lineCount =>
      definition73HistoryPhysicalWordBranch he rule labels state.1.1 state.1.2 word past state.2) :=
  measurable_definition73PhysicalOpenGapCollisionWordBranch_joint he labels word

end

end Boltzmann.Molecule
