module

public import Boltzmann.Molecule.Section15CausalWordGate
public import Boltzmann.Molecule.PhysicalCollisionWordBranch

/-!
# Causal finite-word branches on the original physical configuration space

Source: arXiv:2408.07818v3, (3.4), Definitions 3.15 and 4.3 and
Appendix A, printed pages 29--30, 35 and 187--188. The unchanged physical
collision-word partial equivalence is restricted by the proved causal
cap-qualified gate in its own original initial chart. Both clocks,
original particle labels and every physical coordinate remain explicit.
Neither map is changed, and no scalar error function replaces a flow.

The exact source, target, joint source measurability and forward
restricted-volume law are proved. These facts alone do not assert that
the branches cover a selected flow or form a disjoint partition. Actual
source coverage, endpoint rigidity and the physical (3.20) error majorant
remain independent obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Boltzmann.HardSphere

noncomputable section

/-- Restrict the SAME physical word by its causal gate, with all original
phase coordinates read through its own actual initial chart. -/
def section15CausalPhysicalWordBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    PartialEquiv (Configuration d M.lineCount) (Configuration d M.lineCount) :=
  (definition73PhysicalCollisionWordBranch he labels start stop word).restr
    {initial | section15CausalWordGate he reading Lambda Gamma word past start stop
      (definition73PhysicalLineClockMeasurableEquiv labels start initial)}

/-- The exact physical source is the causal gate, since that gate already
implies the original collision-word source. -/
theorem section15CausalPhysicalWordBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (section15CausalPhysicalWordBranch (d := d) he reading Lambda Gamma
      labels start stop word past).source =
      {initial | section15CausalWordGate he reading Lambda Gamma word past start stop
        (definition73PhysicalLineClockMeasurableEquiv labels start initial)} := by
  apply Set.inter_eq_right.mpr
  intro initial admitted
  exact section15CausalWordGate_subset_source he reading Lambda Gamma word past start stop admitted

/-- The exact target keeps the original inverse and the actual source
gate; it is not asserted to equal the original source or all configurations. -/
theorem section15CausalPhysicalWordBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (section15CausalPhysicalWordBranch (d := d) he reading Lambda Gamma
      labels start stop word past).target =
      (definition73PhysicalCollisionWordBranch he labels start stop word).target ∩
        (definition73PhysicalCollisionWordBranch he labels start stop word).symm ⁻¹'
          {initial | section15CausalWordGate he reading Lambda Gamma word past start stop
            (definition73PhysicalLineClockMeasurableEquiv labels start initial)} := rfl

/-- The restriction changes no actual physical forward value. -/
theorem section15CausalPhysicalWordBranch_apply
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (initial : Configuration d M.lineCount) :
    section15CausalPhysicalWordBranch he reading Lambda Gamma labels start stop word past initial =
      definition73PhysicalCollisionWordBranch he labels start stop word initial := rfl

/-- Source measurability with BOTH clocks and every original physical
coordinate varying, including the genuinely variable initial free chart. -/
theorem measurableSet_section15CausalPhysicalWordBranch_source_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (labels : NormalizedLineLabeling M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Configuration d M.lineCount |
      state.2 ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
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
  have pulled := (measurableSet_section15CausalWordGate_joint
    (M := M) (d := d) he reading Lambda Gamma word past).preimage coordinatesMeasurable
  simpa only [section15CausalPhysicalWordBranch_source, Set.mem_ofPred_eq,
    Set.preimage_ofPred_eq] using pulled

/-- Both original maps and both exact restricted domains are measurable. -/
theorem section15CausalPhysicalWordBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := section15CausalPhysicalWordBranch (d := d) he reading Lambda Gamma
      labels start stop word past
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have original := definition73PhysicalCollisionWordBranch_measurableData
    (d := d) he labels start stop word
  have gate := (measurableSet_section15CausalWordGate
    (M := M) (d := d) he reading Lambda Gamma word past start stop).preimage
      (definition73PhysicalLineClockMeasurableEquiv labels start).measurable
  exact ⟨original.1, original.2.1, original.2.2.1.inter gate,
    original.2.2.2.inter (gate.preimage original.2.1)⟩

/-- Genuine forward restricted-volume law on the unchanged physical
configuration carrier, obtained by restricting its already proved word law. -/
theorem measurePreserving_section15CausalPhysicalWordBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (labels : NormalizedLineLabeling M) (start stop : ℝ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := section15CausalPhysicalWordBranch (d := d) he reading Lambda Gamma
      labels start stop word past
    MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) := by
  let branch := definition73PhysicalCollisionWordBranch (d := d) he labels start stop word
  let gate : Set (Configuration d M.lineCount) :=
    {initial | section15CausalWordGate he reading Lambda Gamma word past start stop
      (definition73PhysicalLineClockMeasurableEquiv labels start initial)}
  have gateMeasurable : MeasurableSet gate :=
    (measurableSet_section15CausalWordGate he reading Lambda Gamma word past start stop).preimage
      (definition73PhysicalLineClockMeasurableEquiv labels start).measurable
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

end

end Boltzmann.Molecule
