module

public import Boltzmann.Molecule.ActualCollisionWordOpenGapGate
public import Boltzmann.HardSphere.ExtendedReductionOpenGapCollisionWord
public import Boltzmann.Molecule.PhysicalCollisionWordBranch

/-!
# Actual open-gap collision branches in original physical coordinates

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8/3.22 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 32, 35 and 186--188.
The SAME physical collision-word partial equivalence is restricted by the
new actual open-gap gate pulled back through its OWN initial label/clock
chart. No old chronological or physical branch definition is changed.
Every physical coordinate, the actual labeling and the two clocks remain
explicit. The exact source and inverse-preimage target are measurable and
the restricted map preserves ordinary full physical volume.

The source is also proved jointly measurable in BOTH clocks and the full
physical initial configuration. The variable initial chart is handled by
its literal free-transport formula before the joint gate is pulled back;
it is not treated as a fixed measurable parameter.

Every EXISTING normalized E-certificate and actual associated reduction
provide a bounded such branch at any original closed-window query. The
query remains incoming, and the underlying word has at most the ORIGINAL
atom count. This proves only actual-reduction coverage. The open-gap gate
does not characterize endpoint or grazing behavior, construct an E-flow,
prove branch disjointness, or make a selected physical flow measurable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The SAME physical word, restricted by the genuine open-gap gate in
its original initial chart. Both physical maps themselves are unchanged. -/
def definition73PhysicalOpenGapCollisionWordBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    PartialEquiv (Configuration d M.lineCount) (Configuration d M.lineCount) :=
  (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).restr
    {initial | definition73ActualCollisionWordOpenGapGate he word initialClock queryClock
      (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)}

/-- The exact source is the actual open-gap gate under the initial chart;
the ordinary word's source condition is already implied by this gate. -/
theorem definition73PhysicalOpenGapCollisionWordBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73PhysicalOpenGapCollisionWordBranch
      (d := d) he labels initialClock queryClock word).source =
      {initial | definition73ActualCollisionWordOpenGapGate he word initialClock queryClock
        (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)} := by
  apply Set.inter_eq_right.mpr
  intro initial member
  exact definition73ActualCollisionWordOpenGapGate_subset_source
    he word initialClock queryClock member

/-- The exact target retains the SAME physical inverse and the initial
gate, without any global inverse identity or invariant-domain premise. -/
theorem definition73PhysicalOpenGapCollisionWordBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73PhysicalOpenGapCollisionWordBranch
      (d := d) he labels initialClock queryClock word).target =
      (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target ∩
      (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).symm ⁻¹'
        {initial | definition73ActualCollisionWordOpenGapGate he word initialClock queryClock
          (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)} := rfl

/-- Both real clocks and EVERY original physical coordinate vary jointly.
The initial chart's variable clock is handled by its literal phase formula,
and then the existing jointly measurable actual gate is pulled back. -/
theorem measurableSet_definition73PhysicalOpenGapCollisionWordBranch_source_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Configuration d M.lineCount |
      state.2 ∈ (definition73PhysicalOpenGapCollisionWordBranch
        he labels state.1.1 state.1.2 word).source} := by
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
      (state.1, definition73PhysicalLineClockMeasurableEquiv
        labels state.1.1 state.2)) :=
    measurable_fst.prodMk chartMeasurable
  have pulled := (measurableSet_definition73ActualCollisionWordOpenGapGate_joint
    (M := M) (d := d) he word).preimage coordinatesMeasurable
  simpa only [definition73PhysicalOpenGapCollisionWordBranch_source,
    Set.mem_ofPred_eq, Set.preimage_ofPred_eq] using pulled

/-- At fixed clocks both physical maps and both exact open-gap domains
are measurable on the full configuration, with no selected-flow premise. -/
theorem definition73PhysicalOpenGapCollisionWordBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73PhysicalOpenGapCollisionWordBranch
      (d := d) he labels initialClock queryClock word
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have original := definition73PhysicalCollisionWordBranch_measurableData
    (d := d) he labels initialClock queryClock word
  have gate := (measurableSet_definition73ActualCollisionWordOpenGapGate
    (M := M) (d := d) he word initialClock queryClock).preimage
      (definition73PhysicalLineClockMeasurableEquiv labels initialClock).measurable
  exact ⟨original.1, original.2.1, original.2.2.1.inter gate,
    original.2.2.2.inter (gate.preimage original.2.1)⟩

/-- Restriction to the actual open-gap gate preserves full physical
volume between precisely the restricted source and inverse-preimage target. -/
theorem measurePreserving_definition73PhysicalOpenGapCollisionWordBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73PhysicalOpenGapCollisionWordBranch
      (d := d) he labels initialClock queryClock word
    MeasurePreserving branch (volume.restrict branch.source)
      (volume.restrict branch.target) := by
  let branch := definition73PhysicalCollisionWordBranch
    (d := d) he labels initialClock queryClock word
  let gate : Set (Configuration d M.lineCount) :=
    {initial | definition73ActualCollisionWordOpenGapGate he word initialClock queryClock
      (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)}
  have gateMeasurable : MeasurableSet gate :=
    (measurableSet_definition73ActualCollisionWordOpenGapGate
      (M := M) (d := d) he word initialClock queryClock).preimage
        (definition73PhysicalLineClockMeasurableEquiv labels initialClock).measurable
  have data := definition73PhysicalCollisionWordBranch_measurableData
    (d := d) he labels initialClock queryClock word
  have forward := measurePreserving_definition73PhysicalCollisionWordBranch_restrict
    hd he labels initialClock queryClock word
  have restricted := forward.restrict_preimage (gateMeasurable.preimage data.2.1)
  rw [Measure.restrict_restrict
      ((gateMeasurable.preimage data.2.1).preimage data.1),
    Measure.restrict_restrict (gateMeasurable.preimage data.2.1)] at restricted
  have sourceEq : branch ⁻¹' (branch.symm ⁻¹' gate) ∩ branch.source =
      branch.source ∩ gate := by
    rw [Set.inter_comm, branch.source_inter_preimage_inv_preimage]
  rw [sourceEq] at restricted
  change MeasurePreserving branch (volume.restrict (branch.source ∩ gate))
    (volume.restrict (branch.target ∩ branch.symm ⁻¹' gate))
  simpa only [Set.inter_comm] using restricted

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The SAME actual normalized E-reduction lies on a bounded genuine
physical open-gap branch at every original closed-window query. Positivity
comes from the reduction, and no phase or gate alignment is supplied. -/
theorem associatedReduction_physicalQuery_boundedOpenGapCollisionBranch
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {z0 : Configuration d data.incidence.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      certificate.trajectory 0 ∈ (definition73PhysicalOpenGapCollisionWordBranch r.epsilon_pos
        r.lineParticleEquiv r.realClockOrigin ((query : ℝ) + r.realClockOrigin) word).source ∧
      certificate.trajectory query = definition73PhysicalOpenGapCollisionWordBranch r.epsilon_pos
        r.lineParticleEquiv r.realClockOrigin ((query : ℝ) + r.realClockOrigin) word
          (certificate.trajectory 0) := by
  obtain ⟨word, bound, gate, output⟩ :=
    certificate.associatedReduction_physicalQuery_boundedOpenGapCollisionWord r query queryIn
  refine ⟨word, bound, ?_, ?_⟩
  · rw [definition73PhysicalOpenGapCollisionWordBranch_source]
    exact gate
  · apply (definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin)).injective
    change _ = definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin)
        ((definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin)).symm _)
    rw [MeasurableEquiv.apply_symm_apply]
    exact output

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
