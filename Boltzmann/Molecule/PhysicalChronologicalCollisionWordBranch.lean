module

public import Boltzmann.Molecule.ActualCollisionWordChronologicalGate
public import Boltzmann.Molecule.AssociatedReductionChronologicalCollisionWord
public import Boltzmann.Molecule.PhysicalCollisionWordBranch

/-!
# Actual chronological collision branches in physical coordinates

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8/3.22,
Remark 3.24 and Appendix A, printed pages 27--28, 32--33 and 186--188.
The physical word branch is restricted by the ACTUAL chronological gate
pulled back through its SAME initial labeling/clock chart. Its inverse
and full physical coordinates are unchanged. Both exact domains are
measurable and restricted physical volume is preserved.

The genuine reduction supplies a bounded word in this gate at every
fixed query in its original closed window. Contact times at that query
are excluded, matching the existing incoming convention. This covers
actual certified reduction endpoints only, not arbitrary selected-flow
trajectories or a disjoint chronological partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The same physical word branch restricted by actual successive contact
times in its original clock interval, retaining all physical coordinates. -/
def definition73PhysicalChronologicalCollisionWordBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    PartialEquiv (Configuration d M.lineCount) (Configuration d M.lineCount) :=
  (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).restr
    {initial | definition73ActualCollisionWordChronologicalGate he word initialClock queryClock
      (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)}

/-- The exact physical source is the original chronological gate under
the genuine initial chart; ordinary word admissibility is derived from it. -/
theorem definition73PhysicalChronologicalCollisionWordBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73PhysicalChronologicalCollisionWordBranch
      (d := d) he labels initialClock queryClock word).source =
      {initial | definition73ActualCollisionWordChronologicalGate he word initialClock queryClock
        (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)} := by
  apply Set.inter_eq_right.mpr
  intro initial member
  exact definition73ActualCollisionWordChronologicalGate_subset_source
    he word initialClock queryClock member

/-- The exact physical target uses the SAME physical inverse and the
same initial gate, rather than an assumed globally invariant domain. -/
theorem definition73PhysicalChronologicalCollisionWordBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73PhysicalChronologicalCollisionWordBranch
      (d := d) he labels initialClock queryClock word).target =
      (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).target ∩
      (definition73PhysicalCollisionWordBranch he labels initialClock queryClock word).symm ⁻¹'
        {initial | definition73ActualCollisionWordChronologicalGate he word initialClock queryClock
          (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)} := rfl

/-- Both physical maps and both genuine chronological domains are measurable.
No image-measurability or selected-flow assumption is needed. -/
theorem definition73PhysicalChronologicalCollisionWordBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73PhysicalChronologicalCollisionWordBranch
      (d := d) he labels initialClock queryClock word
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have original := definition73PhysicalCollisionWordBranch_measurableData
    (d := d) he labels initialClock queryClock word
  have gate := (measurableSet_definition73ActualCollisionWordChronologicalGate
    (d := d) he word initialClock queryClock).preimage
      (definition73PhysicalLineClockMeasurableEquiv labels initialClock).measurable
  exact ⟨original.1, original.2.1, original.2.2.1.inter gate,
    original.2.2.2.inter (gate.preimage original.2.1)⟩

/-- Genuine physical volume is preserved after chronological restriction,
between precisely the actual restricted source and inverse-preimage target. -/
theorem measurePreserving_definition73PhysicalChronologicalCollisionWordBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73PhysicalChronologicalCollisionWordBranch
      (d := d) he labels initialClock queryClock word
    MeasurePreserving branch (volume.restrict branch.source)
      (volume.restrict branch.target) := by
  let branch := definition73PhysicalCollisionWordBranch
    (d := d) he labels initialClock queryClock word
  let gate : Set (Configuration d M.lineCount) :=
    {initial | definition73ActualCollisionWordChronologicalGate he word initialClock queryClock
      (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)}
  have gateMeasurable : MeasurableSet gate :=
    (measurableSet_definition73ActualCollisionWordChronologicalGate
      he word initialClock queryClock).preimage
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

namespace AssociatedTopologicalReduction

/-- Every actual normalized reduction has a bounded genuine CHRONOLOGICAL
physical branch at the fixed query, with its own original labels and clocks.
This does not assert that every gated word realizes the governing rule. -/
theorem physicalQuery_boundedChronologicalCollisionBranch
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      gamma 0 ∈ (definition73PhysicalChronologicalCollisionWordBranch r.epsilon_pos
        r.lineParticleEquiv r.realClockOrigin ((query : ℝ) + r.realClockOrigin) word).source ∧
      gamma query = definition73PhysicalChronologicalCollisionWordBranch r.epsilon_pos
        r.lineParticleEquiv r.realClockOrigin ((query : ℝ) + r.realClockOrigin) word (gamma 0) := by
  obtain ⟨word, bound, gate, output⟩ :=
    r.absoluteClock_physicalQuery_boundedChronologicalCollisionWord query queryIn
  refine ⟨word, bound, ?_, ?_⟩
  · rw [definition73PhysicalChronologicalCollisionWordBranch_source]
    exact gate
  · apply (definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin)).injective
    change _ = definition73PhysicalLineClockMeasurableEquiv
      r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin)
        ((definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((query : ℝ) + r.realClockOrigin)).symm _)
    rw [MeasurableEquiv.apply_symm_apply]
    exact output

end AssociatedTopologicalReduction

end

end Boltzmann.Molecule
