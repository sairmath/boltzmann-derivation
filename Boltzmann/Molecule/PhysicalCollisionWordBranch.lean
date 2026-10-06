module

public import Boltzmann.Molecule.AssociatedReductionPhysicalQueryCollisionWord

/-!
# Genuine collision-word branches in physical initial and query coordinates

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24 and Appendix A, printed pages 27--28, 32--33 and 186--188.
The actual finite-word partial equivalence is conjugated by the SAME
original line labeling, with separate initial and query clocks.
Both clocks are explicit parameters; no cardinality-only relabeling
or fixed-clock substitution is made.

The exact physical source and target are preimages of the genuine word
domains. Both maps and domains are measurable, and full physical volume
restricted to those sets is preserved. Every actual normalized reduction
at a fixed physical query is covered by one such source-admissible word
of length at most the original atom count. This one-way coverage does
not assert that all words follow a chosen governing rule, have ordered
collision times, or form a disjoint chronological flow partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The actual word branch, in physical coordinates at two explicit clocks.
The same original line/particle bijection is retained at both ends. -/
def definition73PhysicalCollisionWordBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    PartialEquiv (Configuration d M.lineCount) (Configuration d M.lineCount) where
  toFun := fun initial =>
    (definition73PhysicalLineClockMeasurableEquiv labels queryClock).symm
      (definition73ActualCollisionWordBranch he word
        (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial))
  invFun := fun output =>
    (definition73PhysicalLineClockMeasurableEquiv labels initialClock).symm
      ((definition73ActualCollisionWordBranch he word).symm
        (definition73PhysicalLineClockMeasurableEquiv labels queryClock output))
  source := definition73PhysicalLineClockMeasurableEquiv labels initialClock ⁻¹'
    (definition73ActualCollisionWordBranch he word).source
  target := definition73PhysicalLineClockMeasurableEquiv labels queryClock ⁻¹'
    (definition73ActualCollisionWordBranch he word).target
  map_source' := by
    intro initial member
    simpa only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply] using
      (definition73ActualCollisionWordBranch he word).map_source member
  map_target' := by
    intro output member
    simpa only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply] using
      (definition73ActualCollisionWordBranch he word).map_target member
  left_inv' := by
    intro initial member
    simp only [MeasurableEquiv.apply_symm_apply,
      (definition73ActualCollisionWordBranch he word).left_inv member,
      MeasurableEquiv.symm_apply_apply]
  right_inv' := by
    intro output member
    simp only [MeasurableEquiv.apply_symm_apply,
      (definition73ActualCollisionWordBranch he word).right_inv member,
      MeasurableEquiv.symm_apply_apply]

/-- Literal physical source: the initial chart belongs to the word source. -/
theorem definition73PhysicalCollisionWordBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73PhysicalCollisionWordBranch (d := d)
      he labels initialClock queryClock word).source =
      definition73PhysicalLineClockMeasurableEquiv labels initialClock ⁻¹'
        (definition73ActualCollisionWordBranch he word).source := rfl

/-- Literal physical target: the query chart belongs to the word target. -/
theorem definition73PhysicalCollisionWordBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73PhysicalCollisionWordBranch (d := d)
      he labels initialClock queryClock word).target =
      definition73PhysicalLineClockMeasurableEquiv labels queryClock ⁻¹'
        (definition73ActualCollisionWordBranch he word).target := rfl

/-- Both physical maps and both exact domains are jointly measurable. -/
theorem definition73PhysicalCollisionWordBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73PhysicalCollisionWordBranch (d := d)
      he labels initialClock queryClock word
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have data := definition73ActualCollisionWordBranch_measurableData (d := d) he word
  exact ⟨(definition73PhysicalLineClockMeasurableEquiv labels queryClock).symm.measurable.comp
      (data.1.comp (definition73PhysicalLineClockMeasurableEquiv
        labels initialClock).measurable),
    (definition73PhysicalLineClockMeasurableEquiv labels initialClock).symm.measurable.comp
      (data.2.1.comp (definition73PhysicalLineClockMeasurableEquiv
        labels queryClock).measurable),
    data.2.2.1.preimage
      (definition73PhysicalLineClockMeasurableEquiv labels initialClock).measurable,
    data.2.2.2.preimage
      (definition73PhysicalLineClockMeasurableEquiv labels queryClock).measurable⟩

/-- Genuine physical volume is preserved between the exact physical domains.
Only the reference product volume is used; actual input data are not factored. -/
theorem measurePreserving_definition73PhysicalCollisionWordBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73PhysicalCollisionWordBranch (d := d)
      he labels initialClock queryClock word
    MeasurePreserving branch (volume.restrict branch.source)
      (volume.restrict branch.target) := by
  let initialChart := definition73PhysicalLineClockMeasurableEquiv (d := d)
    labels initialClock
  let queryChart := definition73PhysicalLineClockMeasurableEquiv (d := d)
    labels queryClock
  let branch := definition73ActualCollisionWordBranch (d := d) he word
  have measurableData := definition73ActualCollisionWordBranch_measurableData
    (d := d) he word
  have incoming := (measurePreserving_definition73PhysicalLineClockMeasurableEquiv
    (d := d) labels initialClock).restrict_preimage measurableData.2.2.1
  have outgoing := (measurePreserving_definition73PhysicalLineClockMeasurableEquiv_symm
    (d := d) labels queryClock).restrict_preimage
      (measurableData.2.2.2.preimage queryChart.measurable)
  have outgoing' : MeasurePreserving queryChart.symm
      (volume.restrict branch.target)
      (volume.restrict (queryChart ⁻¹' branch.target)) := by
    have inversePreimage : queryChart.symm ⁻¹' (queryChart ⁻¹' branch.target) =
        branch.target := by
      ext phases
      simp only [Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
    change MeasurePreserving queryChart.symm
      (volume.restrict (queryChart.symm ⁻¹' (queryChart ⁻¹' branch.target)))
      (volume.restrict (queryChart ⁻¹' branch.target)) at outgoing
    rw [inversePreimage] at outgoing
    exact outgoing
  exact outgoing'.comp
    ((measurePreserving_definition73ActualCollisionWordBranch_restrict hd he word).comp incoming)

namespace AssociatedTopologicalReduction

/-- A fixed actual physical endpoint lies on a source-admissible physical
word branch, with the actual labeling and clocks and the original atom bound.
No converse chronological or governing-rule assertion is made. -/
theorem physicalQuery_boundedCollisionBranch
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      gamma 0 ∈ (definition73PhysicalCollisionWordBranch r.epsilon_pos
        r.lineParticleEquiv r.realClockOrigin ((query : ℝ) + r.realClockOrigin) word).source ∧
      gamma query = definition73PhysicalCollisionWordBranch r.epsilon_pos
        r.lineParticleEquiv r.realClockOrigin ((query : ℝ) + r.realClockOrigin) word (gamma 0) := by
  obtain ⟨word, bound, member, output⟩ :=
    r.absoluteClock_physicalQuery_boundedCollisionWord query queryIn
  refine ⟨word, bound, member, ?_⟩
  apply (definition73PhysicalLineClockMeasurableEquiv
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
