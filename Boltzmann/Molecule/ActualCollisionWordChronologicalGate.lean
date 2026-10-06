module

public import Boltzmann.Molecule.ActualCollisionWordBranch
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Jointly measurable actual chronological collision-word gates

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--187,
especially the fixed collision/time-order branches in (A.1)--(A.2).
The actual strict-past query convention is the one used by the existing
normalized associated-reduction frontier reader: events at the query
remain incoming, so the upper bound below is STRICT.

Each successive time is the existing actual strict-contact selector
evaluated on the CURRENT full line tuple. The current genuine branch
source is required before that time is used. The lower bound is weak,
retaining simultaneous events, and the empty word imposes no condition,
even when the supplied window endpoints are reversed.
No independent list of times, frozen normal, or assumed temporal ordering
is supplied. The recursive continuation replaces the lower bound by the
actual current contact time and updates precisely the actual active pair.

Joint measurability in BOTH real window endpoints and the full phase
tuple is proved before taking a fixed-window section. Thus the recursive
variable lower bound is not treated as a fixed measurable parameter.
The resulting restriction of the SAME word partial equivalence has its
literal inverse-preimage target and preserves restricted all-line volume.
These are chronological genuine-contact branches, not a proved partition
or cover of a selected governed flow; no governing compatibility,
trajectory uniqueness, or physical-flow measurability is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- Weakly ordered actual contact times in the fixed real interval
`[start, stop)`, evaluated successively on the actual updated all-line tuple. -/
def definition73ActualCollisionWordChronologicalGate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} →
      ℝ → ℝ → Definition73LinePhaseConfiguration d M → Prop
  | [], _, _, _ => True
  | pair :: word, start, stop, phases =>
      phases ∈ (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).source ∧
      start ≤ definition73ActualCollisionContactTime epsilon
        (phases pair.1.1, phases pair.1.2) ∧
      definition73ActualCollisionContactTime epsilon
        (phases pair.1.1, phases pair.1.2) < stop ∧
      definition73ActualCollisionWordChronologicalGate he word
        (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2))
        stop (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 phases)

/-- The full actual gate is jointly measurable in its two real endpoints
and the entire original phase tuple, including every complementary line. -/
theorem measurableSet_definition73ActualCollisionWordChronologicalGate_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d M |
      definition73ActualCollisionWordChronologicalGate he word state.1.1 state.1.2 state.2} := by
  induction word with
  | nil => exact MeasurableSet.univ
  | cons pair word ih =>
      let State := (ℝ × ℝ) × Definition73LinePhaseConfiguration d M
      let contactTime : State → ℝ := fun state =>
        definition73ActualCollisionContactTime epsilon (state.2 pair.1.1, state.2 pair.1.2)
      have timeMeasurable : Measurable contactTime :=
        (measurable_definition73ActualCollisionContactTime epsilon).comp
          (((measurable_pi_apply pair.1.1).comp measurable_snd).prodMk
            ((measurable_pi_apply pair.1.2).comp measurable_snd))
      have sourceMeasurable : MeasurableSet {state : State |
          state.2 ∈ (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).source} :=
        (measurableSet_definition73ActualCollisionBranch_source
          he pair.1.1 pair.1.2 pair.2).preimage measurable_snd
      have lowerMeasurable : MeasurableSet {state : State | state.1.1 ≤ contactTime state} :=
        measurableSet_le (measurable_fst.comp measurable_fst) timeMeasurable
      have upperMeasurable : MeasurableSet {state : State | contactTime state < state.1.2} :=
        measurableSet_lt timeMeasurable (measurable_snd.comp measurable_fst)
      have continuationMeasurable : Measurable (fun state : State =>
          ((contactTime state, state.1.2),
            definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 state.2)) :=
        (timeMeasurable.prodMk (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_definition73ActualCollisionBranch
            he pair.1.1 pair.1.2 pair.2).comp measurable_snd)
      exact sourceMeasurable.inter
        (lowerMeasurable.inter (upperMeasurable.inter (ih.preimage continuationMeasurable)))

/-- Every fixed real-window gate is a measurable section of the proved
JOINT gate; recursive contact-dependent lower bounds are already accounted for. -/
theorem measurableSet_definition73ActualCollisionWordChronologicalGate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    MeasurableSet {phases : Definition73LinePhaseConfiguration d M |
      definition73ActualCollisionWordChronologicalGate he word start stop phases} := by
  have sectionMeasurable : Measurable
      (fun phases : Definition73LinePhaseConfiguration d M => ((start, stop), phases)) :=
    measurable_const.prodMk measurable_id
  exact (measurableSet_definition73ActualCollisionWordChronologicalGate_joint he word).preimage
    sectionMeasurable

/-- Chronological admission retains every literal successive contact-domain
condition in the original word, not merely the temporal inequalities. -/
theorem definition73ActualCollisionWordChronologicalGate_subset_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    {phases : Definition73LinePhaseConfiguration d M |
      definition73ActualCollisionWordChronologicalGate he word start stop phases} ⊆
        (definition73ActualCollisionWordBranch he word).source := by
  induction word generalizing start with
  | nil => exact fun _ _ => Set.mem_univ _
  | cons pair word ih =>
      intro phases admitted
      change phases ∈ (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).source ∧
        definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 phases ∈
          (definition73ActualCollisionWordBranch he word).source
      exact ⟨admitted.1, ih _ admitted.2.2.2⟩

/-- The SAME actual word partial equivalence restricted by its literal
chronological gate. Its forward and inverse functions are unchanged. -/
def definition73ActualCollisionWordChronologicalBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    PartialEquiv (Definition73LinePhaseConfiguration d M)
      (Definition73LinePhaseConfiguration d M) :=
  (definition73ActualCollisionWordBranch he word).restr
    {phases | definition73ActualCollisionWordChronologicalGate he word start stop phases}

/-- The restricted source is precisely the proved gate, without an extra
independent source-admissibility premise. -/
theorem definition73ActualCollisionWordChronologicalBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    (definition73ActualCollisionWordChronologicalBranch (d := d) he word start stop).source =
      {phases | definition73ActualCollisionWordChronologicalGate he word start stop phases} := by
  exact Set.inter_eq_right.mpr
    (definition73ActualCollisionWordChronologicalGate_subset_source he word start stop)

/-- The exact target is the original word target intersected with the
inverse preimage of its genuine chronological gate. -/
theorem definition73ActualCollisionWordChronologicalBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    (definition73ActualCollisionWordChronologicalBranch (d := d) he word start stop).target =
      (definition73ActualCollisionWordBranch he word).target ∩
        (definition73ActualCollisionWordBranch he word).symm ⁻¹'
          {phases | definition73ActualCollisionWordChronologicalGate he word start stop phases} := rfl

/-- The actual chronological target is measurable by its literal inverse
preimage expression, without a separate image-measurability assumption. -/
theorem measurableSet_definition73ActualCollisionWordChronologicalBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    MeasurableSet (definition73ActualCollisionWordChronologicalBranch
      (d := d) he word start stop).target :=
  (definition73ActualCollisionWordBranch_measurableData he word).2.2.2.inter
    ((measurableSet_definition73ActualCollisionWordChronologicalGate he word start stop).preimage
      (definition73ActualCollisionWordBranch_measurableData he word).2.1)

/-- Restricting the actual word to its measurable chronological gate
preserves ordinary volume between the exact new source and target. -/
theorem measurePreserving_definition73ActualCollisionWordChronologicalBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    MeasurePreserving
      (definition73ActualCollisionWordChronologicalBranch (d := d) he word start stop)
      (volume.restrict (definition73ActualCollisionWordChronologicalBranch he word start stop).source)
      (volume.restrict (definition73ActualCollisionWordChronologicalBranch he word start stop).target) := by
  let branch := definition73ActualCollisionWordBranch (d := d) he word
  let gate : Set (Definition73LinePhaseConfiguration d M) :=
    {phases | definition73ActualCollisionWordChronologicalGate he word start stop phases}
  have gateMeasurable : MeasurableSet gate :=
    measurableSet_definition73ActualCollisionWordChronologicalGate he word start stop
  have inverseMeasurable : Measurable branch.symm :=
    (definition73ActualCollisionWordBranch_measurableData he word).2.1
  have forward := measurePreserving_definition73ActualCollisionWordBranch_restrict hd he word
  have restricted := forward.restrict_preimage (gateMeasurable.preimage inverseMeasurable)
  rw [Measure.restrict_restrict
      ((gateMeasurable.preimage inverseMeasurable).preimage forward.measurable),
    Measure.restrict_restrict (gateMeasurable.preimage inverseMeasurable)] at restricted
  have sourceEq : branch ⁻¹' (branch.symm ⁻¹' gate) ∩ branch.source = branch.source ∩ gate := by
    rw [Set.inter_comm, branch.source_inter_preimage_inv_preimage]
  rw [sourceEq] at restricted
  change MeasurePreserving branch (volume.restrict (branch.source ∩ gate))
    (volume.restrict (branch.target ∩ branch.symm ⁻¹' gate))
  simpa only [Set.inter_comm] using restricted

end

end Boltzmann.Molecule
