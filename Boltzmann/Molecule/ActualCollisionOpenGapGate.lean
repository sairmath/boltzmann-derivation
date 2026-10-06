module

public import Boltzmann.Molecule.ActualCollisionContactSelector
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# A jointly measurable open-gap exclusion for actual strict contacts

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
On the ORIGINAL all-line phase tuple, the gate excludes the genuine
state-dependent strict-contact time of EVERY distinct original line pair
from the open real interval `(start, stop)`. A selector value is tested
only on its actual strict incoming contact domain; its off-domain zero
extension has no physical meaning and contributes no condition.

The equivalence with exclusion of every actual strict affine radius
contact uses the existing selector equality and specification, without
positivity, a supplied time, or measurable-selection assumptions. Joint
measurability in both endpoints and the complete phase tuple follows
from the finite original line carrier and the proved genuine contact
domain/time measurability. Both boundaries stay OPEN, including empty
or reversed gaps. Grazing contacts are not excluded by this strict gate.

This is a necessary measurable contact-exclusion condition, not a complete
E-governing rule, a trajectory realization, a branch partition, or a claim
that chronological words already describe all selected physical dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- No actual STRICT incoming contact time of a distinct original line
pair lies inside the OPEN real gap. Off-domain selector values are ignored. -/
def definition73ActualCollisionOpenGapGate
    {M : RawIncidence} {d : ℕ} (epsilon start stop : ℝ)
    (phases : Definition73LinePhaseConfiguration d M) : Prop :=
  ∀ first second : M.Line, first ≠ second →
    (phases first, phases second) ∈ definition73StrictIncomingContactDomain epsilon →
      ¬ (start < definition73ActualCollisionContactTime epsilon (phases first, phases second) ∧
        definition73ActualCollisionContactTime epsilon (phases first, phases second) < stop)

/-- Exact equivalence with exclusion at EVERY real time in the open gap.
The actual selector equals each genuine contact witness, and on its
literal domain it supplies such a witness. No positivity is required. -/
theorem definition73ActualCollisionOpenGapGate_iff_no_strictContact
    {M : RawIncidence} {d : ℕ} (epsilon start stop : ℝ)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionOpenGapGate epsilon start stop phases ↔
      ∀ (first second : M.Line), first ≠ second → ∀ time : ℝ,
        start < time → time < stop →
          ¬ (time ∈ definition73IncomingTimes
              ((phases first).1 - (phases second).1)
              ((phases first).2 - (phases second).2) ∧
            ‖(phases first).1 - (phases second).1 +
              time • ((phases first).2 - (phases second).2)‖ = epsilon) := by
  constructor
  · intro gate first second different time lower upper contact
    have member : (phases first, phases second) ∈
        definition73StrictIncomingContactDomain epsilon := ⟨time, contact.1, contact.2⟩
    have selected := definition73ActualCollisionContactTime_eq_of_contact epsilon
      (phases first, phases second) contact.1 contact.2
    apply gate first second different member
    rw [selected]
    exact ⟨lower, upper⟩
  · intro noContact first second different member inside
    exact noContact first second different
      (definition73ActualCollisionContactTime epsilon (phases first, phases second))
      inside.1 inside.2 (definition73ActualCollisionContactTime_spec epsilon
        (z := (phases first, phases second)) member)

/-- The literal gate is jointly measurable in BOTH real endpoints and
EVERY original phase coordinate. Only the finite original line-pair family
is intersected; no uncountable intersection over times is used. -/
theorem measurableSet_definition73ActualCollisionOpenGapGate_joint
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d M |
      definition73ActualCollisionOpenGapGate epsilon state.1.1 state.1.2 state.2} := by
  let State := (ℝ × ℝ) × Definition73LinePhaseConfiguration d M
  unfold definition73ActualCollisionOpenGapGate
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro first
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro second
  let pair : State → PhasePoint d × PhasePoint d :=
    fun state => (state.2 first, state.2 second)
  let contactTime : State → ℝ := fun state =>
    definition73ActualCollisionContactTime epsilon (pair state)
  have pairMeasurable : Measurable pair :=
    ((measurable_pi_apply first).comp measurable_snd).prodMk
      ((measurable_pi_apply second).comp measurable_snd)
  have timeMeasurable : Measurable contactTime :=
    (measurable_definition73ActualCollisionContactTime epsilon).comp pairMeasurable
  have domainMeasurable : MeasurableSet {state : State |
      pair state ∈ definition73StrictIncomingContactDomain epsilon} :=
    (measurableSet_definition73StrictIncomingContactDomain epsilon).preimage pairMeasurable
  have lowerMeasurable : MeasurableSet {state : State | state.1.1 < contactTime state} :=
    measurableSet_lt (measurable_fst.comp measurable_fst) timeMeasurable
  have upperMeasurable : MeasurableSet {state : State | contactTime state < state.1.2} :=
    measurableSet_lt timeMeasurable (measurable_snd.comp measurable_fst)
  have gapExcluded : MeasurableSet {state : State |
      ¬ (state.1.1 < contactTime state ∧ contactTime state < state.1.2)} :=
    (lowerMeasurable.inter upperMeasurable).compl
  exact (MeasurableSet.const (first ≠ second)).imp (domainMeasurable.imp gapExcluded)

/-- Each fixed real open gap is a measurable section of the proved JOINT
gate, without changing either strict endpoint convention. -/
theorem measurableSet_definition73ActualCollisionOpenGapGate
    {M : RawIncidence} {d : ℕ} (epsilon start stop : ℝ) :
    MeasurableSet {phases : Definition73LinePhaseConfiguration d M |
      definition73ActualCollisionOpenGapGate (M := M) (d := d) epsilon start stop phases} := by
  have sectionMeasurable : Measurable
      (fun phases : Definition73LinePhaseConfiguration d M => ((start, stop), phases)) :=
    measurable_const.prodMk measurable_id
  let target : Set ((ℝ × ℝ) × Definition73LinePhaseConfiguration d M) :=
    {state | definition73ActualCollisionOpenGapGate
      (M := M) (d := d) epsilon state.1.1 state.1.2 state.2}
  have targetMeasurable : MeasurableSet target :=
    measurableSet_definition73ActualCollisionOpenGapGate_joint (M := M) (d := d) epsilon
  have pulled : MeasurableSet
      ((fun phases : Definition73LinePhaseConfiguration d M => ((start, stop), phases)) ⁻¹' target) :=
    targetMeasurable.preimage sectionMeasurable
  exact pulled

end

end Boltzmann.Molecule
