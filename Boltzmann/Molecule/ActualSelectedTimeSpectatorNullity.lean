module

public import Boltzmann.Molecule.ActualCollisionContactSelector
public import Boltzmann.Basic.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A spectator contact at the genuine selected collision time is null

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Remark 4.2 and
the complete Appendix A proof, printed pages 27--28, 35 and 186--188.
A collision can coincide with an outward contact involving a third
particle without being two collisions. Thus collision-count finiteness
does not itself exclude that degeneracy. This module proves a local
ordinary-volume fact for the three literal independent phase coordinates.

The time is the genuine actual contact selector of the FIRST TWO phases.
At that time, radius contact of the third phase with either selected
participant is a null condition in the complete three-phase product.
The time varies measurably with the active pair and is fixed only in
the spectator fiber. That fiber is the inverse free-transport image of
an actual position sphere times all spectator velocities, with scalar one.

No product structure or independence of an actual trajectory/history
measure is assumed. The selector's off-domain extension also obeys this
geometric nullity but has no physical interpretation. Lifting to original
distinct line labels, transporting through actual prefixes, and one
exceptional set uniform over all events remain separate obligations.
No all-trajectory separation or Alexander conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/- The nested product instance is the literal mathlib product constructor;
its volume is definitionally the same pair-volume times phase-volume below.
Naming it avoids repeated typeclass search through six Euclidean factors. -/
private instance threePhaseMeasureSpace (d : ℕ) :
    MeasureSpace ((PhasePoint d × PhasePoint d) × PhasePoint d) :=
  Measure.prod.measureSpace (α := PhasePoint d × PhasePoint d) (β := PhasePoint d)

private theorem freeTransport_position_contact_volume_zero
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (time : ℝ) (center : Position d) :
    volume {phase : PhasePoint d |
      dist (Kinetic.freeTransport time phase).1 center = epsilon} = 0 := by
  have sourceEq : {phase : PhasePoint d |
      dist (Kinetic.freeTransport time phase).1 center = epsilon} =
      Kinetic.freeTransport time ⁻¹'
        (Metric.sphere center epsilon ×ˢ (Set.univ : Set (Velocity d))) := by
    ext phase
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Metric.mem_sphere, Set.mem_univ, and_true]
  rw [sourceEq,
    (Kinetic.measurePreserving_freeTransport time).measure_preimage
      (Metric.isClosed_sphere.measurableSet.prod MeasurableSet.univ).nullMeasurableSet,
    phasePoint_volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_sphere_of_ne_zero volume center he.ne', zero_mul]

/-- A literal third-phase contact with the selected first/second participant
at the genuine time selected ONLY from the original active phase pair. -/
def definition73SelectedTimeSpectatorContactSet
    {d : ℕ} (epsilon : ℝ) (chooseFirst : Bool) :
    Set ((PhasePoint d × PhasePoint d) × PhasePoint d) :=
  {state | let time := definition73ActualCollisionContactTime epsilon state.1
    let active := if chooseFirst then state.1.1 else state.1.2
    dist (Kinetic.freeTransport time state.2).1
      (Kinetic.freeTransport time active).1 = epsilon}

/-- Joint measurability includes both active phases, the genuine variable
selector and every spectator position/velocity coordinate. -/
theorem measurableSet_definition73SelectedTimeSpectatorContactSet
    {d : ℕ} (epsilon : ℝ) (chooseFirst : Bool) :
    MeasurableSet (definition73SelectedTimeSpectatorContactSet (d := d) epsilon chooseFirst) := by
  let State := (PhasePoint d × PhasePoint d) × PhasePoint d
  let time : State → ℝ := fun state =>
    definition73ActualCollisionContactTime epsilon state.1
  let active : State → PhasePoint d := fun state =>
    if chooseFirst then state.1.1 else state.1.2
  have timeMeasurable : Measurable time :=
    (measurable_definition73ActualCollisionContactTime epsilon).comp measurable_fst
  have activeMeasurable : Measurable active := by
    cases chooseFirst <;> simp only [active, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have spectatorPosition : Measurable (fun state : State =>
      (Kinetic.freeTransport (time state) state.2).1) :=
    measurable_snd.fst.add (timeMeasurable.smul measurable_snd.snd)
  have activePosition : Measurable (fun state : State =>
      (Kinetic.freeTransport (time state) (active state)).1) :=
    activeMeasurable.fst.add (timeMeasurable.smul activeMeasurable.snd)
  exact measurableSet_eq_fun (spectatorPosition.dist activePosition) measurable_const

/-- Positive-radius spectator contact at the genuine active-pair selected
time has zero ordinary THREE-phase volume, in every dimension. -/
theorem definition73SelectedTimeSpectatorContactSet_volume_zero
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (chooseFirst : Bool) :
    volume (definition73SelectedTimeSpectatorContactSet (d := d) epsilon chooseFirst) = 0 := by
  change ((volume : Measure (PhasePoint d × PhasePoint d)).prod
    (volume : Measure (PhasePoint d)))
      (definition73SelectedTimeSpectatorContactSet epsilon chooseFirst) = 0
  rw [Measure.measure_prod_null
    (measurableSet_definition73SelectedTimeSpectatorContactSet epsilon chooseFirst)]
  filter_upwards [] with pair
  exact freeTransport_position_contact_volume_zero he
    (definition73ActualCollisionContactTime epsilon pair)
    (Kinetic.freeTransport (definition73ActualCollisionContactTime epsilon pair)
      (if chooseFirst then pair.1 else pair.2)).1

/-- One three-phase null set excludes contact with BOTH active participants.
This is a finite ordinary-volume statement, not a union over physical times. -/
theorem ae_definition73SelectedTime_noSpectatorContact
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ state : (PhasePoint d × PhasePoint d) × PhasePoint d ∂volume,
      ∀ chooseFirst : Bool,
        state ∉ definition73SelectedTimeSpectatorContactSet epsilon chooseFirst := by
  rw [Filter.eventually_all]
  intro chooseFirst
  exact measure_eq_zero_iff_ae_notMem.mp
    (definition73SelectedTimeSpectatorContactSet_volume_zero (d := d) he chooseFirst)

end

end Boltzmann.Molecule
