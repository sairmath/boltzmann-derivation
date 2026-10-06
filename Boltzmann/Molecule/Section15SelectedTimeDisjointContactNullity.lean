module

public import Boltzmann.Molecule.ActualSelectedTimeThirdLineNullity

/-!
# Disjoint contacts at the SAME genuinely selected event time are null

Source: arXiv:2408.07818v3, Definitions 3.7 and 3.15 and Appendix A,
printed pages 27, 29--30 and 187--188. A modified trajectory can ignore
a contact of a disjoint pair. The E-only collision trigger therefore
cannot exclude such a contact at an actual event of modified dynamics.

Here its nullity is proved in full original phase volume. Four DISTINCT
original lines are selected without dropping complementary coordinates.
The actual event time depends only on the first two phases. Fubini in
the fourth phase reduces its contact with the third to the inverse free
transport image of a positive-radius sphere. This is reference-volume
geometry, not an independence assumption on physical history measures.
Transport through actual words and AE trajectory claims are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

private instance phaseTripleProductMeasureSpace (d : ℕ) :
    MeasureSpace ((Fin 3 → PhasePoint d) × PhasePoint d) :=
  Measure.prod.measureSpace (α := Fin 3 → PhasePoint d) (β := PhasePoint d)

private instance phaseTripleProductMeasureSpaceSwap (d : ℕ) :
    MeasureSpace (PhasePoint d × (Fin 3 → PhasePoint d)) :=
  Measure.prod.measureSpace (α := PhasePoint d) (β := Fin 3 → PhasePoint d)

private theorem freePhase_contact_null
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

private theorem fourPhase_contact_null
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    volume {phases : Fin 4 → PhasePoint d |
      let time := definition73ActualCollisionContactTime epsilon (phases 0, phases 1)
      dist (Kinetic.freeTransport time (phases 2)).1
        (Kinetic.freeTransport time (phases 3)).1 = epsilon} = 0 := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Fin 3 → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let bad : Set ((Fin 3 → PhasePoint d) × PhasePoint d) :=
    {state | let time := definition73ActualCollisionContactTime epsilon (state.1 0, state.1 1)
      dist (Kinetic.freeTransport time (state.1 2)).1
        (Kinetic.freeTransport time state.2).1 = epsilon}
  have badMeasurable : MeasurableSet bad := by
    have timeMeasurable : Measurable (fun state : (Fin 3 → PhasePoint d) × PhasePoint d =>
        definition73ActualCollisionContactTime epsilon (state.1 0, state.1 1)) :=
      (measurable_definition73ActualCollisionContactTime epsilon).comp
        (((measurable_pi_apply 0).comp measurable_fst).prodMk
          ((measurable_pi_apply 1).comp measurable_fst))
    have third : Measurable (fun state : (Fin 3 → PhasePoint d) × PhasePoint d => state.1 2) :=
      (measurable_pi_apply 2).comp measurable_fst
    exact measurableSet_eq_fun
      ((third.fst.add (timeMeasurable.smul third.snd)).dist
        (measurable_snd.fst.add (timeMeasurable.smul measurable_snd.snd))) measurable_const
  have badNull : ((volume : Measure (Fin 3 → PhasePoint d)).prod
      (volume : Measure (PhasePoint d))) bad = 0 := by
    rw [Measure.measure_prod_null badMeasurable]
    filter_upwards [] with phases
    simpa [bad, Set.preimage_ofPred_eq, dist_comm] using
      freePhase_contact_null he
        (definition73ActualCollisionContactTime epsilon (phases 0, phases 1))
        (Kinetic.freeTransport
          (definition73ActualCollisionContactTime epsilon (phases 0, phases 1)) (phases 2)).1
  have reader := (Measure.measurePreserving_swap :
    MeasurePreserving (Prod.swap :
      PhasePoint d × (Fin 3 → PhasePoint d) → (Fin 3 → PhasePoint d) × PhasePoint d)
      volume volume).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => PhasePoint d) 3)
  have pulled := reader.quasiMeasurePreserving.preimage_null badNull
  convert pulled using 1
  congr 1

/-- The second pair is tested at the actual selector of the first pair,
on the complete original line-phase carrier. -/
def section15SelectedTimePairContactSet
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second left right : M.Line) : Set (Definition73LinePhaseConfiguration d M) :=
  {phases | let time := definition73ActualCollisionContactTime epsilon (phases first, phases second)
    dist (Kinetic.freeTransport time (phases left)).1
      (Kinetic.freeTransport time (phases right)).1 = epsilon}

/-- Every phase and the actual selected clock vary measurably. -/
theorem measurableSet_section15SelectedTimePairContactSet
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ) (first second left right : M.Line) :
    MeasurableSet (section15SelectedTimePairContactSet (d := d) epsilon first second left right) := by
  have timeMeasurable : Measurable (fun phases : Definition73LinePhaseConfiguration d M =>
      definition73ActualCollisionContactTime epsilon (phases first, phases second)) :=
    (measurable_definition73ActualCollisionContactTime (d := d) epsilon).comp
    ((measurable_pi_apply first).prodMk (measurable_pi_apply second))
  exact measurableSet_eq_fun
    (((measurable_pi_apply left).fst.add (timeMeasurable.smul (measurable_pi_apply left).snd)).dist
      ((measurable_pi_apply right).fst.add (timeMeasurable.smul (measurable_pi_apply right).snd)))
    measurable_const

/-- Joint all-line nullity for two disjoint pairs, not merely null fibers. -/
theorem section15SelectedTimePairContactSet_volume_zero_of_disjoint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (first second left right : M.Line)
    (firstSecond : first ≠ second) (firstLeft : first ≠ left) (firstRight : first ≠ right)
    (secondLeft : second ≠ left) (secondRight : second ≠ right) (leftRight : left ≠ right) :
    volume (section15SelectedTimePairContactSet (d := d) epsilon first second left right) = 0 := by
  let selected : Fin 4 → M.Line := ![first, second, left, right]
  have injective : Function.Injective selected := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [selected]
  let Complement := {line : M.Line // line ∉ Set.range selected}
  let selectedBad : Set (Fin 4 → PhasePoint d) :=
    {phases | let time := definition73ActualCollisionContactTime epsilon (phases 0, phases 1)
      dist (Kinetic.freeTransport time (phases 2)).1
        (Kinetic.freeTransport time (phases 3)).1 = epsilon}
  have selectedNull : volume selectedBad = 0 := fourPhase_contact_null he
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Complement → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have cylinderNull : ((volume : Measure (Fin 4 → PhasePoint d)).prod
      (volume : Measure (Complement → PhasePoint d)))
        (selectedBad ×ˢ (Set.univ : Set (Complement → PhasePoint d))) = 0 := by
    rw [Measure.prod_prod, selectedNull, zero_mul]
  let chart := definition73SelectedLinePhaseMeasurableEquiv (d := d) selected injective
  have exactCylinder : section15SelectedTimePairContactSet (d := d) epsilon first second left right =
      chart ⁻¹' (selectedBad ×ˢ (Set.univ : Set (Complement → PhasePoint d))) := by
    ext phases
    change (_ = epsilon) ↔ (_ = epsilon ∧ True)
    exact ⟨fun member => ⟨member, trivial⟩, fun member => member.1⟩
  rw [exactCylinder]
  exact (measurePreserving_definition73SelectedLinePhaseMeasurableEquiv
    (d := d) selected injective).quasiMeasurePreserving.preimage_null cylinderNull

end

end Boltzmann.Molecule
