module

public import Boltzmann.Molecule.MaskedOverlapResidualTransport

/-!
# Complementary O residual transport on genuine joint events

Locked source: the local coordinate integrations in Proposition 7.5 and
Proposition 8.14 / Remark 8.15. At fixed incoming phases, the complementary
phase translations and the strictly incoming radius coordinate are injective.
Restricting their proved native pushforward to the exact image of a measurable
joint phase/time event therefore gives the same change of variables on that
event, without requiring it to be a product.


Every Bool mask, natural dimension and real epsilon is retained, including
empty complementary phase carriers and empty incoming strata. The density is
the actual radial flux, not the printed epsilon-normal flux off contact. This
is an ordinary reduced-coordinate restriction of C1825's proved measure law,
not restriction of an ambient determinant identity to a singular zero slice.
No global causal-history or hybrid-source transport is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MaskedOverlapResidualEvents

open Classical MeasureTheory Set
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open MaskedOverlapResidualTransport
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

private instance phasePolish : PolishSpace (PhasePoint d) := by infer_instance

private instance remainingPolish (mask : Finset Bool) :
    PolishSpace (RemainingPhases d mask) := by
  change PolishSpace (Remaining mask → PhasePoint d)
  infer_instance

private instance outputPolish (mask : Finset Bool) :
    PolishSpace (CompressedOutput d mask) := by
  constructor

private instance remainingSigmaFinite (mask : Finset Bool) :
    SigmaFinite (volume : Measure (RemainingPhases d mask)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private theorem continuous_residualCoordinates (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    Continuous (residualCoordinates mask epsilon incoming) := by
  unfold residualCoordinates
  fun_prop

private theorem measurable_incomingTimes (x u : Velocity d) :
    MeasurableSet (definition73IncomingTimes x u) := by
  change MeasurableSet {time : ℝ | ⟪u, x + time • u⟫_ℝ < 0}
  exact (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- The true signed clock is recovered by strict radial monotonicity, then
each remaining phase by its original translation. No inverse is assumed. -/
theorem injOn_residualCoordinates (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    Set.InjOn (residualCoordinates mask epsilon incoming)
      (Prod.snd ⁻¹' definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) := by
  intro first hfirst second hsecond equal
  have radius := congrArg Prod.snd equal
  change ‖incoming.1.1 - incoming.2.1 + first.2 • (incoming.1.2 - incoming.2.2)‖ -
      epsilon =
    ‖incoming.1.1 - incoming.2.1 + second.2 • (incoming.1.2 - incoming.2.2)‖ -
      epsilon at radius
  have sameRadius := congrArg (fun value : ℝ => value + epsilon) radius
  simp only [sub_add_cancel] at sameRadius
  have sameTime : first.2 = second.2 :=
    (strictAntiOn_definition73SeparationNorm
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)).injOn
      hfirst hsecond sameRadius
  apply Prod.ext _ sameTime
  funext branch
  have phase := congrFun (congrArg Prod.fst equal) branch
  change first.1 branch - pairCoordinates d incoming branch.val =
    second.1 branch - pairCoordinates d incoming branch.val at phase
  have samePhase := congrArg
    (fun value : PhasePoint d => value + pairCoordinates d incoming branch.val) phase
  simpa only [sub_add_cancel] using samePhase

/-- The literal restriction, including an empty strict stratum, is a
measurable embedding in the native complementary coordinates. -/
theorem measurableEmbedding_residualCoordinates (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    MeasurableEmbedding
      ((Prod.snd ⁻¹' definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) :
          Set (CompressedOutput d mask)).restrict
        (residualCoordinates mask epsilon incoming)) := by
  exact ContinuousOn.measurableEmbedding
    ((measurable_incomingTimes _ _).preimage measurable_snd)
    (continuous_residualCoordinates mask epsilon incoming).continuousOn
    (injOn_residualCoordinates mask epsilon incoming)

/-- Exact images of arbitrary measurable strict joint events are measurable;
there is no separate image-measurability hypothesis in the transport law. -/
theorem measurableSet_residualCoordinates_image (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) {event : Set (CompressedOutput d mask)}
    (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    MeasurableSet (residualCoordinates mask epsilon incoming '' event) := by
  exact measurable.image_of_continuousOn_injOn
    (continuous_residualCoordinates mask epsilon incoming).continuousOn
    ((injOn_residualCoordinates mask epsilon incoming).mono strict)

private theorem phase_prod_restrict (mask : Finset Bool) (event : Set ℝ) :
    (volume : Measure (RemainingPhases d mask)).prod (volume.restrict event) =
      (volume : Measure (CompressedOutput d mask)).restrict (Prod.snd ⁻¹' event) := by
  rw [Measure.volume_eq_prod]
  simpa only [Measure.restrict_univ, Set.univ_prod] using
    (Measure.prod_restrict (μ := (volume : Measure (RemainingPhases d mask)))
      (ν := (volume : Measure ℝ)) Set.univ event)

private theorem image_incoming_stratum (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) (times : Set ℝ) :
    residualCoordinates mask epsilon incoming '' (Prod.snd ⁻¹' times) =
      Prod.snd ⁻¹' ((fun time : ℝ =>
        ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ - epsilon)
        '' times) := by
  ext output
  constructor
  · rintro ⟨source, member, rfl⟩
    exact ⟨source.2, member, rfl⟩
  · rintro ⟨time, member, radial⟩
    refine ⟨((fun branch => output.1 branch + pairCoordinates d incoming branch.val),
      time), member, ?_⟩
    apply Prod.ext
    · funext branch
      exact add_sub_cancel_right _ _
    · exact radial

/-- Exact native radial-flux pushforward on an arbitrary measurable joint
remaining-phase/time event. The target is its actual residual image, not a
rectangular enlargement or an assumed transformed domain. -/
theorem map_residualCoordinates_radialFlux_event (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) {event : Set (CompressedOutput d mask)}
    (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    Measure.map (residualCoordinates mask epsilon incoming)
        (((volume : Measure (CompressedOutput d mask)).restrict event).withDensity
          (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) output.2)) =
      (volume : Measure (CompressedOutput d mask)).restrict
        (residualCoordinates mask epsilon incoming '' event) := by
  let f := residualCoordinates mask epsilon incoming
  let times := definition73IncomingTimes
    (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)
  let stratum : Set (CompressedOutput d mask) := Prod.snd ⁻¹' times
  let flux := definition73RadialFlux
    (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)
  let source : Measure (CompressedOutput d mask) :=
    volume.withDensity (fun output => flux output.2)
  have timeMeasurable : MeasurableSet times := measurable_incomingTimes _ _
  have stratumMeasurable : MeasurableSet stratum :=
    timeMeasurable.preimage measurable_snd
  have fluxMeasurable : Measurable flux := by
    change Measurable (fun time : ℝ => ENNReal.ofReal
      (-min (⟪incoming.1.2 - incoming.2.2,
        incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)⟫_ℝ /
          ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖) 0))
    fun_prop
  have fMeasurable : Measurable f := measurable_residualCoordinates mask epsilon incoming
  have imageMeasurable : MeasurableSet (f '' event) :=
    measurableSet_residualCoordinates_image mask epsilon incoming measurable strict
  have fullMap : Measure.map f (source.restrict stratum) =
      (volume : Measure (CompressedOutput d mask)).restrict (f '' stratum) := by
    have full := map_residualCoordinates_radialFlux mask epsilon incoming
      timeMeasurable (Subset.refl times)
    rw [prod_withDensity_right fluxMeasurable,
      phase_prod_restrict, phase_prod_restrict] at full
    rw [image_incoming_stratum mask epsilon incoming times]
    change Measure.map f
      ((volume.withDensity (fun output : CompressedOutput d mask => flux output.2)).restrict
        stratum) = _
    rw [restrict_withDensity stratumMeasurable]
    exact full
  have recovered : f ⁻¹' (f '' event) ∩ stratum = event := by
    ext output
    constructor
    · rintro ⟨⟨original, member, equal⟩, incomingMember⟩
      have same : original = output :=
        (injOn_residualCoordinates mask epsilon incoming)
          (strict member) incomingMember equal
      exact same ▸ member
    · intro member
      exact ⟨⟨output, member, rfl⟩, strict member⟩
  have restricted := congrArg (fun law : Measure (CompressedOutput d mask) =>
    law.restrict (f '' event)) fullMap
  rw [Measure.restrict_map fMeasurable imageMeasurable,
    Measure.restrict_restrict (imageMeasurable.preimage fMeasurable), recovered,
    Measure.restrict_restrict_of_subset (Set.image_mono strict)] at restricted
  change Measure.map f
    (((volume : Measure (CompressedOutput d mask)).restrict event).withDensity
      (fun output => flux output.2)) = _
  rw [← restrict_withDensity measurable]
  exact restricted

/-- The SAME measurable joint residual observable is transported on the exact
image of the event, retaining all remaining phases and the signed residual. -/
theorem lintegral_residualCoordinates_radialFlux_event
    (mask : Finset Bool) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d)
    {event : Set (CompressedOutput d mask)} (measurable : MeasurableSet event)
    (strict : event ⊆ Prod.snd ⁻¹' definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    {Q : CompressedOutput d mask → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ residual in residualCoordinates mask epsilon incoming '' event, Q residual) =
      ∫⁻ output, Q (residualCoordinates mask epsilon incoming output)
        ∂(((volume : Measure (CompressedOutput d mask)).restrict event).withDensity
          (fun output => definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) output.2)) := by
  rw [← map_residualCoordinates_radialFlux_event mask epsilon incoming measurable strict]
  exact lintegral_map hQ (measurable_residualCoordinates mask epsilon incoming)

end

end Boltzmann.Molecule.MaskedOverlapResidualEvents
