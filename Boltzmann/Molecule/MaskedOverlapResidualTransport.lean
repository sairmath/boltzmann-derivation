module

public import Boltzmann.Molecule.Definition814ConsumedBranchLocalCompression
public import Boltzmann.Molecule.Definition73PrintedResidualDirac
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Native complementary O residuals with the original radial Jacobian

Locked source: equations (7.4), (7.15) and (8.5)--(8.6), printed pages
64--67 and 73. At fixed incoming phases, only the actually unconsumed Bool
coordinates remain variable. Their literal O vector residuals are translations.
The one signed clock is sent to incoming separation minus epsilon, with its
one genuine radial Jacobian. Native phase volume and the radial time-change
identity prove the product pushforward directly in this reduced dimension.


Every mask, including none or both branches, every dimension and every real
epsilon are retained. The strict incoming set may be empty. No ambient
determinant or ordinary-volume identity is restricted to a singular zero slice.
The weight is radial flux, not the printed epsilon-normal flux away from
contact. No global history/source transport or profile limit is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MaskedOverlapResidualTransport

open Classical MeasureTheory Set
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The complementary literal O residual, with the real scalar residual last. -/
def residualCoordinates (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    CompressedOutput d mask → CompressedOutput d mask :=
  fun output =>
    (fun branch => output.1 branch - pairCoordinates d incoming branch.val,
      ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖ - epsilon)

theorem measurable_residualCoordinates (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    Measurable (residualCoordinates mask epsilon incoming) := by
  unfold residualCoordinates
  fun_prop

private theorem pairCoordinates_sub (first second : PhasePoint d × PhasePoint d)
    (branch : Bool) :
    pairCoordinates d (first - second) branch =
      pairCoordinates d first branch - pairCoordinates d second branch := by
  cases branch <;> rfl

/-- The map is the actual printed residual after filling the consumed O
copies, not an unrelated reduced-coordinate surrogate. The SAME time survives. -/
theorem compress_literalResidual_decode (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) (output : CompressedOutput d mask) :
    compressOutput mask
        (definition73PrintedRadiusResidualMeasurableEquiv epsilon
          (definition73PrintedPhaseRadiusCoordinates .O epsilon incoming
            (decodeOutput mask incoming output))) =
      residualCoordinates mask epsilon incoming output := by
  apply Prod.ext
  · funext branch
    change pairCoordinates d
        (definition73PrintedVectorResidual .O epsilon
          ((decodeOutput mask incoming output).2, incoming)
          (decodeOutput mask incoming output).1) branch.val =
      output.1 branch - pairCoordinates d incoming branch.val
    have literal : definition73PrintedVectorResidual .O epsilon
        ((decodeOutput mask incoming output).2, incoming)
        (decodeOutput mask incoming output).1 =
        (decodeOutput mask incoming output).1 - incoming := rfl
    rw [literal, pairCoordinates_sub, decodeOutput_remaining]
  · rfl

private theorem map_sub_restrict (epsilon : ℝ) (event : Set ℝ) :
    Measure.map (fun radius : ℝ => radius - epsilon) (volume.restrict event) =
      volume.restrict ((fun radius : ℝ => radius - epsilon) '' event) := by
  let shift : ℝ ≃ᵐ ℝ := MeasurableEquiv.subRight epsilon
  have h := shift.restrict_map (volume : Measure ℝ) (shift '' event)
  rw [shift.injective.preimage_image] at h
  have preservation : Measure.map shift (volume : Measure ℝ) = volume :=
    (measurePreserving_sub_right (volume : Measure ℝ) epsilon).map_eq
  rw [preservation] at h
  exact h.symm

private theorem map_radiusResidual (x u : Velocity d) (epsilon : ℝ)
    {event : Set ℝ} (measurable : MeasurableSet event)
    (incoming : event ⊆ definition73IncomingTimes x u) :
    Measure.map (fun time : ℝ => ‖x + time • u‖ - epsilon)
        ((volume.restrict event).withDensity (definition73RadialFlux x u)) =
      volume.restrict ((fun time : ℝ => ‖x + time • u‖ - epsilon) '' event) := by
  calc
    _ = Measure.map (fun radius : ℝ => radius - epsilon)
        (Measure.map (fun time : ℝ => ‖x + time • u‖)
          ((volume.restrict event).withDensity (definition73RadialFlux x u))) := by
      exact (Measure.map_map
        (g := fun radius : ℝ => radius - epsilon)
        (f := fun time : ℝ => ‖x + time • u‖) (by fun_prop) (by fun_prop)).symm
    _ = Measure.map (fun radius : ℝ => radius - epsilon)
        (volume.restrict ((fun time : ℝ => ‖x + time • u‖) '' event)) := by
      rw [map_definition73RadialFlux_timeVolume x u measurable incoming]
    _ = _ := by
      simpa only [Set.image_image, Function.comp_def] using
        map_sub_restrict epsilon ((fun time : ℝ => ‖x + time • u‖) '' event)

/-- Native volume in every remaining phase coordinate, with exactly ONE
radial-flux-weighted clock, maps to native complementary residual volume on
the exact scalar image. No positive epsilon/dimension or contact is assumed. -/
theorem map_residualCoordinates_radialFlux (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) {event : Set ℝ}
    (measurable : MeasurableSet event)
    (strict : event ⊆ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) :
    Measure.map (residualCoordinates mask epsilon incoming)
        ((volume : Measure (RemainingPhases d mask)).prod
          ((volume.restrict event).withDensity
            (definition73RadialFlux (incoming.1.1 - incoming.2.1)
              (incoming.1.2 - incoming.2.2)))) =
      (volume : Measure (RemainingPhases d mask)).prod
        (volume.restrict ((fun time : ℝ =>
          ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ - epsilon)
          '' event)) := by
  letI : MeasurableAdd (PhasePoint d) := by
    change MeasurableAdd (Position d × Velocity d)
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : (volume : Measure (PhasePoint d)).IsAddRightInvariant := by
    change ((volume : Measure (Position d)).prod
      (volume : Measure (Velocity d))).IsAddRightInvariant
    infer_instance
  letI : (volume : Measure (RemainingPhases d mask)).IsAddRightInvariant := by
    rw [volume_pi]
    exact Measure.pi.isAddRightInvariant _
  letI : SigmaFinite (volume : Measure (RemainingPhases d mask)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let phaseShift : RemainingPhases d mask → RemainingPhases d mask :=
    fun output => output - fun branch => pairCoordinates d incoming branch.val
  have phaseMeasurable : Measurable phaseShift := by
    unfold phaseShift
    fun_prop
  have phaseVolume : Measure.map phaseShift
      (volume : Measure (RemainingPhases d mask)) = volume :=
    (measurePreserving_sub_right (volume : Measure (RemainingPhases d mask))
      (fun branch => pairCoordinates d incoming branch.val)).map_eq
  change Measure.map (Prod.map phaseShift (fun time : ℝ =>
      ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ - epsilon))
      _ = _
  rw [← Measure.map_prod_map _ _ phaseMeasurable (by fun_prop), phaseVolume,
    map_radiusResidual _ _ epsilon measurable strict]

/-- SAME arbitrary measurable joint residual test under the exact reduced
pushforward. All remaining phases and the signed scalar residual stay joint. -/
theorem lintegral_residualCoordinates_radialFlux (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) {event : Set ℝ}
    (measurable : MeasurableSet event)
    (strict : event ⊆ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    {Q : CompressedOutput d mask → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ residual, Q residual ∂(volume : Measure (RemainingPhases d mask)).prod
      (volume.restrict ((fun time : ℝ =>
        ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ - epsilon)
        '' event))) =
      ∫⁻ output, Q (residualCoordinates mask epsilon incoming output)
        ∂(volume : Measure (RemainingPhases d mask)).prod
          ((volume.restrict event).withDensity
            (definition73RadialFlux (incoming.1.1 - incoming.2.1)
              (incoming.1.2 - incoming.2.2))) := by
  rw [← map_residualCoordinates_radialFlux mask epsilon incoming measurable strict]
  exact lintegral_map hQ (measurable_residualCoordinates mask epsilon incoming)

end

end Boltzmann.Molecule.MaskedOverlapResidualTransport
