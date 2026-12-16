module

public import Boltzmann.Molecule.Definition73RadialContactMeasure
public import Mathlib.MeasureTheory.Group.Measure

/-!
# The original O printed-flux profile in position/time polar coordinates

This is a positive-scale pairing, before any common profile limit. The
actual first phase and the second velocity are parameters; the SAME test
retains the second position and original signed time. All other original
vector-profile factors, earlier angular variables and coupled observables
can stay in that test when this equality is integrated over the outer
source coordinates.

The retained radius is strictly positive. Its radial profile argument is
radius - epsilon, not zero. Spatial polar volume contributes radius^(d-1).
The literal printed epsilon-normal flux contributes a further radius/epsilon;
it is NOT replaced off contact by the unit-normal radial Jacobian. There is
no contact-time measure, no extra Jacobian and no integrability premise.

Consumer: the two-selected O common-profile pairing, after the actual
partner-position chart has supplied the displayed native position volume.
This theorem does not assume or establish that source chart, a profile
limit, or the complete native cut-operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOProfilePolarPairing

open Classical MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem printedFlux_at_positive_radius
    {d : ℕ} {epsilon radius : ℝ} (he : 0 < epsilon) (hr : 0 < radius)
    (anchor : PhasePoint d) (velocity : Velocity d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) :
    definition73IncomingFlux epsilon
      (time, (anchor,
        (anchor.1 + time • (anchor.2 - velocity) - radius • (omega : Velocity d),
          velocity))) =
      ENNReal.ofReal (radius / epsilon) *
        ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) := by
  have separation : anchor.1 -
      (anchor.1 + time • (anchor.2 - velocity) - radius • (omega : Velocity d)) +
      time • (anchor.2 - velocity) = radius • (omega : Velocity d) := by
    module
  have coefficient : epsilon⁻¹ * radius = radius / epsilon := by
    rw [div_eq_mul_inv, mul_comm]
  have negativePart :
      -min ((radius / epsilon) * ⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0 =
        (radius / epsilon) *
          (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) := by
    have scaled := mul_min_of_nonneg
      (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0 (div_pos hr he).le
    simpa only [mul_zero, mul_neg] using congrArg Neg.neg scaled.symm
  unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
  dsimp only
  rw [separation, smul_smul, inner_smul_right, coefficient, negativePart,
    ENNReal.ofReal_mul (div_pos hr he).le]

private theorem lintegral_position_profile_polar
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (velocity : Velocity d) (time : ℝ)
    (profile : ℝ → ℝ≥0∞) (hprofile : Measurable profile)
    {Q : Position d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ position : Position d,
      profile (‖anchor.1 - position + time • (anchor.2 - velocity)‖ - epsilon) *
        definition73IncomingFlux epsilon (time, (anchor, (position, velocity))) *
        Q position) =
      ∫⁻ radius : Ioi (0 : ℝ),
        ENNReal.ofReal (radius.val ^ (d - 1)) *
          ∫⁻ omega : HardSphere.CollisionNormal d,
            profile (radius.val - epsilon) *
              (ENNReal.ofReal (radius.val / epsilon) *
                ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0)) *
              Q (anchor.1 + time • (anchor.2 - velocity) - radius.val • (omega : Velocity d))
            ∂HardSphere.collisionSphereMeasure d
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
  let F : Position d → ℝ≥0∞ := fun position =>
    profile (‖anchor.1 - position + time • (anchor.2 - velocity)‖ - epsilon) *
      definition73IncomingFlux epsilon (time, (anchor, (position, velocity))) * Q position
  have hflux : Measurable (fun position : Position d =>
      definition73IncomingFlux epsilon (time, (anchor, (position, velocity)))) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  have hF : Measurable F :=
    ((hprofile.comp (by fun_prop)).mul hflux).mul hQ
  let center := anchor.1 + time • (anchor.2 - velocity)
  have htranslated : Measurable (fun separation : Position d => F (center - separation)) :=
    hF.comp (by fun_prop)
  change (∫⁻ position : Position d, F position) = _
  calc
    _ = ∫⁻ separation : Position d, F (center - separation) :=
      ((Measure.measurePreserving_sub_left (volume : Measure (Position d)) center).lintegral_comp hF).symm
    _ = ∫⁻ radius : Ioi (0 : ℝ),
        ∫⁻ separation : Position d, F (center - separation)
          ∂definition73RadialContactMeasure d radius.val
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) :=
      lintegral_eq_lintegral_radialContact hd htranslated
    _ = ∫⁻ radius : Ioi (0 : ℝ),
        ENNReal.ofReal (radius.val ^ (d - 1)) *
          ∫⁻ omega : HardSphere.CollisionNormal d,
            F (center - radius.val • (omega : Velocity d))
            ∂HardSphere.collisionSphereMeasure d
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
      apply lintegral_congr
      intro radius
      exact lintegral_definition73RadialContactMeasure radius.val htranslated
    _ = _ := by
      apply lintegral_congr
      intro radius
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (radius.val ^ (d - 1)) * value)
      apply lintegral_congr
      intro omega
      have radiusPositive : (0 : ℝ) < radius.val := radius.property
      have separation : anchor.1 -
          (anchor.1 + time • (anchor.2 - velocity) - radius.val • (omega : Velocity d)) +
          time • (anchor.2 - velocity) = radius.val • (omega : Velocity d) := by
        module
      have normSeparation : ‖anchor.1 -
          (anchor.1 + time • (anchor.2 - velocity) - radius.val • (omega : Velocity d)) +
          time • (anchor.2 - velocity)‖ = radius.val := by
        rw [separation]
        simp [norm_smul, abs_of_pos radiusPositive]
      dsimp only [F, center]
      rw [normSeparation, printedFlux_at_positive_radius he radiusPositive]

/-- Exact positive-scale original printed-flux pairing, retaining the
radius profile and every signed time. The SAME arbitrary measurable joint
test may contain all remaining source factors. The positive-radius volume
and ordinary unnormalized sphere measure each occur exactly once. -/
theorem lintegral_position_time_profile_polar
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (velocity : Velocity d)
    (profile : ℝ → ℝ≥0∞) (hprofile : Measurable profile)
    {Q : Position d × ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ position : Position d, ∫⁻ time : ℝ,
      profile (‖anchor.1 - position + time • (anchor.2 - velocity)‖ - epsilon) *
        definition73IncomingFlux epsilon (time, (anchor, (position, velocity))) *
        Q (position, time)) =
      ∫⁻ time : ℝ, ∫⁻ radius : Ioi (0 : ℝ),
        ENNReal.ofReal (radius.val ^ (d - 1)) *
          ∫⁻ omega : HardSphere.CollisionNormal d,
            profile (radius.val - epsilon) *
              (ENNReal.ofReal (radius.val / epsilon) *
                ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0)) *
              Q (anchor.1 + time • (anchor.2 - velocity) - radius.val • (omega : Velocity d), time)
            ∂HardSphere.collisionSphereMeasure d
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
  let F : Position d × ℝ → ℝ≥0∞ := fun point =>
    profile (‖anchor.1 - point.1 + point.2 • (anchor.2 - velocity)‖ - epsilon) *
      definition73IncomingFlux epsilon (point.2, (anchor, (point.1, velocity))) * Q point
  have hflux : Measurable (fun point : Position d × ℝ =>
      definition73IncomingFlux epsilon (point.2, (anchor, (point.1, velocity)))) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  have hF : Measurable F :=
    ((hprofile.comp (by fun_prop)).mul hflux).mul hQ
  change (∫⁻ position : Position d, ∫⁻ time : ℝ, F (position, time)) = _
  calc
    _ = ∫⁻ time : ℝ, ∫⁻ position : Position d, F (position, time) :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro time
      exact lintegral_position_profile_polar hd he anchor velocity time profile hprofile
        (hQ.comp (measurable_id.prodMk measurable_const))

end

end Boltzmann.Molecule.ActualOProfilePolarPairing
