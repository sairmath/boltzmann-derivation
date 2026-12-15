module

public import Boltzmann.Molecule.Definition93AffineAxisScaledSpeedTimeGain
public import Boltzmann.Molecule.Definition93ActualCOutputContactLogVolume
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Actual C output contact time volume with the relative-speed constant

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, the high-relative-speed
branch following (9.28).

For either literal C output, retain the original angular input, incoming
and selected-output speed bounds, and existence of a second contact at
an arbitrary signed real time. The relative-speed premise retains the
positive original comparison constant kappa. The exact contact-log bound
and the full incoming ball give the same minimum as the coefficient-one
argument. Only the reciprocal-axis near and shell terms gain kappa; the
constant polar-volume term and far-time tail remain unchanged.

The zero-axis set is null only in native real time Lebesgue measure.
No measurability of the existential joint contact event is assumed, and
no Tonelli interchange, time rescaling or physical-source AE transfer is
made. The actual unnormalized sphere-times-velocity measure, both output
slots, fixed phases, velocity cutoff and original signed interval remain.
No source law, mixed-fixed cutting identity or full P9.3 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCOutputScaledHighSpeedTimeVolume

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The literal C output event has the scaled-relative-speed native time
gain, with kappa only on the near-axis and reciprocal-axis shell terms. -/
theorem lintegral_volume_C_output_contact_exists_le_power_log
    {d : ℕ} (hd : 2 ≤ d) (slot : Fin 2) (epsilon upsilon kappa : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1) (hkappa : 0 < kappa)
    (z₁ z₇ : PhasePoint d) (a b R : ℝ) (hR : 0 ≤ R)
    (speed_lower : epsilon ^ (1 - upsilon) ≤ kappa * ‖z₁.2 - z₇.2‖) :
    let sigma := HardSphere.collisionSphereMeasure d
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma Set.univ * V
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let X : ℝ≥0∞ := D * V
    let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1))
    (∫⁻ t₁ in Set.Icc a b, sigma.prod volume
      {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        let q := definition73SerialOutput .C epsilon (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)))
        let phase := definition73PhasePairAtSlot q slot
        ‖phase.2‖ ≤ R ∧ ∃ t₂ : ℝ,
          ‖phase.1 - z₇.1 + t₂ • (phase.2 - z₇.2)‖ ≤ epsilon}) ≤
      ENNReal.ofReal (epsilon ^ upsilon) *
        (X * volume (Set.Icc a b) + 2 * ENNReal.ofReal kappa * W +
          4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
          Y * volume (Set.Icc a b)) := by
  classical
  let sigma := HardSphere.collisionSphereMeasure d
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let W : ℝ≥0∞ := sigma Set.univ * V
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
  let X : ℝ≥0∞ := D * V
  let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1))
  let A : ℝ → Velocity d := fun t => z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)
  let event : ℝ → Set (HardSphere.CollisionNormal d × Velocity d) := fun t₁ =>
    {w | ‖w.2‖ ≤ R ∧
      let q := definition73SerialOutput .C epsilon (t₁, (z₁,
        (z₁.1 + t₁ • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)))
      let phase := definition73PhasePairAtSlot q slot
      ‖phase.2‖ ≤ R ∧ ∃ t₂ : ℝ,
        ‖phase.1 - z₇.1 + t₂ • (phase.2 - z₇.2)‖ ≤ epsilon}
  let inversePart : ℝ → ℝ≥0∞ := fun t =>
    min W ((Y * ENNReal.ofReal epsilon) * (ENNReal.ofReal ‖A t‖)⁻¹)
  have relative_nonzero : z₁.2 - z₇.2 ≠ 0 := by
    intro zero
    have norm_zero : ‖z₁.2 - z₇.2‖ = 0 := norm_eq_zero.mpr zero
    rw [norm_zero, mul_zero] at speed_lower
    exact (not_le_of_gt (Real.rpow_pos_of_pos he (1 - upsilon))) speed_lower
  have zero_axis : volume {t : ℝ | ‖A t‖ ≤ 0} = 0 := by
    have bounded := (AffineTimeResidence.residence_measurable_volume
      (z₁.1 - z₇.1) (z₁.2 - z₇.2) relative_nonzero 0).2
    have nonpos : volume {t : ℝ | ‖A t‖ ≤ 0} ≤ 0 := by
      simpa only [mul_zero, zero_div, ENNReal.ofReal_zero] using bounded
    exact le_antisymm nonpos bot_le
  have positive_axis : ∀ᵐ t ∂(volume : Measure ℝ), 0 < ‖A t‖ := by
    rw [ae_iff]
    simpa only [not_lt] using zero_axis
  have ball_bound (t : ℝ) : sigma.prod volume (event t) ≤ W := by
    calc
      _ ≤ sigma.prod volume
          (Set.univ ×ˢ Metric.closedBall (0 : Velocity d) R) := by
        apply measure_mono
        intro w member
        exact ⟨Set.mem_univ _, Metric.mem_closedBall.mpr
          (by simpa only [dist_zero_right] using member.1)⟩
      _ ≤ W := (Measure.prod_prod _ _).le
  have logarithm : Real.log (epsilon⁻¹) = |Real.log epsilon| := by
    rw [Real.log_inv, abs_of_nonpos (Real.log_nonpos he.le heOne)]
  have contact_bound (t : ℝ) (positive : 0 < ‖A t‖) :
      sigma.prod volume (event t) ≤ X * ENNReal.ofReal epsilon +
        (Y * ENNReal.ofReal epsilon) * (ENNReal.ofReal ‖A t‖)⁻¹ := by
    let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A t‖
    have literal : sigma.prod volume (event t) ≤
        D * (V * ENNReal.ofReal epsilon +
          2 * ENNReal.ofReal (1 + Real.log (epsilon⁻¹) / Real.log 2) *
            (ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1))) := by
      have direction_nonzero : A t ≠ 0 := norm_pos_iff.mp positive
      fin_cases slot
      · simpa [sigma, event, definition73PhasePairAtSlot, D, V, delta, A] using
          ActualCOutputContactLogVolume.volume_C_first_output_contact_exists_le_log
            hd he z₁ z₇ t R hR direction_nonzero he heOne
      · simpa [sigma, event, definition73PhasePairAtSlot, D, V, delta, A] using
          ActualCOutputContactLogVolume.volume_C_second_output_contact_exists_le_log
            hd he z₁ z₇ t R hR direction_nonzero he heOne
    have radius_formula : ENNReal.ofReal (2 * delta) =
        (4 : ℝ≥0∞) * ENNReal.ofReal epsilon * ENNReal.ofReal (R + ‖z₇.2‖) *
          (ENNReal.ofReal ‖A t‖)⁻¹ := by
      have real_formula : 2 * delta = (4 * epsilon * (R + ‖z₇.2‖)) / ‖A t‖ := by
        dsimp only [delta]
        ring
      rw [real_formula, ENNReal.ofReal_div_of_pos positive, div_eq_mul_inv,
        ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) he.le),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    calc
      _ ≤ _ := literal
      _ = _ := by
        rw [logarithm, radius_formula]
        dsimp only [X, Y, L]
        ring
  have min_split (p q : ℝ≥0∞) : min W (p + q) ≤ p + min W q := by
    by_cases hq : q ≤ W
    · rw [min_eq_right hq]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge hq)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left bot_le)
  have comparison : ∀ᵐ t ∂(volume : Measure ℝ),
      sigma.prod volume (event t) ≤ X * ENNReal.ofReal epsilon + inversePart t := by
    filter_upwards [positive_axis] with t positive
    exact (le_min (ball_bound t) (contact_bound t positive)).trans (min_split _ _)
  have inverse_bound : (∫⁻ t in Set.Icc a b, inversePart t) ≤
      ENNReal.ofReal (epsilon ^ upsilon) *
        (2 * ENNReal.ofReal kappa * W +
          4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
          Y * volume (Set.Icc a b)) :=
    AffineAxisScaledSpeedTimeGain.lintegral_min_scaled_inv_affine_norm_le_power_log
      (z₁.1 - z₇.1) (z₁.2 - z₇.2) a b epsilon upsilon kappa
        he heOne hupsilon hkappa speed_lower W Y
  have epsilon_bound : ENNReal.ofReal epsilon ≤ ENNReal.ofReal (epsilon ^ upsilon) :=
    ENNReal.ofReal_le_ofReal (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge he heOne hupsilon.2.le)
  have constant_bound : (X * ENNReal.ofReal epsilon) * volume (Set.Icc a b) ≤
      ENNReal.ofReal (epsilon ^ upsilon) * (X * volume (Set.Icc a b)) := by
    calc
      _ ≤ (X * ENNReal.ofReal (epsilon ^ upsilon)) * volume (Set.Icc a b) :=
        mul_le_mul_left (mul_le_mul_right epsilon_bound X) _
      _ = _ := by ac_rfl
  calc
    (∫⁻ t in Set.Icc a b, sigma.prod volume (event t)) ≤
        ∫⁻ t in Set.Icc a b, X * ENNReal.ofReal epsilon + inversePart t :=
      lintegral_mono_ae (ae_restrict_of_ae comparison)
    _ = (X * ENNReal.ofReal epsilon) * volume (Set.Icc a b) +
        ∫⁻ t in Set.Icc a b, inversePart t := by
      rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal (epsilon ^ upsilon) * (X * volume (Set.Icc a b)) +
        ENNReal.ofReal (epsilon ^ upsilon) *
          (2 * ENNReal.ofReal kappa * W +
            4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
            Y * volume (Set.Icc a b)) :=
      add_le_add constant_bound inverse_bound
    _ = _ := by ring

end

end Boltzmann.Molecule.ActualCOutputScaledHighSpeedTimeVolume
