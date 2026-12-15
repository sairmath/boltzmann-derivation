module

public import Boltzmann.Molecule.Definition73RadialTimeKernel

/-!
# Definition 7.3: exact positive dilation of the radial-time measure

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4) and the local
radial/time calculation in the proof of Proposition 7.5, printed pages 64--67.
Scaling the incoming relative position and requested radius by a positive
number, while retaining the relative velocity, scales the actual contact
time by the same number. The incoming radial flux is unchanged. Consequently
the existing inverse-flux radial-time measure is exactly pushed forward by
the time dilation, with no additional scalar factor.

Every assertion below allows arbitrary dimension, relative velocity, and
real radius. The proof separates actual strict contacts from the existing
no-strict-contact zero branch; no positive-radius or nonzero-velocity
hypothesis is silently inserted. In particular, this is not a claim that
grazing physical events are null, not a unit-mass normalization, and not a
fixed-radius conclusion extracted from an aggregate radius identity. The
joint incoming-position/time disintegration remains a separate theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem separation_dilation {d : ℕ} (a : ℝ)
    (x u : Velocity d) (t : ℝ) :
    a • x + (a * t) • u = a • (x + t • u) := by
  simp only [smul_add, smul_smul]

/-- The literal separation radius scales by the same positive factor as
the incoming relative position and time; the relative velocity is fixed. -/
theorem definition73SeparationNorm_dilation {d : ℕ} {a : ℝ}
    (ha : 0 < a) (x u : Velocity d) (t : ℝ) :
    ‖a • x + (a * t) • u‖ = a * ‖x + t • u‖ := by
  rw [separation_dilation, norm_smul, Real.norm_eq_abs, abs_of_pos ha]

/-- Positive dilation preserves the exact strict-incoming branch, including
the empty branch when the relative velocity is zero. -/
theorem definition73IncomingTimes_dilation_iff {d : ℕ} {a : ℝ}
    (ha : 0 < a) (x u : Velocity d) (t : ℝ) :
    a * t ∈ definition73IncomingTimes (a • x) u ↔
      t ∈ definition73IncomingTimes x u := by
  change ⟪u, a • x + (a * t) • u⟫_ℝ < 0 ↔
    ⟪u, x + t • u⟫_ℝ < 0
  rw [separation_dilation, inner_smul_right]
  simpa only [mul_zero] using
    (mul_lt_mul_iff_of_pos_left ha :
      a * ⟪u, x + t • u⟫_ℝ < a * 0 ↔ ⟪u, x + t • u⟫_ℝ < 0)

/-- The actual radial flux is unchanged under positive dilation. This
pointwise identity also retains Lean's exact zero-denominator totalization
at zero separation; no contact or nonvanishing premise is needed. -/
theorem definition73RadialFlux_dilation {d : ℕ} {a : ℝ}
    (ha : 0 < a) (x u : Velocity d) (t : ℝ) :
    definition73RadialFlux (a • x) u (a * t) =
      definition73RadialFlux x u t := by
  unfold definition73RadialFlux
  rw [separation_dilation, inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos ha, mul_div_mul_left _ _ ha.ne']

/-- Strict contact existence is equivalent at the two actual radii. The
backward direction divides the time by the positive factor, so it also
transports the no-contact alternative without choosing an event. -/
theorem definition73StrictIncomingContact_dilation_iff {d : ℕ} {a : ℝ}
    (ha : 0 < a) (x u : Velocity d) (epsilon : ℝ) :
    (∃ t ∈ definition73IncomingTimes (a • x) u,
      ‖a • x + t • u‖ = a * epsilon) ↔
      ∃ t ∈ definition73IncomingTimes x u,
        ‖x + t • u‖ = epsilon := by
  constructor
  · rintro ⟨t, ht, hc⟩
    have htime : a * (a⁻¹ * t) = t := by
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    refine ⟨a⁻¹ * t, ?_, ?_⟩
    · apply (definition73IncomingTimes_dilation_iff ha x u (a⁻¹ * t)).mp
      simpa only [htime] using ht
    · apply mul_left_cancel₀ ha.ne'
      rw [← definition73SeparationNorm_dilation ha x u (a⁻¹ * t), htime]
      exact hc
  · rintro ⟨t, ht, hc⟩
    refine ⟨a * t, (definition73IncomingTimes_dilation_iff ha x u t).mpr ht, ?_⟩
    rw [definition73SeparationNorm_dilation ha x u t, hc]

/-- Exact positive-dilation covariance of the existing radial-time measure.
Only time is pushed forward: its reciprocal radial-flux mass is unchanged.
This holds for all real radii and all relative velocities, using the original
zero branch whenever there is no actual strict incoming contact. -/
theorem definition73RadialTimeMeasure_dilation {d : ℕ} {a : ℝ}
    (ha : 0 < a) (x u : Velocity d) (epsilon : ℝ) :
    definition73RadialTimeMeasure (a • x) u (a * epsilon) =
      (definition73RadialTimeMeasure x u epsilon).map (fun t : ℝ ↦ a * t) := by
  by_cases hcontact : ∃ t ∈ definition73IncomingTimes x u,
      ‖x + t • u‖ = epsilon
  · obtain ⟨t, ht, hc⟩ := hcontact
    have htScaled : a * t ∈ definition73IncomingTimes (a • x) u :=
      (definition73IncomingTimes_dilation_iff ha x u t).mpr ht
    have hcScaled : ‖a • x + (a * t) • u‖ = a * epsilon := by
      rw [definition73SeparationNorm_dilation ha x u t, hc]
    rw [definition73RadialTimeMeasure_eq_invFlux_dirac htScaled hcScaled,
      definition73RadialTimeMeasure_eq_invFlux_dirac ht hc,
      definition73RadialFlux_dilation ha x u t, Measure.map_smul,
      Measure.map_dirac' (by fun_prop)]
    fun_prop
  · have hscaled : ¬∃ t ∈ definition73IncomingTimes (a • x) u,
        ‖a • x + t • u‖ = a * epsilon := by
      intro h
      exact hcontact ((definition73StrictIncomingContact_dilation_iff
        ha x u epsilon).mp h)
    rw [definition73RadialTimeMeasure_eq_zero (a • x) u (a * epsilon) hscaled,
      definition73RadialTimeMeasure_eq_zero x u epsilon hcontact, Measure.map_zero]

/-- Nonnegative tests are transported by the actual time dilation with no
extra Jacobian factor in this singular fiber measure. -/
theorem lintegral_definition73RadialTimeMeasure_dilation {d : ℕ} {a : ℝ}
    (ha : 0 < a) (x u : Velocity d) (epsilon : ℝ)
    {Q : ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ t, Q t ∂definition73RadialTimeMeasure (a • x) u (a * epsilon) =
      ∫⁻ t, Q (a * t) ∂definition73RadialTimeMeasure x u epsilon := by
  rw [definition73RadialTimeMeasure_dilation ha x u epsilon,
    lintegral_map hQ (by fun_prop)]

end

end Boltzmann.Molecule
