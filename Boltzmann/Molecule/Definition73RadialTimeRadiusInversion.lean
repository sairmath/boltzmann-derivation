module

public import Boltzmann.Molecule.Definition73RadialTimeKernel
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Definition 7.3: radius-integrated inversion of the radial-time measure

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the time Jacobian in Proposition 7.5, printed pages 66--67. The actual
radial-time measure is the reciprocal-flux pullback of a radius Dirac on
the strict incoming branch. Integrating those measures against ordinary
positive-radius volume recovers ordinary time volume on that branch.

The support is the actual image of incoming times under separation norm;
outside that image every radial-time measure is zero. On that image the
existing incoming change of variables introduces one flux factor, which
cancels the finite positive reciprocal factor in the actual Dirac fiber.
No selected collision time or desired transport identity is a hypothesis.

The formula permits arbitrary dimension and zero relative velocity: an
empty incoming branch simply contributes zero. The inner integral is only
against the radial-time measure, not against an additional time volume.
There is no collision-sphere surface factor in this radius/time identity.

This is an identity after integration in radius at fixed incoming position
and velocity. It does not give a fixed-radius incoming-position
disintegration, does not infer any termwise equality from an aggregate,
and does not construct the global associated Delta distribution or prove
complete Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual radial-time kernel makes a measurable radius/time test
function's fiber integral measurable in the requested radius. -/
theorem measurable_lintegral_definition73RadialTimeMeasure_radius {d : ℕ}
    (x u : Velocity d) {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun rho : ℝ =>
      ∫⁻ t, H (rho, t) ∂definition73RadialTimeMeasure x u rho) := by
  letI : IsSFiniteKernel (definition73RadialTimeKernel d) :=
    isSFiniteKernel_definition73RadialTimeKernel d
  exact hH.lintegral_kernel_prod_right''
    (η := definition73RadialTimeKernel d) (a := (x, u))

/-- Integrating the actual reciprocal-flux radial-time fibers over positive
radius gives precisely unweighted time volume on the strict incoming
branch. No dimension, velocity nonvanishing or integrability premise is
added. -/
theorem lintegral_definition73RadialTimeMeasure_radius_inversion {d : ℕ}
    (x u : Velocity d) {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ rho in Ioi (0 : ℝ),
        ∫⁻ t, H (rho, t) ∂definition73RadialTimeMeasure x u rho =
      ∫⁻ t in definition73IncomingTimes x u, H (‖x + t • u‖, t) := by
  let Q : ℝ → ℝ≥0∞ := fun rho =>
    ∫⁻ t, H (rho, t) ∂definition73RadialTimeMeasure x u rho
  let radius : ℝ → ℝ := fun t => ‖x + t • u‖
  let S : Set ℝ := definition73IncomingTimes x u
  have hS : MeasurableSet S :=
    (isOpen_lt
      (by fun_prop : Continuous (fun t : ℝ => ⟪u, x + t • u⟫_ℝ))
      continuous_const).measurableSet
  have hnonzero : ∀ t ∈ S, x + t • u ≠ 0 := by
    intro t ht hz
    change ⟪u, x + t • u⟫_ℝ < 0 at ht
    simp [hz] at ht
  have himage : radius '' S ⊆ Ioi (0 : ℝ) := by
    rintro rho ⟨t, ht, rfl⟩
    exact norm_pos_iff.mpr (hnonzero t ht)
  have hsupport : Function.support Q ⊆ radius '' S := by
    intro rho hQ
    by_contra hnot
    have hcontact : ¬∃ t ∈ definition73IncomingTimes x u,
        ‖x + t • u‖ = rho := by
      rintro ⟨t, ht, hr⟩
      exact hnot ⟨t, ht, hr⟩
    apply hQ
    dsimp only [Q]
    rw [definition73RadialTimeMeasure_eq_zero x u rho hcontact,
      lintegral_zero_measure]
  calc
    (∫⁻ rho in Ioi (0 : ℝ),
        ∫⁻ t, H (rho, t) ∂definition73RadialTimeMeasure x u rho) =
        ∫⁻ rho, Q rho :=
      setLIntegral_eq_of_support_subset (hsupport.trans himage)
    _ = ∫⁻ rho in radius '' S, Q rho :=
      (setLIntegral_eq_of_support_subset hsupport).symm
    _ = ∫⁻ t in S, definition73RadialFlux x u t * Q (radius t) :=
      lintegral_definition73RadialFlux_timeChange x u hS (fun _ ht => ht) Q
    _ = ∫⁻ t in definition73IncomingTimes x u, H (‖x + t • u‖, t) := by
      apply setLIntegral_congr_fun hS
      intro t ht
      have hnegative : ⟪u, x + t • u⟫_ℝ / ‖x + t • u‖ < 0 :=
        div_neg_of_neg_of_pos ht (norm_pos_iff.mpr (hnonzero t ht))
      have hfluxpos : 0 < definition73RadialFlux x u t := by
        rw [definition73RadialFlux, min_eq_left hnegative.le]
        exact ENNReal.ofReal_pos.mpr (neg_pos.mpr hnegative)
      have hfluxfinite : definition73RadialFlux x u t ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      have hvalue : Q (radius t) =
          (definition73RadialFlux x u t)⁻¹ * H (radius t, t) := by
        have hHt : Measurable (fun a : ℝ => H (radius t, a)) :=
          hH.comp measurable_prodMk_left
        dsimp only [Q]
        rw [definition73RadialTimeMeasure_eq_invFlux_dirac ht
            (show ‖x + t • u‖ = radius t from rfl),
          lintegral_smul_measure, lintegral_dirac' t hHt]
        rfl
      change definition73RadialFlux x u t * Q (radius t) = H (radius t, t)
      rw [hvalue, ← mul_assoc,
        ENNReal.mul_inv_cancel hfluxpos.ne' hfluxfinite, one_mul]

end

end Boltzmann.Molecule
