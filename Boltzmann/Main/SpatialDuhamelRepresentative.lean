module

public import Boltzmann.Main.ActualPointwiseDuhamelRepresentative

/-!
# Spatial, not velocity, upgrade of the candidate Duhamel identity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially (A.6). At each fixed admitted target time, the
already-derived candidate identity holds phase almost everywhere.
The genuine product measure and coordinate swap disintegrate it into
position-AE equality for almost every velocity.

Both real spatial sides are continuous: the candidate and its collision
time integral have their proved weighted Lipschitz bounds, and the
original initial real density is genuinely spatially differentiable.
Positive Maxwellian factors are inverted only at the fixed velocity.
Full support of spatial Lebesgue measure then gives equality at EVERY
position for those almost-everywhere velocities.

No velocity exceptional set is removed, and the good velocity event may
depend on the target time. This is not a common-all-time velocity event,
an every-velocity equation, an original exceptional-value identification,
or an ordinary Bol-norm propagation result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory

/-- Phase-AE equality of two spatially continuous functions upgrades to
every-position equality at almost every velocity. The velocity quantifier
remains AE; no reverse measurable Fubini or fixed-fiber restriction is used. -/
theorem ae_velocity_forall_position_eq_of_ae_eq_of_spatial_continuous
    {d : ℕ} {F G : Boltzmann.PhasePoint d → ℝ}
    (heq : F =ᵐ[volume] G)
    (hF : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ F (x, v)))
    (hG : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ G (x, v))) :
    ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ x : Boltzmann.Position d, F (x, v) = G (x, v) := by
  rw [Boltzmann.phasePoint_volume_eq_prod] at heq
  have hswap := (Measure.measurePreserving_swap
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := (volume : Measure (Boltzmann.Position d)))).quasiMeasurePreserving.ae heq
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with v hv
  exact fun x ↦ congrFun (Measure.eq_of_ae_eq hv (hF v) (hG v)) x

end Boltzmann.Estimates

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- Original source inputs give a candidate satisfying the actual Duhamel
formula at EVERY spatial position for AE velocity at EACH target time.
All previously derived candidate and pointwise-integral properties remain;
there is no assertion of one velocity event valid for all target times. -/
theorem theoremOneClassical_exists_aeVelocity_spatialDuhamelRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∃ g : TimeDependentDensity d, ∃ finiteG : IntervalCollisionIntegralsFinite T g,
      Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦ g p.1 p.2) ∧
        (∀ s ∉ Icc 0 T, g s = 0) ∧
        (∀ s ∈ Icc 0 T, g s =ᵐ[volume] f s) ∧
        (∀ s ∈ Icc 0 T, totalMass (g s) = 1) ∧
        (∀ s ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d, g s z ≠ ⊤) ∧
        (∀ s ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d, g s z ≤ ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2))) ∧
        (∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
          LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
            Real.exp ((1 + 2 *
              (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                Real.sqrt Real.pi) ^ 2 * T)))
            (fun x : Boltzmann.Position d ↦
              Real.exp (theoremOneDecreasingWeight beta T s * ‖v‖ ^ 2) *
                (g s (x, v)).toReal)) ∧
        (∀ t ∈ Icc 0 T, ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
          IntervalIntegrable (intervalDuhamelIntegrand T g finiteG t z) volume 0 t ∧
            (g t z).toReal = (transportDensity t f₀ z).toReal +
              ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t z s) ∧
        (∀ t : ℝ, ∀ z : Boltzmann.PhasePoint d,
          IntervalIntegrable (intervalDuhamelIntegrand T g finiteG t z) volume 0 t) ∧
        (∀ t : ℝ, ∀ v : Boltzmann.Velocity d,
          LipschitzWith ((collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toNNReal *
            Real.toNNReal (2 * max B₀ 0 *
              Real.exp ((1 + 2 *
                (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                  Real.sqrt Real.pi) ^ 2 * T)) * Real.toNNReal |t|)
            (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) *
              ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s)) ∧
        ∀ t ∈ Icc 0 T, ∀ᵐ v : Boltzmann.Velocity d ∂volume,
          ∀ x : Boltzmann.Position d,
            (g t (x, v)).toReal = (transportDensity t f₀ (x, v)).toReal +
              ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s := by
  obtain ⟨g, finiteG, hg, houtside, heq, hmass, hfinite, hGaussian,
      hLip, hDuhamel, hIntegral, hIntegralLip⟩ :=
    theoremOneClassical_exists_pointwiseIntegrable_spatialLipschitz_aeDuhamelRepresentative
      f₀ solution hcover hbeta hT bound regularity
  refine ⟨g, finiteG, hg, houtside, heq, hmass, hfinite, hGaussian,
    hLip, hDuhamel, hIntegral, hIntegralLip, ?_⟩
  intro t ht
  have hleft (v : Boltzmann.Velocity d) :
      Continuous (fun x : Boltzmann.Position d ↦ (g t (x, v)).toReal) := by
    have hc := (hLip t ht v).continuous.const_mul
      (Real.exp (theoremOneDecreasingWeight beta T t * ‖v‖ ^ 2))⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using hc
  have hinitial (v : Boltzmann.Velocity d) :
      Continuous (fun x : Boltzmann.Position d ↦ (transportDensity t f₀ (x, v)).toReal) := by
    have hc : Continuous (fun x : Boltzmann.Position d ↦ (f₀ (x, v)).toReal) :=
      continuous_iff_continuousAt.mpr fun x ↦ (regularity.spatial_differentiable (x, v)).continuousAt
    change Continuous (fun x : Boltzmann.Position d ↦ (f₀ (x + (-t) • v, v)).toReal)
    exact hc.comp (continuous_id.add continuous_const)
  have hcollision (v : Boltzmann.Velocity d) :
      Continuous (fun x : Boltzmann.Position d ↦
        ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s) := by
    have hc := (hIntegralLip t v).continuous.const_mul (Real.exp (beta * ‖v‖ ^ 2))⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using hc
  exact ae_velocity_forall_position_eq_of_ae_eq_of_spatial_continuous
    ((hDuhamel t ht).mono fun _ hz ↦ hz.2) hleft (fun v ↦ (hinitial v).add (hcollision v))

end

end Boltzmann.Main
