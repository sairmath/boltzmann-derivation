module

public import Boltzmann.Main.TimeJointDuhamelRepresentative
public import Boltzmann.Estimates.PointwiseCandidateDuhamel

/-!
# Original-source candidates with pointwise Duhamel time integrability

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially (A.6)--(A.7). The existing original-source candidate
retains each-time phase-AE equality, joint measurability, normalization,
pointwise Gaussian decay, weighted spatial Lipschitz continuity and an
actual physical collision domain. No candidate equation is assumed.

The explicit source weight has the genuine UNIFORM reserve
gamma(s) >= beta + beta/(T+1) on the full closed interval. Its pointwise
Gaussian bound therefore supplies both the uniform beta-Gaussian bound
needed for every-point time integrability and the positive weight gap
needed for spatial Lipschitz continuity of the collision time integral.
Both conclusions apply at every phase point/velocity without deriving
them from the earlier AE time-integrability statement.

All candidate properties and the EACH-target phase-AE Duhamel formula
are retained. The identity itself is not upgraded to every velocity or
every phase point. No original exceptional values, candidate classical
equation, outside-interval dynamics, or ordinary Bol-norm claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- Original source assumptions alone give the candidate's actual
EVERY-point collision-time integrability and exact spatial Lipschitz
integral estimate, while preserving its original EACH-target AE identity. -/
theorem theoremOneClassical_exists_pointwiseIntegrable_spatialLipschitz_aeDuhamelRepresentative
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
        ∀ t : ℝ, ∀ v : Boltzmann.Velocity d,
          LipschitzWith ((collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toNNReal *
            Real.toNNReal (2 * max B₀ 0 *
              Real.exp ((1 + 2 *
                (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                  Real.sqrt Real.pi) ^ 2 * T)) * Real.toNNReal |t|)
            (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) *
              ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s) := by
  obtain ⟨g, finiteG, hg, houtside, heq, hmass, hfinite, hGaussian, hLip, hDuhamel⟩ :=
    theoremOneClassical_exists_timeJoint_spatialLipschitz_aeDuhamelRepresentative
      f₀ solution hcover hbeta hT bound regularity
  have hgjoint : Measurable
      (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d ↦
        g p.1.1 p.2) := hg.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hδ : 0 < beta / (T + 1) := (theoremOneDecreasingWeight_properties hbeta hT).1
  have hreserve (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      beta + beta / (T + 1) ≤ theoremOneDecreasingWeight beta T s := by
    have hden : T + 1 ≠ 0 := by linarith
    have hcancel : (beta / (T + 1)) * (T + 1) = beta := div_mul_cancel₀ beta hden
    have hst : (beta / (T + 1)) * s ≤ (beta / (T + 1)) * T :=
      mul_le_mul_of_nonneg_left hs.2 hδ.le
    unfold theoremOneDecreasingWeight
    nlinarith
  have hGaussianBase (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
      (z : Boltzmann.PhasePoint d) :
      g s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
    apply (hGaussian s hs z).trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hweight : beta ≤ theoremOneDecreasingWeight beta T s :=
      ((theoremOneDecreasingWeight_properties hbeta hT).2.2.1 s hs).1
    nlinarith [mul_le_mul_of_nonneg_right hweight (sq_nonneg ‖z.2‖)]
  have hcap (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
      (z : Boltzmann.PhasePoint d) :
      maxwellianWeight (theoremOneDecreasingWeight beta T s) z * g s z ≤ ENNReal.ofReal A := by
    have hcancel : maxwellianWeight (theoremOneDecreasingWeight beta T s) z *
        ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2)) = 1 := by
      rw [maxwellianWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    calc
      _ ≤ maxwellianWeight (theoremOneDecreasingWeight beta T s) z *
          (ENNReal.ofReal A * ENNReal.ofReal
            (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2))) :=
        mul_le_mul' le_rfl (hGaussian s hs z)
      _ = ENNReal.ofReal A *
          (maxwellianWeight (theoremOneDecreasingWeight beta T s) z *
            ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2))) := by ring
      _ = _ := by rw [hcancel, mul_one]
  refine ⟨g, finiteG, hg, houtside, heq, hmass, hfinite, hGaussian, hLip, hDuhamel, ?_, ?_⟩
  · exact intervalIntegrable_intervalDuhamelIntegrand_of_pointwise_gaussian
      finiteG hgjoint hbeta hGaussianBase
  · exact lipschitzWith_weighted_intervalDuhamelIntegral_of_pointwise_spatial_lipschitz
      finiteG hgjoint hbeta hδ hreserve hcap hLip

end

end Boltzmann.Main
