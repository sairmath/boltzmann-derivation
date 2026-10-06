module

public import Boltzmann.Main.TimeContinuousSpatialRepresentative
public import Boltzmann.Estimates.FiniteSpatialLipschitzBolNorm
public import Boltzmann.Estimates.BolNormTimeSpatialRegularity
public import Boltzmann.Estimates.WeightedBolPreliminary

/-!
# Actual continuous candidates with measurable finite auxiliary Bol sums

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original inputs construct ONE characteristic-continuous
Gaussian candidate. Its finite weighted spatial Lipschitz slices and
actual characteristic continuity discharge the hypotheses of the literal
ordinary-cell lower-semicontinuity theorem. Every velocity remains in
the ordinary supremum; no velocity continuity is assumed.

The SAME candidate has lower semicontinuous ordinary Bol norm (possibly
infinite), measurable real auxiliary weighted sums, and genuine finite
preliminary sums for positive lattice localization. The preliminary
constant may depend on that localization scale. This does not prove a
uniform nonlinear evolution estimate, finite unweighted norm, candidate
equation or equality of ordinary norms of phase-AE representatives.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- Original source inputs construct a single continuous Gaussian candidate
with the literal ordinary norm time topology and finite measurable auxiliary
lattice sums, BEFORE any uniform nonlinear evolution bound. -/
theorem theoremOneClassical_exists_timeContinuous_measurable_weightedBolRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∃ g : {s : ℝ // s ∈ Icc 0 T} → NonnegativePhaseDensity d,
      Measurable (fun p : {s : ℝ // s ∈ Icc 0 T} × Boltzmann.PhasePoint d ↦ g p.1 p.2) ∧
        (∀ s, g s =ᵐ[volume] f s.1) ∧
        (∀ s, totalMass (g s) = 1) ∧
        (∀ s, ∀ z : Boltzmann.PhasePoint d, g s z ≠ ⊤) ∧
        (∀ s, ∀ z : Boltzmann.PhasePoint d, g s z ≤ ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s.1 * ‖z.2‖ ^ 2))) ∧
        (∀ s, ∀ v : Boltzmann.Velocity d,
          LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
            Real.exp ((1 + 2 *
              (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                Real.sqrt Real.pi) ^ 2 * T)))
            (fun x : Boltzmann.Position d ↦
              Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2) *
                (g s (x, v)).toReal)) ∧
        (∀ s, ∀ x : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
          CollisionIntegralsFinite (g s) x v) ∧
        (∀ w : Boltzmann.PhasePoint d,
          Continuous (fun s : {s : ℝ // s ∈ Icc 0 T} ↦
            (g s (freeTransport s.1 w)).toReal)) ∧
        (∀ k : Fin d → ℤ, LowerSemicontinuous
          (fun s ↦ bolLocalSup (theoremOneDecreasingWeight beta T s.1) (g s) k)) ∧
        LowerSemicontinuous
          (fun s ↦ bolNorm (theoremOneDecreasingWeight beta T s.1) (g s)) ∧
        ∀ lambda : ℝ,
          LowerSemicontinuous (fun s ↦ ∑' k : Fin d → ℤ,
            ENNReal.ofReal (latticeExponentialWeight lambda k) *
              bolLocalSup (theoremOneDecreasingWeight beta T s.1) (g s) k) ∧
          Measurable (fun s ↦ (∑' k : Fin d → ℤ,
            ENNReal.ofReal (latticeExponentialWeight lambda k) *
              bolLocalSup (theoremOneDecreasingWeight beta T s.1) (g s) k).toReal) ∧
          (∀ s, (∑' k : Fin d → ℤ,
            ENNReal.ofReal (latticeExponentialWeight lambda k) *
              bolLocalSup (theoremOneDecreasingWeight beta T s.1) (g s) k) ≤
            (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) *
              ENNReal.ofReal A) ∧
          (0 < lambda → ∀ s, (∑' k : Fin d → ℤ,
            ENNReal.ofReal (latticeExponentialWeight lambda k) *
              bolLocalSup (theoremOneDecreasingWeight beta T s.1) (g s) k) ≠ ⊤) := by
  obtain ⟨g, hg, heq, hmass, hfinite, hGaussian, hLip, hCollision, hchar⟩ :=
    theoremOneClassical_exists_timeContinuous_gaussian_spatialLipschitzRepresentative
      f₀ solution hcover hbeta hT bound regularity
  let I := {s : ℝ // s ∈ Icc 0 T}
  have hspatial (s : I) (v : Boltzmann.Velocity d) :
      LowerSemicontinuous (fun x : Boltzmann.Position d ↦
        bolIntegrand (theoremOneDecreasingWeight beta T s.1) (g s) (x, v)) :=
    (continuous_bolIntegrand_spatial_of_finite_weighted_lipschitz
      (hfinite s) (hLip s) (theoremOneDecreasingWeight beta T s.1) v).lowerSemicontinuous
  have hweightedChar (w : Boltzmann.PhasePoint d) :
      LowerSemicontinuous (fun s : I ↦
        bolIntegrand (theoremOneDecreasingWeight beta T s.1) (g s) (freeTransport s.1 w)) := by
    have hw : Continuous (fun s : I ↦
        Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖w.2‖ ^ 2)) := by
      unfold theoremOneDecreasingWeight
      fun_prop
    have hc := ENNReal.continuous_ofReal.comp (hw.mul (hchar w))
    have hequal (s : I) :
        ENNReal.ofReal (Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖w.2‖ ^ 2) *
          (g s (freeTransport s.1 w)).toReal) =
        bolIntegrand (theoremOneDecreasingWeight beta T s.1) (g s) (freeTransport s.1 w) := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (hfinite s _)]
      rfl
    exact (hc.congr hequal).lowerSemicontinuous
  have hcell (k : Fin d → ℤ) : LowerSemicontinuous
      (fun s : I ↦ bolLocalSup (theoremOneDecreasingWeight beta T s.1) (g s) k) :=
    lowerSemicontinuous_bolLocalSup_of_spatial_of_characteristic
      (fun s : I ↦ s.1) continuous_subtype_val
      (fun s ↦ theoremOneDecreasingWeight beta T s.1) g hspatial hweightedChar k
  have hnorm : LowerSemicontinuous
      (fun s : I ↦ bolNorm (theoremOneDecreasingWeight beta T s.1) (g s)) :=
    lowerSemicontinuous_tsum hcell
  refine ⟨g, hg, heq, hmass, hfinite, hGaussian, hLip, hCollision, hchar, hcell, hnorm, ?_⟩
  intro lambda
  have hweighted : LowerSemicontinuous (fun s : I ↦ ∑' k : Fin d → ℤ,
      ENNReal.ofReal (latticeExponentialWeight lambda k) *
        bolLocalSup (theoremOneDecreasingWeight beta T s.1) (g s) k) := by
    apply lowerSemicontinuous_tsum
    intro k
    exact (ENNReal.continuous_const_mul
      (a := ENNReal.ofReal (latticeExponentialWeight lambda k)) ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
        (hcell k) (fun _ _ h ↦ mul_le_mul' le_rfl h)
  refine ⟨hweighted, ENNReal.measurable_toReal.comp hweighted.measurable, ?_, ?_⟩
  · intro s
    exact tsum_latticeExponentialWeight_mul_bolLocalSup_le_of_pointwise_gaussian
      (le_refl _) lambda (hGaussian s)
  · intro hlambda s
    exact tsum_latticeExponentialWeight_mul_bolLocalSup_ne_top_of_pointwise_gaussian
      (le_refl _) hlambda (hGaussian s)

end

end Boltzmann.Main
