module

public import Boltzmann.Estimates.FixedVelocityGaussianPreliminary
public import Boltzmann.Estimates.WeightedSpatialEssentialPreliminary
public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Statistical.TheoremOneInitialRegularity

/-!
# Actual Theorem 1 source inputs give every-velocity preliminary bounds

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original normalized finite interval-classical solution is
retained. The initial cap is DERIVED from the density summand of the
unchanged JOINT density-plus-actual-spatial-gradient Bol bound at 2 beta.
The original closed Euclidean unit lattice cover remains explicit.

For any fixed remaining weight gamma strictly between zero and 2 beta,
the original source essential cap and actual gain/loss time integrability
give a finite Gaussian bound at EVERY velocity and AE position.
The explicit coefficient retains the original amplitude and full-sphere
gain reserve; it need not equal the source essential amplitude A.

These actual-source bounds give quantitative finite positive-scale
weighted spatial-essential sums, their true time measurability, and
half-singular time integrability for any continuous weight below gamma.
No pointwise evolved cap, spatial regularity, finite ordinary norm,
uniform-as-scale-vanishes estimate, or desired Volterra bound is assumed.
The spatial exceptional set may depend on velocity and target time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open Boltzmann.Kinetic Boltzmann.Estimates
open scoped ENNReal

noncomputable section

/-- The density summand of the original JOINT initial bound supplies the
actual pointwise initial Maxwellian cap under the literal lattice cover. -/
theorem TheoremOneClassicalInitialRegularity.weighted_density_le
    {d : ℕ} {beta B₀ : ℝ} {f₀ : OneParticleProbabilityDensity d}
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (z : Boltzmann.PhasePoint d) :
    maxwellianWeight (2 * beta) z * f₀ z ≤ ENNReal.ofReal B₀ := by
  obtain ⟨k, hk⟩ := hcover z.1
  have hpoint : bolIntegrand (2 * beta) f₀ z ≤ bolLocalSup (2 * beta) f₀ k :=
    le_iSup (fun q : {q : Boltzmann.PhasePoint d // ‖q.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
      bolIntegrand (2 * beta) f₀ q.1) ⟨z, hk⟩
  have hdensity : bolNorm (2 * beta) f₀ ≤ ENNReal.ofReal B₀ :=
    (le_add_right le_rfl).trans h.joint_bound
  exact (hpoint.trans (ENNReal.le_tsum k)).trans hdensity

end

end Boltzmann.Statistical

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The unchanged source hypotheses give an actual finite preliminary
Gaussian cap for the original solution at every fixed velocity and AE
position, uniformly in all admitted times. The initial pointwise cap is
proved here from the source JOINT initial norm; it is not a new premise. -/
theorem theoremOneClassical_forall_velocity_ae_position_gaussian_preliminary
    {d : ℕ} {beta gamma T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hgamma : 0 < gamma) (hgap : gamma < 2 * beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    (ENNReal.ofReal B₀ + ENNReal.ofReal T *
      gaussianGainReserveCoefficient A gamma (2 * beta) d) ≠ ⊤ ∧
    ∀ t ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, f t (x, v) ≤
        (ENNReal.ofReal B₀ + ENNReal.ofReal T *
          gaussianGainReserveCoefficient A gamma (2 * beta) d) *
            ENNReal.ofReal (Real.exp (-gamma * ‖v‖ ^ 2)) := by
  have hinitial := regularity.weighted_density_le hcover
  have hzero := solution.forall_velocity_ae_position_gaussian_le_of_essSup_of_initial_bound
    hd hgamma hgap bound hinitial 0 ⟨le_refl 0, hT⟩
  refine ⟨hzero.1, ?_⟩
  intro t ht
  exact (solution.forall_velocity_ae_position_gaussian_le_of_essSup_of_initial_bound
    hd hgamma hgap bound hinitial t ht).2

/-- Actual-source every-velocity spatial-essential preliminary bounds
supply finite localized sums and true half-singular time integrability.
The continuous time weight may vary below a FIXED positive reserve;
the preliminary constant is not claimed uniform in lattice scale. -/
theorem theoremOneClassical_weightedSpatialEssential_preliminary
    {d : ℕ} {beta gamma T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hgamma : 0 < gamma) (hgap : gamma < 2 * beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (Icc 0 T))
    (hetagamma : ∀ s ∈ Icc 0 T, eta s ≤ gamma) :
    let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
      gaussianGainReserveCoefficient A gamma (2 * beta) d
    ∀ lambda : ℝ, 0 < lambda →
      Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} ↦
        (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
          ⨆ v : Boltzmann.Velocity d, essSup
            (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s.1) (f s.1) (x, v))
            (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})).toReal) ∧
      (∀ s ∈ Icc 0 T,
        (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
          ⨆ v : Boltzmann.Velocity d, essSup
            (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
            (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
          (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) * C ∧
        (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
          ⨆ v : Boltzmann.Velocity d, essSup
            (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
            (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≠ ⊤) ∧
      ∀ t ∈ Icc 0 T,
        IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
          (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
            ⨆ v : Boltzmann.Velocity d, essSup
              (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
              (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})).toReal)
          volume 0 t := by
  dsimp only
  obtain ⟨hC, hGaussian⟩ :=
    theoremOneClassical_forall_velocity_ae_position_gaussian_preliminary
      f₀ solution hd hcover hgamma hgap hT bound regularity
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A gamma (2 * beta) d
  have hsource : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        f s (x, v) ≤ ENNReal.ofReal C.toReal *
          ENNReal.ofReal (Real.exp (-eta s * ‖v‖ ^ 2)) := by
    intro s hs v
    filter_upwards [hGaussian s hs v] with x hx
    rw [ENNReal.ofReal_toReal hC]
    apply hx.trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hetagamma s hs) (sq_nonneg ‖v‖)]
  intro lambda hlambda
  have hmeas := solution.measurable_tsum_weighted_iSup_essSup_position_toReal_on_interval
    eta heta lambda
  refine ⟨hmeas, ?_, ?_⟩
  · intro s hs
    refine ⟨?_, tsum_weighted_iSup_essSup_position_ne_top_of_forall_velocity_ae_gaussian
      (le_refl (eta s)) hlambda (hsource s hs)⟩
    have hbound := tsum_weighted_iSup_essSup_position_le_of_forall_velocity_ae_gaussian
      (le_refl (eta s)) lambda (hsource s hs)
    rw [ENNReal.ofReal_toReal (show C ≠ ⊤ from hC)] at hbound
    exact hbound
  · intro t ht
    exact intervalIntegrable_halfSingularKernel_weightedSpatialEssential_of_forall_velocity_ae_gaussian
      hlambda hsource hmeas ht

end

end Boltzmann.Main
