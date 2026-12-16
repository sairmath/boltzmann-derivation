module

public import Boltzmann.Main.SpatialTranslationVolterra

/-!
# Propagation of the actual phase-essential spatial translation modulus

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original probability density, joint initial spatial-gradient
bound, actual finite interval solution, and source essential bound at
twice beta supply the genuine spatial-translation Volterra inequality.
The existing explicit half-singular comparison is applied to the actual
essential value, with its measurability and preliminary bound derived from
the same source hypotheses. No scalar comparison is postulated here.

The coefficient is the actual partner Gaussian/full-sphere collision
coefficient. The resulting modulus is linear in the chosen spatial shift
and concerns phase essential supremum at each physical time, including
time zero. The explicit lattice cover remains the hypothesis used by the
initial gradient-to-translation estimate.

This does not make the original density representative continuous at every
spatial point, supply velocity regularity, propagate the ordinary Bol norm,
or assert the complete density and gradient estimates of (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}

/-- The actual source-derived essential translation value obeys the
explicit exponential comparison, with no assumed Volterra inequality,
finite ordinary norm, or evolved regularity premise. -/
theorem theoremOneClassical_spatialDensityIncrement_essSup_toReal_le_exp
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (h : Boltzmann.Position d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
        ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|) volume).toReal ≤
      2 * (max B₀ 0 * ‖h‖) *
        Real.exp ((1 + 2 *
          (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
            Real.sqrt Real.pi) ^ 2 * t) := by
  let C : ℝ := (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal
  let w : ℝ → ℝ := fun s ↦
    (essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (theoremOneDecreasingWeight beta T s) z *
        ENNReal.ofReal |spatialDensityIncrement (f s) h z.1 z.2|) volume).toReal
  have hw : AEStronglyMeasurable w (volume.restrict (Icc 0 T)) :=
    theoremOneClassical_aestronglyMeasurable_spatialDensityIncrement_essSup_toReal solution beta h
  have hbounds : ∀ s ∈ Icc 0 T, 0 ≤ w s ∧ w s ≤ 2 * max A 0 := by
    intro s hs
    exact (theoremOneDecreasingWeight_spatialDensityIncrement_finite_real_bounds
      hbeta hT bound hs h).2
  have hvolterra : ∀ s ∈ Icc 0 T,
      w s ≤ max B₀ 0 * ‖h‖ +
        C * ∫ u in (0 : ℝ)..s, (s - u) ^ (-1 / 2 : ℝ) * w u := by
    intro s hs
    exact theoremOneClassical_spatialDensityIncrement_essSup_toReal_volterra
      f₀ solution hcover hbeta hT bound regularity h hs
  have comparison := le_two_mul_exp_of_nonneg_bounded_halfSingularVolterra
    (w := w) (B := max B₀ 0 * ‖h‖) (C := C) (M := 2 * max A 0)
    hT (mul_nonneg (le_max_right B₀ 0) (norm_nonneg h)) ENNReal.toReal_nonneg
    hw hbounds hvolterra
  exact comparison t ht

/-- The genuine finite essential value satisfies an explicit Lipschitz
modulus in the original spatial shift. Finiteness is established before
converting its real comparison back to the extended nonnegative value. -/
theorem theoremOneClassical_spatialDensityIncrement_essSup_le_exp_mul_norm
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (h : Boltzmann.Position d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
        ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|) volume ≤
      ENNReal.ofReal (2 * max B₀ 0 *
        Real.exp ((1 + 2 *
          (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
            Real.sqrt Real.pi) ^ 2 * t)) * ENNReal.ofReal ‖h‖ := by
  have hfinite := (theoremOneDecreasingWeight_spatialDensityIncrement_finite_real_bounds
    hbeta hT bound ht h).1
  have hreal := theoremOneClassical_spatialDensityIncrement_essSup_toReal_le_exp
    f₀ solution hcover hbeta hT bound regularity h ht
  calc
    _ = ENNReal.ofReal
        (essSup (fun z : Boltzmann.PhasePoint d ↦
          maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
            ENNReal.ofReal |spatialDensityIncrement (f t) h z.1 z.2|) volume).toReal :=
      (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ ENNReal.ofReal (2 * (max B₀ 0 * ‖h‖) *
        Real.exp ((1 + 2 *
          (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
            Real.sqrt Real.pi) ^ 2 * t)) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end

end Boltzmann.Main
