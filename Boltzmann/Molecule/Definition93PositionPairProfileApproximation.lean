module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Two normalized native position profiles and a SAME compact test



This is the ordinary two-position approximate-identity ingredient for the
two residuals in Proposition 9.3(2), (9.33)--(9.34), printed pages 79--80
of the locked arXiv:2408.07818v3. Each profile has unit mass in its own
native position volume. Product normalization, compact decay, and genuine
integrability at every positive scale are derived, not supplied.

The SAME signed continuous compact test is retained. The product carrier
is the existing PhasePoint d, whose two factors are copies of Position d;
all natural dimensions, including zero, remain allowed. This module has
no clock, residual chart, collision source, or singular-fiber assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PositionPairProfileApproximation

open MeasureTheory Set Filter Bornology
open scoped Topology

noncomputable section

/-- The exact pair of separately normalized position profiles gives
positive-scale L1 and the approximate-identity limit for the SAME signed
continuous compact test, in unchanged native product volume. -/
theorem integrable_and_tendsto_two_position_profiles {d : ℕ}
    (rho1 rho2 : Position d → ℝ)
    (nonnegative1 : ∀ x, 0 ≤ rho1 x)
    (nonnegative2 : ∀ x, 0 ≤ rho2 x)
    (compact1 : HasCompactSupport rho1) (compact2 : HasCompactSupport rho2)
    (mass1 : (∫ x, rho1 x ∂volume) = 1)
    (mass2 : (∫ x, rho2 x ∂volume) = 1)
    (g : PhasePoint d → ℝ) (continuousG : Continuous g)
    (compactG : HasCompactSupport g) :
    (∀ scale : ℝ, 0 < scale →
      Integrable (fun r : PhasePoint d =>
        (scale ^ d * rho1 (scale • r.1)) *
          (scale ^ d * rho2 (scale • r.2)) * g r) volume) ∧
    Tendsto (fun scale : ℝ =>
      ∫ r : PhasePoint d,
        (scale ^ d * rho1 (scale • r.1)) *
          (scale ^ d * rho2 (scale • r.2)) * g r ∂volume)
      atTop (𝓝 (g 0)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (PhasePoint d)) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let profile : PhasePoint d → ℝ := fun r => rho1 r.1 * rho2 r.2
  have profileNonnegative : ∀ r, 0 ≤ profile r := fun r =>
    mul_nonneg (nonnegative1 r.1) (nonnegative2 r.2)
  have profileCompact : HasCompactSupport profile := by
    apply HasCompactSupport.of_support_subset_isCompact
      (compact1.isCompact.prod compact2.isCompact)
    intro r member
    have nonzero : rho1 r.1 * rho2 r.2 ≠ 0 := member
    exact ⟨subset_tsupport rho1 (mul_ne_zero_iff.mp nonzero).1,
      subset_tsupport rho2 (mul_ne_zero_iff.mp nonzero).2⟩
  have profileMass : (∫ r : PhasePoint d, profile r ∂volume) = 1 := by
    change (∫ r : Position d × Position d, rho1 r.1 * rho2 r.2
      ∂(volume : Measure (Position d)).prod (volume : Measure (Position d))) = 1
    rw [integral_prod_mul, mass1, mass2, one_mul]
  have profileIntegrable : Integrable profile volume :=
    integrable_of_integral_eq_one profileMass
  have dimension : Module.finrank ℝ (PhasePoint d) = d + d := by
    change Module.finrank ℝ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = d + d
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
  have scaled_eq (scale : ℝ) (r : PhasePoint d) :
      (scale ^ d * rho1 (scale • r.1)) *
        (scale ^ d * rho2 (scale • r.2)) =
      scale ^ Module.finrank ℝ (PhasePoint d) * profile (scale • r) := by
    rw [dimension, pow_add]
    change (scale ^ d * rho1 (scale • r.1)) *
      (scale ^ d * rho2 (scale • r.2)) =
      (scale ^ d * scale ^ d) * (rho1 (scale • r.1) * rho2 (scale • r.2))
    ring
  have compactDecay : HasCompactSupport
      (fun r : PhasePoint d =>
        ‖r‖ ^ Module.finrank ℝ (PhasePoint d) * profile r) := profileCompact.mul_left
  have decay : Tendsto
      (fun r : PhasePoint d =>
        ‖r‖ ^ Module.finrank ℝ (PhasePoint d) * profile r)
      (cobounded (PhasePoint d)) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using compactDecay.is_zero_at_infty
  have gIntegrable : Integrable g volume :=
    continuousG.integrable_of_hasCompactSupport compactG
  obtain ⟨bound, boundG⟩ := continuousG.bounded_above_of_compact_support compactG
  constructor
  · intro scale positiveScale
    have scaledIntegrable := (profileIntegrable.comp_smul positiveScale.ne').const_mul
      (scale ^ Module.finrank ℝ (PhasePoint d))
    have weightedIntegrable := scaledIntegrable.mul_bdd (c := bound)
      continuousG.aestronglyMeasurable (Filter.Eventually.of_forall boundG)
    simpa only [scaled_eq] using weightedIntegrable
  · have approximate : Tendsto (fun scale : ℝ =>
        ∫ r : PhasePoint d,
          (scale ^ Module.finrank ℝ (PhasePoint d) * profile (scale • r)) * g r
          ∂volume) atTop (𝓝 (g 0)) := by
      simpa only [smul_eq_mul] using
        (tendsto_integral_comp_smul_smul_of_integrable profileNonnegative profileMass decay
          gIntegrable continuousG.continuousAt)
    simpa only [scaled_eq] using approximate

end

end Boltzmann.Molecule.PositionPairProfileApproximation
