module

public import Boltzmann.Estimates.MeasurableSpatialRepresentative

/-!
# Joint measurability of the same unmasked spatial representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. This is a representation-measurability prerequisite, not a
replacement of the original density or a solution-class assertion.

The parameter is an arbitrary measurable space, with no parameter
measure or topology. A SPECIFIED function is spatially Lipschitz and
spatial-AE equal to the original jointly measurable real function at
EVERY parameter. Its Lipschitz constant may depend on that parameter;
no measurability or uniform bound on these constants is required.

The unmasked normalized averages of the original function over exact
shrinking Euclidean closed balls converge to the SAME specified function
at every parameter and every center. The proved average theorem retains
positive finite ball volume, including dimension zero. The parameter
sections are therefore measurable, and the actual Caratheodory theorem
combines these sections with spatial continuity into joint measurability.

No choice of a new representative, null-parameter mask, uncountable
intersection of AE events, parameter continuity, finite norm, or desired
measurability premise is introduced. The original exceptional spatial
values are not identified with the specified continuous representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Filter
open scoped NNReal Topology

noncomputable section

/-- A specified spatially Lipschitz representative at every parameter is
jointly measurable whenever the original function is jointly measurable.
No measure or topology on the parameter carrier, common null set, or
measurability of its parameter-dependent Lipschitz constants is needed. -/
theorem measurable_spatialRepresentative_of_forall_parameter_ae_eq
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {F G : Boltzmann.Position d × Ω → ℝ} {K : Ω → ℝ≥0}
    (hF : Measurable F)
    (hG : ∀ p : Ω, LipschitzWith (K p) (fun x : Boltzmann.Position d => G (x, p)))
    (hequal : ∀ p : Ω, (fun x : Boltzmann.Position d => G (x, p)) =ᵐ[volume]
      (fun x : Boltzmann.Position d => F (x, p))) :
    Measurable G := by
  have hsection (x : Boltzmann.Position d) : Measurable (fun p : Ω => G (x, p)) := by
    let averages : ℕ → Ω → ℝ := fun n p =>
      ⨍ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, p) ∂volume
    have hmeas (n : ℕ) : Measurable (averages n) := by
      have hintegral : Measurable (fun p : Ω =>
          ∫ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, p) ∂volume) :=
        (hF.stronglyMeasurable.integral_prod_left'
          (μ := (volume : Measure (Boltzmann.Position d)).restrict
            (Metric.closedBall x (((n : ℝ) + 1)⁻¹)))).measurable
      dsimp only [averages]
      simp_rw [setAverage_eq, smul_eq_mul]
      exact measurable_const.mul hintegral
    have hlimit (p : Ω) : Tendsto (fun n : ℕ => averages n p) atTop (𝓝 (G (x, p))) :=
      tendsto_setAverage_closedBall_of_ae_eq (hG p) (hequal p).symm x
    exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr hlimit)
  exact measurable_uncurry_of_continuous_of_measurable (fun p : Ω => (hG p).continuous) hsection

end

end Boltzmann.Estimates
