module

public import Boltzmann.Main.AllVelocitySpatialRepresentative
public import Boltzmann.Estimates.MeasurableSpatialRepresentative

/-!
# Joint measurability of the all-velocity spatial representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The actual jointly measurable density and the explicit
all-velocity spatial-AE cap and increment modulus are the inputs.

One weighted real representative is chosen by the preceding all-velocity
theorem. Its fixed-position velocity sections are then proved measurable:
the unmasked normalized averages of the original weighted real density
over shrinking Euclidean closed balls converge to that SAME representative
at every velocity and every center. The actual Caratheodory theorem combines
these measurable sections with spatial continuity to prove joint measurability.

No velocity is discarded, no velocity regularity or measurable-choice
assertion is imposed, and no product-AE event replaces the individual
slice equalities. The original exceptional point values are not identified.
No density equation, ordinary norm bound, or propagation is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- The original weighted real density has a jointly measurable, spatially
Lipschitz bounded representative preserving AE equality separately at EVERY
velocity. Measurability is proved for the same selected function by actual
unmasked normalized ball averages, not assumed for an arbitrary choice. -/
theorem exists_measurable_forall_velocity_bounded_weighted_spatialLipschitz_representative
    {d : ℕ} {f : NonnegativePhaseDensity d} {b A : ℝ} {K : ℝ≥0}
    (hf : Measurable f)
    (source : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight b (x, v) * f (x, v) ≤ ENNReal.ofReal A)
    (increment : ∀ h : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        maxwellianWeight b (x, v) * ENNReal.ofReal |spatialDensityIncrement f h x v| ≤
          ENNReal.ofReal (K : ℝ) * ENNReal.ofReal ‖h‖) :
    ∃ G : Boltzmann.PhasePoint d → ℝ,
      Measurable G ∧
      (∀ v : Boltzmann.Velocity d,
        LipschitzWith K (fun x : Boltzmann.Position d ↦ G (x, v))) ∧
      (∀ v : Boltzmann.Velocity d,
        (fun x : Boltzmann.Position d ↦ G (x, v)) =ᵐ[volume]
          (fun x : Boltzmann.Position d ↦ Real.exp (b * ‖v‖ ^ 2) * (f (x, v)).toReal)) ∧
      ∀ z : Boltzmann.PhasePoint d, 0 ≤ G z ∧ G z ≤ max A 0 := by
  have hslice (v : Boltzmann.Velocity d) :
      Measurable (fun x : Boltzmann.Position d ↦ f (x, v)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  obtain ⟨G, hGlip, hGeq, hGcap⟩ :=
    exists_forall_velocity_bounded_weighted_spatialLipschitz_representative hslice source increment
  let F : Boltzmann.PhasePoint d → ℝ := fun z ↦
    Real.exp (b * ‖z.2‖ ^ 2) * (f z).toReal
  have hF : Measurable F := by
    have hweight : Measurable (fun z : Boltzmann.PhasePoint d ↦
        Real.exp (b * ‖z.2‖ ^ 2)) := by fun_prop
    exact hweight.mul hf.ennreal_toReal
  have hsection (x : Boltzmann.Position d) :
      Measurable (fun v : Boltzmann.Velocity d ↦ G (x, v)) := by
    let averages : ℕ → Boltzmann.Velocity d → ℝ := fun n v ↦
      ⨍ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, v) ∂volume
    have hmeas (n : ℕ) : Measurable (averages n) := by
      have hintegral : Measurable (fun v : Boltzmann.Velocity d ↦
          ∫ y in Metric.closedBall x (((n : ℝ) + 1)⁻¹), F (y, v) ∂volume) :=
        (hF.stronglyMeasurable.integral_prod_left'
          (μ := (volume : Measure (Boltzmann.Position d)).restrict
            (Metric.closedBall x (((n : ℝ) + 1)⁻¹)))).measurable
      dsimp only [averages]
      simp_rw [setAverage_eq, smul_eq_mul]
      exact measurable_const.mul hintegral
    have hlimit (v : Boltzmann.Velocity d) :
        Tendsto (fun n : ℕ ↦ averages n v) atTop (𝓝 (G (x, v))) :=
      tendsto_setAverage_closedBall_of_ae_eq (hGlip v) (hGeq v).symm x
    exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr hlimit)
  have hG : Measurable G :=
    measurable_uncurry_of_continuous_of_measurable
      (fun v : Boltzmann.Velocity d ↦ (hGlip v).continuous) hsection
  exact ⟨G, hG, hGlip, hGeq, hGcap⟩

end

end Boltzmann.Estimates
