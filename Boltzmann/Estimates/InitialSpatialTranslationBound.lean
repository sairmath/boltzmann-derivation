module

public import Boltzmann.Statistical.TheoremOneInitialRegularity
public import Boltzmann.Estimates.BolToL1
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Initial spatial translation bounds from the actual joint gradient hypothesis

Source: complete locked pages 5--7 and 188--189, the joint initial
density-plus-spatial-gradient bound (1.17). The actual spatial derivative
and its exact Euclidean gradient norm are retained. A real mean-value
argument gives a uniform Maxwellian-weighted spatial translation modulus,
without assuming any evolved regularity or ordinary norm bound.

The literal radius-sqrt(d) lattice cover stays explicit. No velocity regularity
or derivative continuity is assumed. The positive part of the real B0
is used when no sign assumption on B0 is supplied. The final ENNReal
bound uses exactly ofReal B0, including this same truncation convention.
This is an initial-data estimate, not a propagation theorem or (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {beta B₀ : ℝ} {f₀ : OneParticleProbabilityDensity d}

/-- The unchanged joint initial bound controls the actual weighted
spatial derivative at every phase point under the explicit lattice cover. -/
theorem TheoremOneClassicalInitialRegularity.weighted_spatialDerivative_le
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (z : Boltzmann.PhasePoint d) :
    ENNReal.ofReal (Real.exp ((2 * beta) * ‖z.2‖ ^ 2) *
      ‖theoremOneInitialSpatialDerivative f₀ z‖) ≤ ENNReal.ofReal B₀ := by
  obtain ⟨k, hk⟩ := hcover z.1
  have hpoint : bolIntegrand (2 * beta)
      (fun q => ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ q‖) z ≤
      bolLocalSup (2 * beta)
        (fun q => ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ q‖) k :=
    le_iSup (fun q : {q : Boltzmann.PhasePoint d // ‖q.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
      bolIntegrand (2 * beta)
        (fun q => ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ q‖) q.1) ⟨z, hk⟩
  have hsum := hpoint.trans (ENNReal.le_tsum k)
  have hgradient : bolNorm (2 * beta)
      (fun q => ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ q‖) ≤
        ENNReal.ofReal B₀ :=
    (le_add_left le_rfl).trans h.joint_bound
  simpa only [bolIntegrand, maxwellianWeight, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    using hsum.trans hgradient

/-- Mean value applied to the actual spatially differentiable real
representative proves a weighted Lipschitz bound at every fixed velocity.
No continuity of the derivative or velocity regularity is used. -/
theorem TheoremOneClassicalInitialRegularity.weighted_spatial_translation_le
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (x a : Boltzmann.Position d)
    (v : Boltzmann.Velocity d) :
    Real.exp ((2 * beta) * ‖v‖ ^ 2) *
      |theoremOneInitialRealDensity f₀ (x + a, v) -
        theoremOneInitialRealDensity f₀ (x, v)| ≤ max B₀ 0 * ‖a‖ := by
  let c : ℝ := Real.exp ((2 * beta) * ‖v‖ ^ 2)
  have hc : 0 ≤ c := Real.exp_nonneg _
  have hder : ∀ y ∈ (univ : Set (Boltzmann.Position d)),
      HasFDerivWithinAt (fun y => c • theoremOneInitialRealDensity f₀ (y, v))
        (c • theoremOneInitialSpatialDerivative f₀ (y, v)) univ y :=
    fun y _ => ((h.hasFDerivAt (y, v)).const_smul c).hasFDerivWithinAt
  have hbound : ∀ y ∈ (univ : Set (Boltzmann.Position d)),
      ‖c • theoremOneInitialSpatialDerivative f₀ (y, v)‖ ≤ max B₀ 0 := by
    intro y _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    have he := h.weighted_spatialDerivative_le hcover (y, v)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    simpa only [ENNReal.toReal_ofReal', c, Prod.snd, max_eq_left
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))] using hr
  have hm := (convex_univ : Convex ℝ (univ : Set (Boltzmann.Position d))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (mem_univ x) (mem_univ (x + a))
  simpa only [smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg hc, add_sub_cancel_left, c] using hm

/-- The original Maxwellian weight times the actual signed initial
translation difference is bounded pointwise by the source constant
times the displacement, with exact finite real representation. -/
theorem TheoremOneClassicalInitialRegularity.bolIntegrand_spatial_translation_le
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (a : Boltzmann.Position d)
    (z : Boltzmann.PhasePoint d) :
    maxwellianWeight (2 * beta) z *
      ENNReal.ofReal |theoremOneInitialRealDensity f₀ (z.1 + a, z.2) -
        theoremOneInitialRealDensity f₀ z| ≤
          ENNReal.ofReal B₀ * ENNReal.ofReal ‖a‖ := by
  have he := ENNReal.ofReal_le_ofReal (h.weighted_spatial_translation_le hcover z.1 a z.2)
  simpa only [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul (le_max_right B₀ 0),
    ENNReal.ofReal_max, ENNReal.ofReal_zero, max_zero, maxwellianWeight] using he

/-- The actual source initial translation difference has the same weighted
phase essential-supremum modulus. The pointwise proof precedes this weaker
AE consequence; no chosen representative or evolved norm is substituted. -/
theorem TheoremOneClassicalInitialRegularity.essSup_spatial_translation_le
    (h : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (a : Boltzmann.Position d) :
    essSup (fun z : Boltzmann.PhasePoint d =>
      maxwellianWeight (2 * beta) z *
        ENNReal.ofReal |theoremOneInitialRealDensity f₀ (z.1 + a, z.2) -
          theoremOneInitialRealDensity f₀ z|) volume ≤
            ENNReal.ofReal B₀ * ENNReal.ofReal ‖a‖ :=
  essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun z =>
    h.bolIntegrand_spatial_translation_le hcover a z)

end

end Boltzmann.Statistical
