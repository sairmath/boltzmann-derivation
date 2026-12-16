module

public import Boltzmann.Estimates.InitialSpatialTranslationBound
public import Boltzmann.Estimates.BolLocalizationMultiplicity
public import Boltzmann.Kinetic.CollisionSpatialIncrement

/-!
# Local initial increment norms from the actual spatial derivative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the joint initial bound (1.17) and the gradient argument after
(A.10). The mean-value argument is LOCAL in each literal lattice cell:
derivatives on a displacement ball are bounded by the neighboring sum
of actual initial-gradient local suprema, not by a global constant.

Exact neighborhood multiplicity then gives a summable increment bound
linear in the displacement, with a coefficient uniform over bounded
shifts. The original source gradient weight is 2*beta; any smaller
initial increment weight is admitted explicitly. No evolved gradient
bound, derivative continuity, velocity continuity or new initial
norm hypothesis is used. The literal lattice-cover premise remains.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {beta B₀ eta R : ℝ} {f₀ : OneParticleProbabilityDensity d}

/-- A local mean-value estimate retains the sum of actual neighboring
gradient cells, with the true displacement factor. -/
theorem TheoremOneClassicalInitialRegularity.bolLocalSup_spatialDensityIncrement_le_neighborhood
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (heta : eta ≤ 2 * beta)
    (h : Boltzmann.Position d) (hh : ‖h‖ ≤ R) (k : Fin d → ℤ) :
    bolLocalSup eta (fun z : Boltzmann.PhasePoint d ↦
      ENNReal.ofReal |spatialDensityIncrement f₀ h z.1 z.2|) k ≤
      ENNReal.ofReal ‖h‖ *
        ∑' j : {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)},
          bolLocalSup (2 * beta)
            (fun z : Boltzmann.PhasePoint d ↦
              ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖) j.1 := by
  let G : Boltzmann.PhasePoint d → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖
  let S : ℝ≥0∞ := ∑' j : {j : Fin d → ℤ //
    ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)}, bolLocalSup (2 * beta) G j.1
  have hG : bolNorm (2 * beta) G ≤ ENNReal.ofReal B₀ :=
    (le_add_left le_rfl).trans regularity.joint_bound
  have hS : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (bolLocalSup (2 * beta) G)).trans hG)
  apply iSup_le
  intro z
  let c : ℝ := Real.exp (eta * ‖z.1.2‖ ^ 2)
  have hc : 0 ≤ c := Real.exp_nonneg _
  have hder : ∀ y ∈ Metric.closedBall z.1.1 R,
      HasFDerivWithinAt (fun y ↦ c • theoremOneInitialRealDensity f₀ (y, z.1.2))
        (c • theoremOneInitialSpatialDerivative f₀ (y, z.1.2))
        (Metric.closedBall z.1.1 R) y :=
    fun y _ ↦ ((regularity.hasFDerivAt (y, z.1.2)).const_smul c).hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall z.1.1 R,
      ‖c • theoremOneInitialSpatialDerivative f₀ (y, z.1.2)‖ ≤ S.toReal := by
    intro y hy
    have hlocal : bolIntegrand (2 * beta) G (y, z.1.2) ≤ S := by
      have h := bolIntegrand_shift_le_tsum_bolLocalSup (beta := 2 * beta) hcover G k z.1.1 (y - z.1.1)
        z.1.2 z.2 (show ‖y - z.1.1‖ ≤ R from by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy)
      simpa only [add_sub_cancel] using h
    have hweight : ENNReal.ofReal c ≤ maxwellianWeight (2 * beta) (y, z.1.2) := by
      apply ENNReal.ofReal_le_ofReal
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right heta (sq_nonneg _))
    have he : ENNReal.ofReal (c * ‖theoremOneInitialSpatialDerivative f₀ (y, z.1.2)‖) ≤ S := by
      rw [ENNReal.ofReal_mul hc]
      exact (mul_le_mul' hweight le_rfl).trans hlocal
    have hr := ENNReal.toReal_mono hS he
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
      ENNReal.toReal_ofReal (mul_nonneg hc (norm_nonneg _))] using hr
  have hm := (convex_closedBall z.1.1 R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (Metric.mem_closedBall_self (le_trans (norm_nonneg h) hh))
    (show z.1.1 + h ∈ Metric.closedBall z.1.1 R from by
      simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hh)
  have hreal : c * |spatialDensityIncrement f₀ h z.1.1 z.1.2| ≤ S.toReal * ‖h‖ := by
    simpa only [smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg hc, add_sub_cancel_left, spatialDensityIncrement,
      theoremOneInitialRealDensity] using hm
  have he := ENNReal.ofReal_le_ofReal hreal
  simpa only [bolIntegrand, maxwellianWeight, c, ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hS,
    mul_comm S] using he

/-- Exact lattice multiplicity gives an initial increment Bol bound linear
in the shift, uniformly for all shifts in the displayed radius. -/
theorem TheoremOneClassicalInitialRegularity.bolNorm_spatialDensityIncrement_le_card_mul_norm
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (heta : eta ≤ 2 * beta)
    (h : Boltzmann.Position d) (hh : ‖h‖ ≤ R) :
    bolNorm eta (fun z : Boltzmann.PhasePoint d ↦
      ENNReal.ofReal |spatialDensityIncrement f₀ h z.1 z.2|) ≤
      ENNReal.ofReal ‖h‖ *
        (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ R + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
          ENNReal.ofReal B₀ := by
  have hG : bolNorm (2 * beta)
      (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖) ≤ ENNReal.ofReal B₀ :=
    (le_add_left le_rfl).trans regularity.joint_bound
  calc
    _ ≤ ∑' k : Fin d → ℤ, ENNReal.ofReal ‖h‖ *
        ∑' j : {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)},
          bolLocalSup (2 * beta)
            (fun z : Boltzmann.PhasePoint d ↦
              ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖) j.1 :=
      ENNReal.tsum_le_tsum fun k ↦
        regularity.bolLocalSup_spatialDensityIncrement_le_neighborhood hcover heta h hh k
    _ = ENNReal.ofReal ‖h‖ *
        ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ R + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
          bolNorm (2 * beta)
            (fun z : Boltzmann.PhasePoint d ↦
              ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖)) := by
      rw [ENNReal.tsum_mul_left, tsum_neighborhood_bolLocalSup_eq_card_mul_bolNorm]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul' le_rfl hG

end

end Boltzmann.Statistical
