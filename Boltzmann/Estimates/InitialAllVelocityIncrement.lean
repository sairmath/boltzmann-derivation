module

public import Boltzmann.Estimates.InitialSpatialTranslationBound
public import Boltzmann.Kinetic.CollisionSpatialIncrement

/-!
# The original initial all-velocity spatial-essential increment

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the JOINT initial density-plus-Euclidean-spatial-gradient
bound (1.17). The existing genuine spatial mean-value estimate is applied to
the original finite real initial density before taking any essential supremum.
Every velocity stays outside the spatial essential supremum.

Any weight at most the original source weight `2 * beta` is allowed; in
particular the reserved schedule's initial weight `3 * beta / 2` is covered
when beta is nonnegative. The exact literal unit-ball lattice cover is retained
as a hypothesis, not asserted in arbitrary dimension. No new pointwise gradient
bound, velocity continuity, evolved spatial regularity, propagated norm, or
desired translation modulus is assumed. Finiteness precedes real conversion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {beta B₀ eta₀ : ℝ} {f₀ : OneParticleProbabilityDensity d}

/-- The actual initial spatial increment has the source Lipschitz modulus
with every velocity outside the spatial essential supremum. The joint initial
bound supplies the derivative estimate; no separate gradient cap is needed. -/
theorem TheoremOneClassicalInitialRegularity.iSup_essSup_position_spatialDensityIncrement_le
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (heta : eta₀ ≤ 2 * beta)
    (h : Boltzmann.Position d) :
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d ↦
      maxwellianWeight eta₀ (x, v) *
        ENNReal.ofReal |spatialDensityIncrement f₀ h x v|) volume) ≤
      ENNReal.ofReal B₀ * ENNReal.ofReal ‖h‖ := by
  apply iSup_le
  intro v
  refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x ↦ ?_)
  have hweight : maxwellianWeight eta₀ (x, v) ≤
      maxwellianWeight (2 * beta) (x, v) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right heta (sq_nonneg ‖v‖)
  apply (mul_le_mul' hweight le_rfl).trans
  simpa only [spatialDensityIncrement, theoremOneInitialRealDensity] using
    regularity.bolIntegrand_spatial_translation_le hcover h (x, v)

/-- The same literal all-velocity initial increment is finite and its real
value has the exact positive-part source coefficient. The extended bound is
proved first, so no infinite essential supremum is collapsed by `toReal`. -/
theorem TheoremOneClassicalInitialRegularity.iSup_essSup_position_spatialDensityIncrement_finite_real_bound
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hcover : LatticeBallsCover d) (heta : eta₀ ≤ 2 * beta)
    (h : Boltzmann.Position d) :
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d ↦
      maxwellianWeight eta₀ (x, v) *
        ENNReal.ofReal |spatialDensityIncrement f₀ h x v|) volume) ≠ ⊤ ∧
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d ↦
      maxwellianWeight eta₀ (x, v) *
        ENNReal.ofReal |spatialDensityIncrement f₀ h x v|) volume).toReal ≤
      max B₀ 0 * ‖h‖ := by
  have hbound := regularity.iSup_essSup_position_spatialDensityIncrement_le hcover heta h
  have hfinite : ENNReal.ofReal B₀ * ENNReal.ofReal ‖h‖ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨ne_top_of_le_ne_top hfinite hbound, ?_⟩
  have hreal := ENNReal.toReal_mono hfinite hbound
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal', max_eq_left (norm_nonneg h)]
    using hreal

end

end Boltzmann.Statistical
