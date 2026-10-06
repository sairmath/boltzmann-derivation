module

public import Boltzmann.Main.AllVelocityBolNormBridge

/-!
# The same representative's ordinary norm along the reserved schedule

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the exact norm (1.15) and the lattice summation after (A.10).

The original source already supplies an unweighted every-velocity
spatial-essential density bound at the reserved auxiliary weight, BEFORE
that weight is decreased to the final target beta. This module retains
that proved reserve and extends its uniform bound to zero horizon using
the exact original initial equality and JOINT initial regularity.

The ordinary/essential bridge is then applied to the SPECIFIED spatially
continuous representative at the actual reserved weight. Its spatial-AE
equality holds separately for EVERY velocity. No higher-weight summability
is inferred from a lower-weight norm plus a pointwise Gaussian cap; the
higher-weight norm is transferred from the proved original source bound.
The same finite coefficient is uniform over the exact closed time carrier.

This supplies a preliminary ordinary density bound for actual increment
evolution with a weight schedule still above beta. It proves neither an
O(shift) evolved increment bound, gradient propagation, full (A.5), nor
Theorem 1. No representative is selected again or silently substituted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Retain the original source's stronger reserved-weight spatial-essential
bound, uniformly up to the endpoint. The zero-horizon branch uses the
actual initial equality, not a real conversion of an infinite coefficient. -/
theorem theoremOneClassical_reserved_spatialEssential_density_tsum_le
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦
        bolIntegrand (theoremOneReservedWeight beta T t) (f t) (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d := by
  by_cases hzero : T = 0
  · have htzero : t = 0 := le_antisymm (ht.2.trans_eq hzero) ht.1
    subst t
    rw [solution.equation.initial_eq]
    have hordinary : (∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦
          bolIntegrand (theoremOneReservedWeight beta T 0) f₀ (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
          bolNorm (theoremOneReservedWeight beta T 0) f₀ := by
      simpa only [latticeExponentialWeight, neg_zero, zero_mul, Real.exp_zero,
        ENNReal.ofReal_one, one_mul] using
        tsum_weighted_iSup_essSup_position_le_bolNorm (d := d) (by norm_num : (0 : ℝ) ≤ 0)
          (theoremOneReservedWeight beta T 0) (f₀ : NonnegativePhaseDensity d)
    have hweight : theoremOneReservedWeight beta T 0 ≤ 2 * beta := by
      rw [(theoremOneReservedWeight_properties hbeta hT).2.1]
      linarith
    apply hordinary.trans
    apply (bolNorm_mono_beta hweight (f₀ : NonnegativePhaseDensity d)).trans
    apply ((le_add_right le_rfl).trans regularity.joint_bound).trans
    exact le_add_right le_rfl
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    apply (theoremOneClassical_reserved_spatialEssential_tsum_le_exp_of_pos
      f₀ solution hd hcover hbeta hTpos bound regularity ht).trans
    apply le_trans _ (le_add_left le_rfl)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)

/-- The SPECIFIED all-velocity continuous representative inherits a finite
ordinary density norm at the actual reserved weight, with one coefficient
uniform in admitted time. Exact spatial representation fields remain
explicit; no ordinary norm or higher-weight summability is a premise. -/
theorem theoremOneClassical_sameRepresentative_reserved_bolNorm_le_and_ne_top
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) (q : NonnegativePhaseDensity d)
    (hcontinuous : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ q (x, v)))
    (hequal : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      q (x, v) = f t (x, v)) :
    bolNorm (theoremOneReservedWeight beta T t) q ≤
        theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d ∧
      bolNorm (theoremOneReservedWeight beta T t) q ≠ ⊤ := by
  have hbound : bolNorm (theoremOneReservedWeight beta T t) q ≤
      theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d := by
    rw [bolNorm_eq_tsum_iSup_essSup_position_of_continuous_representative
      (theoremOneReservedWeight beta T t) (f t) q hcontinuous hequal]
    exact theoremOneClassical_reserved_spatialEssential_density_tsum_le
      f₀ solution hd hcover hbeta hT bound regularity ht
  exact ⟨hbound, ne_top_of_le_ne_top
    (theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d) hbound⟩

end

end Boltzmann.Main
