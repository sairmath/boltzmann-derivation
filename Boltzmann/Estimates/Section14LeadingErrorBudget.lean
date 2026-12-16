module

public import Boltzmann.Basic.Definition16Sequences
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The actual equation (1.34) exponents absorb the leading errors in (14.27) -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Filter Set
open scoped Topology
noncomputable section

/-- One numerical diameter threshold absorbs the actual input replacement,
finite-diameter comparison and actual series tail into the paper's one-fifth
leading budget, simultaneously for all layers. The exponent gap is derived
from (1.34); neither a power gap nor an error allocation is assumed.
Consumer: (14.27), then positive-layer P6.1/Theorem 1. -/
theorem section14_exists_leading_error_budget (d L : ℕ) (hL : 0 < L) (C : ℝ) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
      ∀ previous : ℕ, previous+1 ≤ L →
        C*epsilon^(Boltzmann.layerTheta L d previous) + Real.sqrt epsilon + epsilon ≤
          epsilon^(Boltzmann.layerTheta L d (previous+1))/5 := by
  have positiveL : (0 : ℝ) < L := by exact_mod_cast hL
  have thetaSmall : Boltzmann.paperThetaZero d < 1/2 := by
    have bound : Boltzmann.paperThetaZero d ≤ (3 : ℝ)^(-1 : ℝ) := by
      unfold Boltzmann.paperThetaZero
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    norm_num at bound
    linarith
  have gap (previous : ℕ) : Boltzmann.layerTheta L d previous-Boltzmann.layerTheta L d (previous+1) =
      Boltzmann.paperThetaZero d/(10*(L : ℝ)) := by
    unfold Boltzmann.layerTheta Boltzmann.equation134Factor
    push_cast
    field_simp
    ring
  let F := fun (previous : Fin L) (epsilon : ℝ) =>
    C*epsilon^(Boltzmann.layerTheta L d previous.val-Boltzmann.layerTheta L d (previous.val+1)) +
      epsilon^((1/2 : ℝ)-Boltzmann.layerTheta L d (previous.val+1)) +
      epsilon^((1 : ℝ)-Boltzmann.layerTheta L d (previous.val+1))
  have small : ∀ᶠ epsilon : ℝ in 𝓝 0, ∀ previous : Fin L, F previous epsilon < 1/5 := by
    rw [Filter.eventually_all]
    intro previous
    have gapPositive : 0 < Boltzmann.layerTheta L d previous.val-Boltzmann.layerTheta L d (previous.val+1) := by
      rw [gap]
      exact div_pos (Boltzmann.paperThetaZero_pos d) (by positivity)
    have halfPositive : 0 < (1/2 : ℝ)-Boltzmann.layerTheta L d (previous.val+1) := by
      linarith [Boltzmann.layerTheta_le L d (previous.val+1)]
    have onePositive : 0 < (1 : ℝ)-Boltzmann.layerTheta L d (previous.val+1) := by linarith
    have decay : Tendsto (F previous) (𝓝 0) (𝓝 0) := by
      have first := (tendsto_id : Tendsto (fun epsilon : ℝ => epsilon) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero gapPositive
      have second := (tendsto_id : Tendsto (fun epsilon : ℝ => epsilon) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero halfPositive
      have third := (tendsto_id : Tendsto (fun epsilon : ℝ => epsilon) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero onePositive
      simpa only [mul_zero,zero_add,F,id_eq] using ((first.const_mul C).add second).add third
    exact decay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/5))
  obtain ⟨delta,positiveDelta,near⟩ := Metric.eventually_nhds_iff.mp small
  refine ⟨delta/2,half_pos positiveDelta,?_⟩
  intro epsilon positive bound previous inRange
  have distance : dist epsilon (0 : ℝ) < delta := by
    rw [Real.dist_eq,sub_zero,abs_of_pos positive]
    linarith
  have actual := (near distance ⟨previous,by omega⟩).le
  have factorization : C*epsilon^(Boltzmann.layerTheta L d previous) + Real.sqrt epsilon + epsilon =
      epsilon^(Boltzmann.layerTheta L d (previous+1))*F ⟨previous,by omega⟩ epsilon := by
    dsimp only [F]
    rw [mul_add,mul_add]
    have first : epsilon^(Boltzmann.layerTheta L d (previous+1)) *
        epsilon^(Boltzmann.layerTheta L d previous-Boltzmann.layerTheta L d (previous+1)) =
        epsilon^(Boltzmann.layerTheta L d previous) := by
      rw [← Real.rpow_add positive]
      congr 1
      ring
    have second : epsilon^(Boltzmann.layerTheta L d (previous+1)) *
        epsilon^((1/2 : ℝ)-Boltzmann.layerTheta L d (previous+1)) = Real.sqrt epsilon := by
      rw [← Real.rpow_add positive,add_sub_cancel,Real.sqrt_eq_rpow]
    have third : epsilon^(Boltzmann.layerTheta L d (previous+1)) *
        epsilon^((1 : ℝ)-Boltzmann.layerTheta L d (previous+1)) = epsilon := by
      rw [← Real.rpow_add positive,add_sub_cancel,Real.rpow_one]
    rw [mul_left_comm,first,second,third]
  rw [factorization]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left actual
    (Real.rpow_nonneg positive.le (Boltzmann.layerTheta L d (previous+1)))

end
end Boltzmann.Molecule
