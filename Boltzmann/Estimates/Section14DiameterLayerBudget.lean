module

public import Boltzmann.Estimates.Section14DiameterComparisonConstant

/-! # P14.5: a numerical layer choice supplies the actual finite-sum ratio -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Filter Set
open scoped Topology ENNReal
noncomputable section

/-- A numerical threshold depending only on d,T,beta,R supplies the
actual positive-versus-zero class ratio <=1/2, uniformly whenever L*tau<=T.
It precedes the input, tree, diameter and layer index. Consumer: the finite
diameter approximation in P14.5, then P6.1/Theorem 1. -/
theorem section14_exists_large_diameter_layer_budget (d : ℕ) (T beta : ℝ) (R : ℝ≥0∞) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ tau : PositiveLayerWidth, (L : ℝ)*(tau.val : ℝ) ≤ T →
        4096*section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ) ≤ 1/2 := by
  let p : ℝ → ℝ := fun t => 4096*section14DiameterTreeConstant d T beta R * Real.sqrt t
  have continuous : Continuous p := by dsimp only [p]; fun_prop
  have atZero : p 0 < 1/2 := by simp [p]
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), p t < 1/2 := continuous.continuousAt.eventually (gt_mem_nhds atZero)
  obtain ⟨lower,upper,zero,subset⟩ := good.exists_Ioo_subset
  let delta := upper/2
  have deltaPositive : 0 < delta := half_pos zero.2
  obtain ⟨L₀,large⟩ := exists_nat_gt (max 0 (T/delta))
  have positive : 0 < L₀ := by exact_mod_cast (lt_of_le_of_lt (le_max_left 0 _) large)
  refine ⟨L₀,positive,?_⟩
  intro L hL tau budget
  have castLe : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have timeLe : T/delta < (L : ℝ) := (lt_of_le_of_lt (le_max_right _ _) large).trans_le castLe
  have layerPositive : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by exact_mod_cast positive) castLe
  have small : (tau.val : ℝ) < delta := by
    have Tsmall : T < delta*(L : ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ deltaPositive).mp timeLe
    nlinarith
  exact (subset ⟨zero.1.trans_le (NNReal.coe_nonneg _),
    small.trans (by dsimp only [delta]; linarith [zero.2])⟩).le

end
end Boltzmann.Molecule
