module

public import Boltzmann.Estimates.Section14SameRepresentativeLayer

/-! # One large layer count supplies the actual Section 14 comparison budget -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Filter Set
open scoped Topology
noncomputable section

/-- A numerical layer threshold, depending only on d,T,beta,M, supplies all
actual series-comparison time conditions uniformly for every layer width
with L*tau<=T. In particular it applies to the paper's tau=T/L. It is
selected before the density, layer index and diameter. Consumer: P14.4's
SAME full-horizon representative, then P6.1/Theorem 1. -/
theorem section14_exists_large_layer_budget (d : ℕ) (T : ℝ) {beta : ℝ}
    (betaPositive : 0 < beta) (M : ℝ) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      beta ≤ 40 * (L : ℝ) ∧ ∀ tau : PositiveLayerWidth, (L : ℝ) * (tau.val : ℝ) ≤ T →
        (tau.val : ℝ) ≤ 1 ∧ (tau.val : ℝ) ≤ (9 * beta / 20) / 2 ∧
        4096 * (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) * M ≤ 1 / 2 ∧
        8 * M * (Estimates.collisionLocalizationMass ((9 * beta / 20) / 4) d).toReal *
          (3 + 4 / (9 * beta / 20)) * Real.sqrt (tau.val : ℝ) < 1 := by
  let p : ℝ → ℝ := fun t => 4096 * (section14FirstLayerTreeConstant d T beta * Real.sqrt t) * M
  let q : ℝ → ℝ := fun t => 8 * M * (Estimates.collisionLocalizationMass ((9 * beta / 20) / 4) d).toReal *
    (3 + 4 / (9 * beta / 20)) * Real.sqrt t
  have hp : Continuous p := by dsimp only [p]; fun_prop
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hp0 : p 0 < 1/2 := by simp [p]
  have hq0 : q 0 < 1 := by simp [q]
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 ∧ t < (9 * beta / 20) / 2 ∧ p t < 1/2 ∧ q t < 1 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1),
      gt_mem_nhds (by positivity : (0 : ℝ) < (9 * beta / 20) / 2),
      hp.continuousAt.eventually (gt_mem_nhds hp0), hq.continuousAt.eventually (gt_mem_nhds hq0)]
      with t h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨l,u,hzero,hsub⟩ := good.exists_Ioo_subset
  let delta := u/2
  have deltaPositive : 0 < delta := half_pos hzero.2
  obtain ⟨L₀,hlarge⟩ := exists_nat_gt (max 0 (max (beta/40) (T/delta)))
  have L₀Positive : 0 < L₀ := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left 0 _) hlarge : (0 : ℝ) < (L₀ : ℝ))
  refine ⟨L₀,L₀Positive,?_⟩
  intro L hL
  have castLe : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have betaLe : beta/40 < (L : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right 0 _)) hlarge) castLe
  have timeLe : T/delta < (L : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right 0 _)) hlarge) castLe
  refine ⟨by linarith,?_⟩
  intro tau budget
  have castPositive : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by exact_mod_cast L₀Positive) castLe
  have tauSmall : (tau.val : ℝ) < delta := by
    have Tsmall : T < delta * (L : ℝ) := by
      simpa only [mul_comm] using (div_lt_iff₀ deltaPositive).mp timeLe
    nlinarith
  have tauIn : (tau.val : ℝ) ∈ Ioo l u :=
    ⟨hzero.1.trans_le (NNReal.coe_nonneg _), tauSmall.trans (by dsimp only [delta]; linarith [hzero.2])⟩
  exact ⟨(hsub tauIn).1.le, (hsub tauIn).2.1.le, (hsub tauIn).2.2.1.le, (hsub tauIn).2.2.2⟩

end
end Boltzmann.Molecule
