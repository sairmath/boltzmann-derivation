module

public import Boltzmann.Main.TheoremOneDecreasingWeight
public import Boltzmann.Estimates.FreeTransportBolNorm

/-!
# The actual initial free-transport term for the repaired Theorem-1 inputs

Source: complete locked arXiv:2408.07818v3 printed pages 5--7 and 188--189,
the joint initial density/spatial-gradient bound (1.17) and the free term
in (A.6). The original normalized initial density is transported by the
actual map at `-t`, and its ordinary Bol norm uses the explicit decreasing
weight schedule. No representative, ordinary supremum or lattice carrier
is replaced.

The density bound is derived from the actual joint bound after the exact
real-to-ENNReal norm identity. The gradient summand is not removed from
the input predicate, nor is a separate initial bound assumed. The finite
coefficient depends only on beta, T and dimension. Its zero-interval
branch is one; the positive branch includes one to cover time zero.

The Euclidean covering premise is explicit. All admitted times `0 ≤ t ≤ T`,
including both `t = 0` and `T = 0`, are covered. No solution regularity,
Maxwellian bound, collision estimate or evolved-density estimate is used.
This proves the actual free term, not the nonlinear propagation claim (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.Estimates
open scoped ENNReal

noncomputable section

/-- A uniform closed-time coefficient with only numerical source dependencies. -/
def theoremOneFreeTransportCoefficient (beta T : ℝ) (d : ℕ) : ℝ≥0∞ :=
  if T = 0 then 1 else
    1 + ENNReal.ofReal (Real.exp ((beta / (T + 1)) / (8 * T))) *
      dyadicBolLocalizationCoefficient ((beta / (T + 1)) / (8 * T)) d

/-- The explicit free-term coefficient is finite, including the singleton
time interval. No initial or evolving norm is used in its proof. -/
theorem theoremOneFreeTransportCoefficient_ne_top
    {beta T : ℝ} (hbeta : 0 < beta) (hT : 0 ≤ T) (d : ℕ) :
    theoremOneFreeTransportCoefficient beta T d ≠ ⊤ := by
  by_cases hzero : T = 0
  · simp only [theoremOneFreeTransportCoefficient, hzero, ite_true, ne_eq,
      ENNReal.one_ne_top, not_false_eq_true]
  · have hpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    simp only [theoremOneFreeTransportCoefficient, hzero, ite_false]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      freeTransport_bolNorm_coefficient_ne_top
        (theoremOneDecreasingWeight_properties hbeta hT).1 hpos⟩

/-- The actual initial free-transport density satisfies a uniform ordinary
Bol-norm bound from the original joint initial regularity input alone. -/
theorem theoremOneClassical_bolNorm_initial_freeTransport_le
    {d : ℕ} {beta T B₀ : ℝ} (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (f₀ : OneParticleProbabilityDensity d)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    bolNorm (theoremOneDecreasingWeight beta T t)
        (fun z ↦ f₀ (freeTransport (-t) z)) ≤
      theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀ := by
  have hjoint := regularity.joint_gradient_bound
  rw [regularity.bolNormReal_realDensity] at hjoint
  have hinitial : bolNorm (2 * beta) f₀ ≤ ENNReal.ofReal B₀ :=
    (le_add_of_nonneg_right bot_le).trans hjoint
  have hone : (1 : ℝ≥0∞) ≤ theoremOneFreeTransportCoefficient beta T d := by
    unfold theoremOneFreeTransportCoefficient
    split_ifs
    · exact le_rfl
    · exact le_add_of_nonneg_right bot_le
  by_cases hzero : t = 0
  · subst t
    calc
      _ = bolNorm (2 * beta) f₀ := by
        simp only [theoremOneDecreasingWeight, mul_zero, sub_zero, neg_zero, freeTransport_zero]
      _ ≤ ENNReal.ofReal B₀ := hinitial
      _ = 1 * ENNReal.ofReal B₀ := (one_mul _).symm
      _ ≤ _ := mul_le_mul' hone le_rfl
  · have hr : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
    have hTpos : 0 < T := hr.trans_le ht.2
    have hTzero : T ≠ 0 := ne_of_gt hTpos
    have hdecay : theoremOneDecreasingWeight beta T t - 2 * beta ≤
        -((beta / (T + 1)) * t) := by
      dsimp [theoremOneDecreasingWeight]
      exact le_of_eq (by ring)
    have hfree := bolNorm_freeTransport_le hcover
      (theoremOneDecreasingWeight_properties hbeta hT).1 hr ht.2 hdecay
      (f₀ : NonnegativePhaseDensity d)
    calc
      _ ≤ (ENNReal.ofReal (Real.exp ((beta / (T + 1)) / (8 * T))) *
          dyadicBolLocalizationCoefficient ((beta / (T + 1)) / (8 * T)) d) *
            bolNorm (2 * beta) f₀ := hfree
      _ ≤ (ENNReal.ofReal (Real.exp ((beta / (T + 1)) / (8 * T))) *
          dyadicBolLocalizationCoefficient ((beta / (T + 1)) / (8 * T)) d) *
            ENNReal.ofReal B₀ := mul_le_mul' le_rfl hinitial
      _ ≤ _ := by
        apply mul_le_mul' _ le_rfl
        simp only [theoremOneFreeTransportCoefficient, hTzero, ite_false]
        exact le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ 1 from bot_le)

end

end Boltzmann.Main
