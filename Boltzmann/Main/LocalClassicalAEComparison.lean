module

public import Boltzmann.Kinetic.IntervalClassicalRestriction
public import Boltzmann.Main.TheoremOneClassicalUniqueness
public import Boltzmann.Kinetic.StandingBound

/-!
# Local comparison with an actual Gaussian-bounded classical solution

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the original essential Maxwellian hypothesis (1.16), joint
initial regularity (1.17), and Appendix A comparison argument.

Both specified solutions are restricted to the same closed local interval
without changing either ambient density. The constructed solution's
decreasing pointwise Gaussian cap supplies a fixed positive weight `b`.
The original essential bound and the original JOINT initial bound descend
to that same weight. The proved original-source uniqueness theorem is
then applied at comparison parameter `b / 2` and the maximum of the two
amplitudes. No every-velocity bound is inferred from the phase-essential
source hypothesis.

The conclusion is only spatial-AE equality at EACH admitted time and EVERY
fixed velocity. No common uncountable spatial event, equality at exceptional
positions, ordinary-norm transfer, or derivative transfer is asserted.
No evolved norm, derivative, equality, or new representative is assumed.
The zero local horizon is included; neither larger solution is remasked.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The supplied source solution and a specified same-initial Gaussian-bounded
classical solution agree locally in the exact every-velocity spatial-AE sense.
The comparison uses `b / 2`, not a stronger pointwise interpretation of the
original essential Maxwellian bound. -/
theorem theoremOneClassical_ae_eq_local_gaussian_solution
    {d : ℕ} {beta Told Tq R b c beta0 Aold Aq Bsrc : ℝ}
    {f q : TimeDependentDensity d}
    (f₀ : OneParticleProbabilityDensity d)
    (old : FiniteIntervalClassicalBoltzmannSolution Told f₀ f)
    (constructed : FiniteIntervalClassicalBoltzmannSolution Tq f₀ q)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hR : 0 ≤ R) (hRold : R ≤ Told) (hRq : R ≤ Tq)
    (hb : 0 < b) (hc : 0 ≤ c)
    (hendpoint : b ≤ beta0 - c * R) (hbeta0 : beta0 ≤ 2 * beta)
    (originalBound : maxwellianEssSupBound beta Aold f Told)
    (regularity : TheoremOneClassicalInitialRegularity beta Bsrc f₀)
    (actualCap : ∀ s ∈ paperSolutionTimeInterval Tq, ∀ z : Boltzmann.PhasePoint d,
      q s z ≤ ENNReal.ofReal Aq *
        ENNReal.ofReal (Real.exp (-(beta0 - c * s) * ‖z.2‖ ^ 2))) :
    ∀ t ∈ paperSolutionTimeInterval R, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, f t (x, v) = q t (x, v) := by
  have htwice : 2 * (b / 2) = b := by ring
  have hbsource : b ≤ 2 * beta :=
    (hendpoint.trans (sub_le_self _ (mul_nonneg hc hR))).trans hbeta0
  have hlower (s : ℝ) (hs : s ∈ paperSolutionTimeInterval R) :
      b ≤ beta0 - c * s :=
    hendpoint.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 hc) beta0)
  have boundF : maxwellianEssSupBound (b / 2) (max Aold Aq) f R := by
    intro s hs
    have hsold : s ∈ paperSolutionTimeInterval Told := ⟨hs.1, hs.2.trans hRold⟩
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ENNReal.ae_le_essSup
      (fun z : Boltzmann.PhasePoint d => maxwellianWeight (2 * beta) z * f s z)] with z hz
    rw [htwice]
    exact ((mul_le_mul' (maxwellianWeight_mono_beta hbsource z) le_rfl).trans
      (hz.trans (originalBound s hsold))).trans
      (ENNReal.ofReal_le_ofReal (le_max_left Aold Aq))
  have boundQ : maxwellianEssSupBound (b / 2) (max Aold Aq) q R := by
    apply maxwellianEssSupBound_of_sup
    intro s hs z
    have hsq : s ∈ paperSolutionTimeInterval Tq := ⟨hs.1, hs.2.trans hRq⟩
    have hgauss : q s z ≤ ENNReal.ofReal Aq *
        ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) :=
      (actualCap s hsq z).trans (mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (hlower s hs)) (sq_nonneg _)))))
    have hinverse : maxwellianWeight b z *
        ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) = 1 := by
      rw [maxwellianWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    rw [htwice]
    calc maxwellianWeight b z * q s z
        ≤ maxwellianWeight b z * (ENNReal.ofReal Aq *
            ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2))) := mul_le_mul' le_rfl hgauss
      _ = ENNReal.ofReal Aq * (maxwellianWeight b z *
            ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2))) := by ring
      _ = ENNReal.ofReal Aq := by rw [hinverse, mul_one]
      _ ≤ ENNReal.ofReal (max Aold Aq) := ENNReal.ofReal_le_ofReal (le_max_right Aold Aq)
  have regularityCmp : TheoremOneClassicalInitialRegularity (b / 2) Bsrc f₀ := by
    refine ⟨regularity.finite, regularity.spatial_differentiable, ?_⟩
    rw [htwice]
    exact (add_le_add (bolNorm_mono_beta hbsource f₀)
      (bolNorm_mono_beta hbsource
        (fun z => ENNReal.ofReal ‖theoremOneInitialSpatialDerivative f₀ z‖))).trans
      regularity.joint_bound
  exact theoremOneClassical_forall_velocity_ae_position_eq
    (beta := b / 2) (T := R) (A := max Aold Aq) (B₀ := Bsrc)
    f₀ (old.restrict_time hRold) (constructed.restrict_time hRq)
    hd hcover (by positivity) hR boundF boundQ regularityCmp

end

end Boltzmann.Main
