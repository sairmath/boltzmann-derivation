module

public import Boltzmann.Main.SameRepresentativeIncrementPropagation

/-!
# Closed-horizon and final-weight actual increment propagation

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, actual initial equality, norm (1.15), joint initial bound
(1.17), and the gradient argument following (A.10).

The positive-horizon SAME-q increment comparison is extended to the
literal singleton interval by its actual initial equality and the proved
LOCAL initial increment bound. No infinite zero-horizon collision
coefficient is treated as finite or used in a scalar evolution argument.
The displayed final numerical coefficient at zero horizon directly
dominates the true initial bound.

The reserved-weight estimate is then compared to the unchanged target
beta by the proved weight monotonicity. The density, spatial increment,
closed cells, all velocities and source hypotheses are unchanged.
No everywhere differentiability, differentiated equation, actual gradient
norm, full (A.5), or Theorem 1 is claimed by these increment statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Statistical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- At zero horizon the final numerical coefficient directly dominates
the actual local initial modulus. This argument uses no collision
coefficient finiteness or real conversion of such a coefficient. -/
theorem initialIncrementCoefficient_le_theoremOneSpatialIncrementBolCoefficient_zero
    (beta A B₀ : ℝ) (d : ℕ) :
    (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
        ENNReal.ofReal B₀ ≤
      theoremOneSpatialIncrementBolCoefficient beta 0 A B₀ d := by
  let F := (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
    ENNReal.ofReal B₀
  have hF : F ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have heq : theoremOneSpatialIncrementBolCoefficient beta 0 A B₀ d =
      ENNReal.ofReal (2 * F.toReal) := by
    simp only [F, theoremOneSpatialIncrementBolCoefficient, theoremOneFreeTransportCoefficient,
      ite_true, one_mul, mul_zero, Real.exp_zero, mul_one]
  rw [heq]
  change F ≤ _
  calc
    F = ENNReal.ofReal F.toReal := (ENNReal.ofReal_toReal hF).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := F)])

/-- The actual SAME-q reserved-weight increment estimate includes every
nonnegative horizon. The singleton case is exact initial data, and the
positive case uses the proved genuine Volterra/Gronwall propagation. -/
theorem theoremOneClassical_sameRepresentative_reserved_increment_le_of_nonneg
    {d : ℕ} {beta T A B₀ : ℝ} {f q : TimeDependentDensity d}
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (mild : IntervalMildBoltzmannSolution T f₀ q)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (spatial : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ q s (x, v)))
    (equal : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Boltzmann.Position d) (hh : ‖h‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    bolNorm (theoremOneReservedWeight beta T t) (fun z : Boltzmann.PhasePoint d ↦
      ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2|) ≤
        ENNReal.ofReal ‖h‖ * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d := by
  by_cases hzero : T = 0
  · subst T
    have htzero : t = 0 := le_antisymm ht.2 ht.1
    subst t
    rw [mild.initial_eq]
    have hweight : theoremOneReservedWeight beta 0 0 ≤ 2 * beta := by
      rw [(theoremOneReservedWeight_properties hbeta (by norm_num : (0 : ℝ) ≤ 0)).2.1]
      linarith
    have hlocal := regularity.bolNorm_spatialDensityIncrement_le_card_mul_norm
      hcover hweight h hh
    apply hlocal.trans
    rw [mul_assoc]
    apply mul_le_mul' le_rfl
    exact
      initialIncrementCoefficient_le_theoremOneSpatialIncrementBolCoefficient_zero beta A B₀ d
  · exact theoremOneClassical_sameRepresentative_bolNorm_spatialDensityIncrement_le
      f₀ solution hd hcover hbeta (lt_of_le_of_ne hT (Ne.symm hzero))
      bound regularity mild hq spatial equal hchar h hh ht

/-- The final target is the ORIGINAL beta, not a smaller substitute. The
same true increment estimate holds uniformly in all admitted times and
shifts of norm at most one, including a zero horizon. -/
theorem theoremOneClassical_sameRepresentative_beta_increment_le_of_nonneg
    {d : ℕ} {beta T A B₀ : ℝ} {f q : TimeDependentDensity d}
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (mild : IntervalMildBoltzmannSolution T f₀ q)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (spatial : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ q s (x, v)))
    (equal : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Boltzmann.Position d) (hh : ‖h‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    bolNorm beta (fun z : Boltzmann.PhasePoint d ↦
      ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2|) ≤
        ENNReal.ofReal ‖h‖ * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d := by
  apply (bolNorm_mono_beta
    ((theoremOneReservedWeight_properties hbeta hT).2.2.1 t ht).1 _).trans
  exact theoremOneClassical_sameRepresentative_reserved_increment_le_of_nonneg
    f₀ solution hd hcover hbeta hT bound regularity mild hq spatial equal hchar h hh ht

end

end Boltzmann.Main
