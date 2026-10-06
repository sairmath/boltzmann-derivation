module

public import Boltzmann.Main.ReservedSpatialEssentialVolterra
public import Boltzmann.Estimates.WeightedLatticeLimit

/-!
# Removing localization from the actual-source spatial-essential density bound

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual lattice summation after (A.10). The proved scalar
comparison is independent of the positive auxiliary lattice scale.
Actual monotone convergence along reciprocal scales therefore recovers
the UNWEIGHTED every-velocity spatial-essential sum, including infinity
until it is bounded by the displayed finite source-dependent constant.

The original density, actual source equation, JOINT initial norm and
literal closed unit lattice cells are unchanged. Every velocity remains
outside spatial ESS. A proved weight comparison returns from the reserved
schedule to the original final target beta. The zero-horizon branch uses
the actual initial equality and JOINT initial bound, never an analytic
conversion of an infinite collision coefficient to zero.

This closes the stated spatial-essential DENSITY bound only. It does not
identify ordinary spatial suprema with spatial ESS, regularize every
original point value, propagate the actual gradient, prove full (A.5),
or prove Theorem 1. No finite unweighted sum is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The scale-independent actual-source comparison removes the auxiliary
weights LOSSLESSLY and bounds the unweighted all-velocity spatial-essential
sum on positive horizons. The actual weighted sums are finite before
their real comparisons are converted back to extended values. -/
theorem theoremOneClassical_reserved_spatialEssential_tsum_le_exp_of_pos
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 < T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand (theoremOneReservedWeight beta T t) (f t) (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      ENNReal.ofReal (2 * (theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀).toReal *
        Real.exp ((1 + 2 * (weightedSpatialCollisionCoefficient beta A (beta / (2 * (T + 1))) T d).toReal * Real.sqrt Real.pi) ^ 2 * t)) := by
  let L : (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand (theoremOneReservedWeight beta T t) (f t) (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
  change (∑' k : Fin d → ℤ, L k) ≤ _
  rw [← iSup_tsum_latticeExponentialWeight_reciprocal_mul L]
  apply iSup_le
  intro n
  let lambda : ℝ := 1 / ((n : ℝ) + 1)
  have hlambda : 0 < lambda := by dsimp [lambda]; positivity
  have hlambdaone : lambda ≤ 1 := by
    dsimp [lambda]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hp := theoremOneReservedWeight_properties hbeta hT.le
  obtain ⟨_hmeas, hbounded, _hintegrable⟩ :=
    theoremOneClassical_weightedSpatialEssential_preliminary
      f₀ solution hd hcover (by linarith : 0 < 3 * beta / 2)
      (by linarith : 3 * beta / 2 < 2 * beta) hT.le bound regularity
      (theoremOneReservedWeight beta T) hp.2.2.2.1.continuousOn
      (fun s hs ↦ (hp.2.2.1 s hs).2.1) lambda hlambda
  have hfinite : (∑' k : Fin d → ℤ,
      ENNReal.ofReal (latticeExponentialWeight lambda k) * L k) ≠ ⊤ :=
    (hbounded t ht).2
  have hreal := theoremOneClassical_reserved_weightedSpatialEssential_toReal_le_exp_of_pos
    f₀ solution hd hcover hbeta hT hlambda hlambdaone bound regularity ht
  calc
    _ = ENNReal.ofReal (∑' k : Fin d → ℤ,
        ENNReal.ofReal (latticeExponentialWeight lambda k) * L k).toReal :=
      (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- One finite numerical coefficient for all admitted times, including a
zero horizon. The extra initial term covers that endpoint branch; analytic
use of the collision coefficient on positive horizons is justified above. -/
def theoremOneSpatialEssentialDensityCoefficient (beta T A B₀ : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal B₀ + ENNReal.ofReal
    (2 * (theoremOneFreeTransportCoefficient beta T d * ENNReal.ofReal B₀).toReal *
      Real.exp ((1 + 2 * (weightedSpatialCollisionCoefficient beta A (beta / (2 * (T + 1))) T d).toReal * Real.sqrt Real.pi) ^ 2 * T))

/-- The displayed extended coefficient is genuinely finite. -/
theorem theoremOneSpatialEssentialDensityCoefficient_ne_top
    (beta T A B₀ : ℝ) (d : ℕ) :
    theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

/-- The ORIGINAL source now gives a uniform finite unweighted density
bound with EVERY velocity outside spatial ESS, at the original beta.
The zero-horizon case uses the actual original initial equality, and
the positive case uses genuine weighted evolution and weight removal.
This is not equality with the ordinary Bol norm. -/
theorem theoremOneClassical_spatialEssential_density_tsum_le
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand beta (f t) (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d := by
  by_cases hzero : T = 0
  · have htzero : t = 0 := le_antisymm (ht.2.trans_eq hzero) ht.1
    subst t
    rw [solution.equation.initial_eq]
    have hordinary : (∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ bolIntegrand beta f₀ (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
          bolNorm beta f₀ := by
      simpa only [latticeExponentialWeight, neg_zero, zero_mul, Real.exp_zero,
        ENNReal.ofReal_one, one_mul] using
        tsum_weighted_iSup_essSup_position_le_bolNorm (d := d) (by norm_num : (0 : ℝ) ≤ 0)
          beta (f₀ : NonnegativePhaseDensity d)
    apply hordinary.trans
    apply (bolNorm_mono_beta (by linarith : beta ≤ 2 * beta)
      (f₀ : NonnegativePhaseDensity d)).trans
    apply ((le_add_right le_rfl).trans regularity.joint_bound).trans
    exact le_add_right le_rfl
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    have hreserved := theoremOneClassical_reserved_spatialEssential_tsum_le_exp_of_pos
      f₀ solution hd hcover hbeta hTpos bound regularity ht
    have hweight := (theoremOneReservedWeight_properties hbeta hT).2.2.1 t ht
    have hmono : (∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand beta (f t) (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
        ∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand (theoremOneReservedWeight beta T t) (f t) (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply iSup_mono
      intro v
      exact essSup_mono_ae (Filter.Eventually.of_forall fun x ↦
        bolIntegrand_mono_beta hweight.1 (f t) (x, v))
    apply (hmono.trans hreserved).trans
    apply le_trans _ (le_add_left le_rfl)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)

/-- Actual unweighted every-velocity spatial-essential density finiteness
is now a conclusion of the original source hypotheses, not a preliminary
assumption or a real-valued conversion of an infinite norm. -/
theorem theoremOneClassical_spatialEssential_density_tsum_ne_top
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand beta (f t) (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≠ ⊤ :=
  ne_top_of_le_ne_top (theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d)
    (theoremOneClassical_spatialEssential_density_tsum_le
      f₀ solution hd hcover hbeta hT bound regularity ht)

end

end Boltzmann.Main
