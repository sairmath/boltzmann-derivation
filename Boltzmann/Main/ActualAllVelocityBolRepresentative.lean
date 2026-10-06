module

public import Boltzmann.Main.OriginalAllVelocityIncrement
public import Boltzmann.Main.MeasurableAllVelocityRepresentative
public import Boltzmann.Main.AllVelocityBolNormBridge

/-!
# An actual-source all-velocity representative with finite ordinary density norm

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original finite interval-classical solution, original
essential weight 2*beta, JOINT initial density/Euclidean-gradient bound,
and explicit literal unit-lattice-ball cover remain unchanged.

The proved original all-velocity spatial-AE preliminary cap and increment
modulus discharge the genuine measurable Lipschitz representative theorem.
The weighted real representative is unweighted by the exact positive
Gaussian factor. Its equality with the ORIGINAL extended density is
proved separately at EVERY velocity, using actual density finiteness
before the inverse through toReal. No velocity slice is discarded.

For this SAME constructed nonnegative representative, spatial continuity
and the every-velocity AE equality give the exact ordinary/essential
closed-cell bridge. The actual unweighted original spatial-essential
density bound therefore gives its finite ordinary Bol density norm.
The initial regularity is not replaced by a desired evolved norm premise.

This is a construction for each admitted time, not an identification of
original exceptional point values. It does not yet give a time-coherent
equation, actual spatial-gradient Bol bound, complete (A.5), or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The unchanged actual source constructs a measurable, spatially
Lipschitz all-velocity representative with a genuinely finite ORDINARY
density Bol norm. Every output concerns the SAME q, and every generic
cap, increment and representation premise is proved inside this theorem. -/
theorem theoremOneClassical_exists_measurable_allVelocity_bolRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
      gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
    let K : ℝ≥0 := ⟨theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d,
      theoremOneAllVelocitySpatialIncrementCoefficient_nonneg beta T A B₀ d⟩
    ∃ q : NonnegativePhaseDensity d,
      Measurable q ∧
      (∀ z : Boltzmann.PhasePoint d, q z ≠ ⊤) ∧
      (∀ v : Boltzmann.Velocity d, Continuous (fun x : Boltzmann.Position d ↦ q (x, v))) ∧
      (∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
        q (x, v) = f t (x, v)) ∧
      (∀ v : Boltzmann.Velocity d, LipschitzWith K
        (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) * (q (x, v)).toReal)) ∧
      (∀ z : Boltzmann.PhasePoint d, q z ≤ C * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2))) ∧
      bolNorm beta q ≤ theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d ∧
      bolNorm beta q ≠ ⊤ := by
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let K : ℝ≥0 := ⟨theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d,
    theoremOneAllVelocitySpatialIncrementCoefficient_nonneg beta T A B₀ d⟩
  obtain ⟨hC, hreserved⟩ := theoremOneClassical_reserved_forall_velocity_ae_weighted_preliminary
    f₀ solution hd hcover hbeta hT bound regularity
  have hsource : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight beta (x, v) * f t (x, v) ≤ ENNReal.ofReal C.toReal := by
    intro v
    filter_upwards [hreserved t ht v] with x hx
    rw [ENNReal.ofReal_toReal (show C ≠ ⊤ from hC)]
    exact (mul_le_mul'
      (maxwellianWeight_mono_beta
        ((theoremOneReservedWeight_properties hbeta hT).2.2.1 t ht).1 (x, v)) le_rfl).trans hx
  have hincrement : ∀ h : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        maxwellianWeight beta (x, v) * ENNReal.ofReal |spatialDensityIncrement (f t) h x v| ≤
          ENNReal.ofReal (K : ℝ) * ENNReal.ofReal ‖h‖ :=
    fun h ↦ theoremOneClassical_forall_velocity_ae_position_spatialIncrement_modulus
      f₀ solution hd hcover hbeta hT bound regularity h ht
  obtain ⟨G, hGmeas, hGlip, hGeq, hGcap⟩ :=
    exists_measurable_forall_velocity_bounded_weighted_spatialLipschitz_representative
      (solution.measurable_on_interval t ht) hsource hincrement
  let q : NonnegativePhaseDensity d := fun z ↦
    ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2) * G z)
  have hqmeas : Measurable q := by
    have he : Measurable (fun z : Boltzmann.PhasePoint d ↦ Real.exp (-beta * ‖z.2‖ ^ 2)) := by fun_prop
    exact (he.mul hGmeas).ennreal_ofReal
  have hqcontinuous (v : Boltzmann.Velocity d) :
      Continuous (fun x : Boltzmann.Position d ↦ q (x, v)) :=
    ENNReal.continuous_ofReal.comp
      ((show Continuous (fun _ : Boltzmann.Position d ↦ Real.exp (-beta * ‖v‖ ^ 2))
        from continuous_const).mul (hGlip v).continuous)
  have hqeq (v : Boltzmann.Velocity d) :
      ∀ᵐ x : Boltzmann.Position d ∂volume, q (x, v) = f t (x, v) := by
    filter_upwards [hGeq v] with x hx
    change ENNReal.ofReal (Real.exp (-beta * ‖v‖ ^ 2) * G (x, v)) = _
    rw [hx, ← mul_assoc, ← Real.exp_add]
    simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    exact solution.ofReal_toReal t ht (x, v)
  have hweighted (z : Boltzmann.PhasePoint d) :
      Real.exp (beta * ‖z.2‖ ^ 2) * (q z).toReal = G z := by
    change Real.exp _ * (ENNReal.ofReal (Real.exp _ * G z)).toReal = _
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (hGcap z).1),
      ← mul_assoc, ← Real.exp_add]
    simp only [neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  have hqgaussian (z : Boltzmann.PhasePoint d) :
      q z ≤ C * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
    have hupper : G z ≤ C.toReal := by
      simpa only [max_eq_left ENNReal.toReal_nonneg] using (hGcap z).2
    calc
      q z ≤ ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2) * C.toReal) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hupper (Real.exp_nonneg _))
      _ = _ := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_toReal (show C ≠ ⊤ from hC), mul_comm]
  have hnorm := theoremOneClassical_bolNorm_continuous_representative_le_and_ne_top
    f₀ solution hd hcover hbeta hT bound regularity ht q hqcontinuous hqeq
  refine ⟨q, hqmeas, fun _ ↦ ENNReal.ofReal_ne_top, hqcontinuous, hqeq, ?_, hqgaussian, hnorm⟩
  intro v
  have hfun : (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) * (q (x, v)).toReal) =
      (fun x : Boltzmann.Position d ↦ G (x, v)) :=
    funext fun x ↦ hweighted (x, v)
  rw [hfun]
  exact hGlip v

end

end Boltzmann.Main
