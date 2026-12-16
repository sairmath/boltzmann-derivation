module

public import Boltzmann.Estimates.WeightedBolPreliminary
public import Boltzmann.Estimates.SpatialEssentialTimeLSC
public import Boltzmann.Estimates.SingularVolterra

/-!
# Finite localized spatial-essential sums with every velocity retained

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. Here every velocity remains outside the spatial essential
supremum over the literal closed Euclidean unit lattice cells.
A Gaussian bound at AE position for EACH velocity gives a quantitative
finite auxiliary sum at positive lattice scale. This is a strictly
different premise from a phase-essential Gaussian bound.

The actual original characteristic continuity also supplies time lower
semicontinuity of these weighted sums without spatial regularity.
Together these facts give genuine half-singular time integrability.
The finite preliminary constant may depend on the localization scale;
no uniform-scale evolution, finite unweighted norm, ordinary-supremum
identification, or uncountable intersection of spatial AE sets is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A genuine Gaussian cap at AE position for each velocity controls the
literal all-velocity spatial-essential local quantity at weaker weight. -/
theorem iSup_essSup_position_bolIntegrand_le_of_forall_velocity_ae_gaussian
    {d : ℕ} {beta b A : ℝ} (hbeta : beta ≤ b)
    {f : NonnegativePhaseDensity d}
    (hf : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f (x, v) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)))
    (k : Fin d → ℤ) :
    (⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand beta f (x, v))
      (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
        ENNReal.ofReal A := by
  apply iSup_le
  intro v
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_of_ae (hf v)] with x hx
  calc
    _ ≤ bolIntegrand b f (x, v) := bolIntegrand_mono_beta hbeta f (x, v)
    _ ≤ maxwellianWeight b (x, v) *
        (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) :=
      mul_le_mul' le_rfl hx
    _ = _ := by
      rw [maxwellianWeight, mul_left_comm,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]

/-- Exact quantitative auxiliary sum bound, without a finite unweighted
sum or an all-position Gaussian premise. -/
theorem tsum_weighted_iSup_essSup_position_le_of_forall_velocity_ae_gaussian
    {d : ℕ} {beta b A : ℝ} (hbeta : beta ≤ b) (lambda : ℝ)
    {f : NonnegativePhaseDensity d}
    (hf : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f (x, v) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ bolIntegrand beta f (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) *
        ENNReal.ofReal A := by
  rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun k ↦ mul_le_mul' le_rfl
    (iSup_essSup_position_bolIntegrand_le_of_forall_velocity_ae_gaussian hbeta hf k)

/-- Positive lattice scale gives finite preliminary sums while retaining
every velocity outside the spatial essential supremum. -/
theorem tsum_weighted_iSup_essSup_position_ne_top_of_forall_velocity_ae_gaussian
    {d : ℕ} {beta b A lambda : ℝ} (hbeta : beta ≤ b) (hlambda : 0 < lambda)
    {f : NonnegativePhaseDensity d}
    (hf : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f (x, v) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ bolIntegrand beta f (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≠ ⊤ :=
  tsum_latticeExponentialWeight_mul_ne_top hlambda _
    (iSup_essSup_position_bolIntegrand_le_of_forall_velocity_ae_gaussian hbeta hf)

/-- The actual localized all-velocity spatial-essential sums have genuine
half-singular time integrability from a uniform AE-spatial Gaussian cap
for every velocity and their exact restricted-time measurability. -/
theorem intervalIntegrable_halfSingularKernel_weightedSpatialEssential_of_forall_velocity_ae_gaussian
    {d : ℕ} {T A lambda : ℝ} {eta : ℝ → ℝ} {f : TimeDependentDensity d}
    (hlambda : 0 < lambda)
    (hsource : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        f s (x, v) ≤ ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-eta s * ‖v‖ ^ 2)))
    (hmeas : Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} ↦
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ⨆ v : Boltzmann.Velocity d, essSup
          (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s.1) (f s.1) (x, v))
          (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})).toReal))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ⨆ v : Boltzmann.Velocity d, essSup
          (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
          (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})).toReal)
      volume 0 t := by
  let C : ℝ≥0∞ :=
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) *
      ENNReal.ofReal A
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (summable_latticeExponentialWeight hlambda d).tsum_ofReal_ne_top ENNReal.ofReal_ne_top
  have hrestricted : AEStronglyMeasurable (fun s : ℝ ↦
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ⨆ v : Boltzmann.Velocity d, essSup
          (fun x : Boltzmann.Position d ↦ bolIntegrand (eta s) (f s) (x, v))
          (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})).toReal)
      (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hmeas).aestronglyMeasurable
  apply intervalIntegrable_halfSingularKernel_mul_of_bounded hrestricted (M := C.toReal) _ ht
  intro s hs
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact ENNReal.toReal_mono hC
    (tsum_weighted_iSup_essSup_position_le_of_forall_velocity_ae_gaussian
      (le_refl (eta s)) lambda (hsource s hs))

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory
open scoped ENNReal

noncomputable section

/-- Original characteristic continuity gives time lower semicontinuity
of the actual weighted all-velocity spatial-essential lattice sum,
including infinite values and every closed-time endpoint. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lowerSemicontinuous_tsum_weighted_iSup_essSup_position_on_interval
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T))
    (lambda : ℝ) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ⨆ v : Boltzmann.Velocity d, essSup
          (fun x : Boltzmann.Position d ↦ bolIntegrand (beta s.1) (f s.1) (x, v))
          (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) := by
  apply lowerSemicontinuous_tsum
  intro k
  exact (ENNReal.continuous_const_mul
    (a := ENNReal.ofReal (latticeExponentialWeight lambda k)) ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
      (solution.lowerSemicontinuous_iSup_essSup_position_on_interval beta hbeta k)
      (fun _ _ h ↦ mul_le_mul' le_rfl h)

/-- The actual original weighted spatial-essential sum is measurable
in time after taking its real value. No norm finiteness or evolved
spatial regularity is needed for this measurability statement. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_tsum_weighted_iSup_essSup_position_toReal_on_interval
    {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T))
    (lambda : ℝ) :
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        ⨆ v : Boltzmann.Velocity d, essSup
          (fun x : Boltzmann.Position d ↦ bolIntegrand (beta s.1) (f s.1) (x, v))
          (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})).toReal) :=
  ENNReal.measurable_toReal.comp
    (solution.lowerSemicontinuous_tsum_weighted_iSup_essSup_position_on_interval
      beta hbeta lambda).measurable

end

end Boltzmann.Kinetic
