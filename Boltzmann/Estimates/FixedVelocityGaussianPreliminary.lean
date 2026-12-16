module

public import Boltzmann.Estimates.FixedVelocityDuhamelOfEssSup
public import Boltzmann.Estimates.CharacteristicGainUpperBound
public import Boltzmann.Estimates.GaussianGainReserve

/-!
# Original fixed-velocity Gaussian preliminary estimate

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual source bound (1.16) and Duhamel formula (A.6).
The original finite interval-classical solution is retained. For EVERY
fixed velocity, the genuine source/Fubini theorem supplies separate actual
gain/loss bounds at AE terminal position and AE integration time. Actual
time integrability is proved before FTC in the invoked gain-only upper bound.

The initial pointwise weighted cap is explicit. Spending a positive reserve
from b to beta gives the proved finite gain coefficient, uniform in incoming
velocity. Together these yield a uniform-in-admitted-time Gaussian cap at
each fixed velocity and AE position. The coefficient is finite before the
extended-to-real inverse used to rewrite the Gaussian conclusion.

No original pointwise evolved Maxwellian cap, spatial regularity, finite
ordinary norm, desired time integrability, or new representative is assumed.
The position exception may depend on target time and fixed velocity. No
common-all-velocity position event or all-position bound is inferred.
Zero target time and a singleton physical interval are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Boltzmann.Estimates
open scoped ENNReal

noncomputable section

/-- An explicit pointwise initial Maxwellian cap and the original source
essential cap give a finite, uniform weighted bound at every fixed velocity
and AE position, with the exact full-sphere gain-reserve coefficient. -/
theorem FiniteIntervalClassicalBoltzmannSolution.forall_velocity_ae_position_maxwellian_le_of_essSup_of_initial_bound
    {d : ℕ} {T A B₀ beta b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hgap : beta < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hinitial : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight b z * initial z ≤ ENNReal.ofReal B₀)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    (ENNReal.ofReal B₀ + ENNReal.ofReal T *
      gaussianGainReserveCoefficient A beta b d) ≠ ⊤ ∧
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight beta (x, v) * f t (x, v) ≤
        ENNReal.ofReal B₀ + ENNReal.ofReal T *
          gaussianGainReserveCoefficient A beta b d := by
  refine ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gaussianGainReserveCoefficient_ne_top hbeta A b)⟩, ?_⟩
  intro v
  filter_upwards
    [solution.forall_velocity_ae_position_ae_gain_loss_bound_of_essSup hd bound t ht v]
      with x hx
  have hb : 0 < b := hbeta.trans hgap
  have hupper := solution.le_transport_add_time_mul_gain_of_ae_gain_loss_bound t ht (x, v)
    (gaussianCollisionMajorant_ne_top A hb v)
    (gaussianCollisionFrequencyMajorant_ne_top A hb v)
    (hx.mono fun _ h ↦ h.1) (hx.mono fun _ h ↦ h.2)
  have hi : maxwellianWeight beta (x, v) * transportDensity t initial (x, v) ≤
      ENNReal.ofReal B₀ := by
    have hw : maxwellianWeight beta (x, v) ≤
        maxwellianWeight b (freeTransport (-t) (x, v)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hgap.le (sq_nonneg ‖v‖)
    exact (mul_le_mul' hw le_rfl).trans (hinitial (freeTransport (-t) (x, v)))
  calc
    maxwellianWeight beta (x, v) * f t (x, v) ≤
        maxwellianWeight beta (x, v) *
          (transportDensity t initial (x, v) +
            ENNReal.ofReal t * gaussianCollisionMajorant A b v) :=
      mul_le_mul' le_rfl hupper
    _ = maxwellianWeight beta (x, v) * transportDensity t initial (x, v) +
        ENNReal.ofReal t *
          (maxwellianWeight beta (x, v) * gaussianCollisionMajorant A b v) := by ring
    _ ≤ ENNReal.ofReal B₀ + ENNReal.ofReal t *
        gaussianGainReserveCoefficient A beta b d :=
      add_le_add hi (mul_le_mul' le_rfl
        (maxwellianWeight_mul_gaussianCollisionMajorant_le hgap x v))
    _ ≤ ENNReal.ofReal B₀ + ENNReal.ofReal T *
        gaussianGainReserveCoefficient A beta b d :=
      add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal ht.2) le_rfl)

/-- The same actual original density has a Gaussian cap with the displayed
finite coefficient. The inverse through its real value is used only after
the preceding theorem has proved coefficient finiteness. -/
theorem FiniteIntervalClassicalBoltzmannSolution.forall_velocity_ae_position_gaussian_le_of_essSup_of_initial_bound
    {d : ℕ} {T A B₀ beta b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hgap : beta < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (hinitial : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight b z * initial z ≤ ENNReal.ofReal B₀)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    (ENNReal.ofReal B₀ + ENNReal.ofReal T *
      gaussianGainReserveCoefficient A beta b d) ≠ ⊤ ∧
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f t (x, v) ≤
        (ENNReal.ofReal B₀ + ENNReal.ofReal T * gaussianGainReserveCoefficient A beta b d) *
          ENNReal.ofReal (Real.exp (-beta * ‖v‖ ^ 2)) := by
  obtain ⟨hfinite, hweighted⟩ :=
    solution.forall_velocity_ae_position_maxwellian_le_of_essSup_of_initial_bound
      hd hbeta hgap bound hinitial t ht
  refine ⟨hfinite, ?_⟩
  intro v
  filter_upwards [hweighted v] with x hx
  have hcap : maxwellianWeight beta (x, v) * f t (x, v) ≤
      ENNReal.ofReal
        (ENNReal.ofReal B₀ + ENNReal.ofReal T * gaussianGainReserveCoefficient A beta b d).toReal := by
    rwa [ENNReal.ofReal_toReal hfinite]
  have hgaussian := le_gaussian_of_maxwellian hcap
  simpa only [ENNReal.ofReal_toReal hfinite] using hgaussian

end

end Boltzmann.Kinetic
