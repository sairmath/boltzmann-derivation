module

public import Boltzmann.Estimates.IntervalDuhamelAE
public import Boltzmann.Kinetic.CollisionSpatialIncrement
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Actual spatial-translation differences of the AE Duhamel formula

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual characteristic equation and formula (A.6).
The existing essential Gaussian bound supplies the two actual time
integrabilities. A genuine measure-preserving position translation
transfers the shifted phase event before the two integrals are subtracted.

The resulting identity uses the original real density increment and
original collision operators with their physical finiteness certificates.
The interval extension remains zero outside the solution interval; the
physical identification is asserted only at admitted integration times.
The closed target interval includes time zero. Exceptional phase sets may
depend on the chosen target time and spatial shift.

No linearized equation, desired translation modulus, ordinary norm bound,
evolved spatial regularity, or separate time-integrability premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem ae_spatialTranslation {P : Boltzmann.PhasePoint d → Prop}
    (h : Boltzmann.Position d) (hP : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume, P (z.1 + h, z.2) := by
  rw [Boltzmann.phasePoint_volume_eq_prod] at hP ⊢
  have transported := (MeasureTheory.QuasiMeasurePreserving.prodMap
    (measurePreserving_add_right
      (volume : Measure (Boltzmann.Position d)) h).quasiMeasurePreserving
    (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure (Boltzmann.Velocity d)))).ae hP
  simpa only [Prod.map, id_eq] using transported

/-- At every admitted integration time, the difference is the actual
collision translation difference on the backward characteristic. -/
theorem intervalDuhamelIntegrand_spatial_sub_eq_collisionOperator
    (T : ℝ) (f : TimeDependentDensity d) (finite : IntervalCollisionIntegralsFinite T f)
    (t : ℝ) (z : Boltzmann.PhasePoint d) (h : Boltzmann.Position d)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
    intervalDuhamelIntegrand T f finite t (z.1 + h, z.2) s -
        intervalDuhamelIntegrand T f finite t z s =
      collisionOperator (f s) (z.1 - (t - s) • z.2 + h) z.2
        (finite s hs (z.1 - (t - s) • z.2 + h, z.2)) -
      collisionOperator (f s) (z.1 - (t - s) • z.2) z.2
        (finite s hs (z.1 - (t - s) • z.2, z.2)) := by
  rw [intervalDuhamelIntegrand_of_mem_eq_gain_sub_loss T f finite t _ s hs,
    intervalDuhamelIntegrand_of_mem_eq_gain_sub_loss T f finite t _ s hs]
  have position_eq : z.1 + h - (t - s) • z.2 = z.1 - (t - s) • z.2 + h := by
    abel
  simp only [position_eq, collisionOperator]

variable {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b : ℝ}

/-- The essential Gaussian bound supplies both time integrabilities and
the integrability of their actual spatial-translation difference. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_intervalIntegrable_spatialDuhamelDifference_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A) (t : ℝ) (h : Boltzmann.Position d) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      IntervalIntegrable
          (intervalDuhamelIntegrand T f solution.equation.collision_finite t (z.1 + h, z.2))
          volume 0 t ∧
      IntervalIntegrable
          (intervalDuhamelIntegrand T f solution.equation.collision_finite t z) volume 0 t ∧
      IntervalIntegrable (fun s ↦
        intervalDuhamelIntegrand T f solution.equation.collision_finite t (z.1 + h, z.2) s -
          intervalDuhamelIntegrand T f solution.equation.collision_finite t z s) volume 0 t := by
  have base := solution.ae_intervalIntegrable_duhamel_of_essSup hb bound t
  have shifted := ae_spatialTranslation h base
  filter_upwards [base, shifted] with z hz hzshift
  exact ⟨hzshift, hz, hzshift.sub hz⟩

/-- Subtract the two actual Duhamel identities after deriving their time
integrabilities. This holds at AE phase points for each chosen target and
shift, including the zero target time. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_spatialDensityIncrement_duhamel_of_essSup
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (h : Boltzmann.Position d) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      spatialDensityIncrement (f t) h z.1 z.2 =
        spatialDensityIncrement initial h (z.1 - t • z.2) z.2 +
          ∫ s in (0 : ℝ)..t,
            intervalDuhamelIntegrand T f solution.equation.collision_finite t (z.1 + h, z.2) s -
              intervalDuhamelIntegrand T f solution.equation.collision_finite t z s := by
  have base := solution.ae_duhamel_of_essSup hb bound t ht
  have shifted := ae_spatialTranslation h base
  filter_upwards
    [solution.ae_intervalIntegrable_spatialDuhamelDifference_of_essSup hb bound t h,
      base, shifted] with z hintegrable hz hzshift
  rw [intervalIntegral.integral_sub hintegrable.1 hintegrable.2.1]
  simp only [transportDensity_apply, freeTransport, neg_smul, ← sub_eq_add_neg] at hz hzshift
  have shifted_position_eq : z.1 + h - t • z.2 = z.1 - t • z.2 + h := by abel
  rw [shifted_position_eq] at hzshift
  unfold spatialDensityIncrement
  rw [hzshift, hz]
  ring

end

end Boltzmann.Kinetic
