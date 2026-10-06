module

public import Boltzmann.Estimates.SpatialIncrementBolFiniteness
public import Boltzmann.Estimates.SpatialIncrementNormTimeMeasurable
public import Boltzmann.Estimates.SingularVolterra

/-!
# Finite preliminary ordinary increment norms and singular time integrability

Source: complete printed pages 188--189 of locked arXiv:2408.07818v3,
the actual local spatial-increment comparison and the half-singular time
kernel following (A.10). This is an integrability prerequisite, not the
Volterra inequality, its propagation conclusion or the gradient half of (A.5).

The SAME specified density has an ordinary density Bol norm bounded by a
finite extended constant. Exact spatial lattice-neighborhood multiplicity
gives a genuine finite bound for its literal absolute real increment norm.
The extended bound and its finiteness are proved BEFORE the real conversion.
Actual spatial and characteristic continuity give restricted time
measurability through the already proved increment-norm topology theorem.
The resulting real finite bound and restricted measurability then supply
the genuine half-singular-kernel product integrability.

There is no desired increment-norm finiteness, time integrability, increment
equation, propagation estimate, position-uniform-to-lattice summability step
or lowered final weight. The ordinary closed-cell/all-velocity norm, exact
covering premise and closed time carrier remain unchanged, including t = 0.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual ordinary increment norm is bounded and genuinely finite
before its exact nonnegative real bound is obtained. The bound uses the
finite Euclidean neighborhood of radius `‖h‖ + 2 * ((d : ℝ) + 1)`, not a global modulus. -/
theorem bolNorm_spatialDensityIncrement_finite_real_bounds_of_bolNorm_le
    {d : ℕ} {beta : ℝ} {q : NonnegativePhaseDensity d} {M : ℝ≥0∞}
    (hcover : LatticeBallsCover d) (hfinite : ∀ z : PhasePoint d, q z ≠ ⊤)
    (hM : M ≠ ⊤) (hnorm : bolNorm beta q ≤ M) (h : Position d) :
    let D := bolNorm beta (fun z : PhasePoint d ↦
      ENNReal.ofReal |spatialDensityIncrement q h z.1 z.2|)
    D ≤ ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ ‖h‖ + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) + 1) * M ∧
      D ≠ ⊤ ∧ 0 ≤ D.toReal ∧
        D.toReal ≤ ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ ‖h‖ + 2 * ((d : ℝ) + 1)} : ℝ) + 1) *
          M.toReal := by
  dsimp only
  have hbound := (bolNorm_spatialDensityIncrement_le_card_add_one_mul hcover hfinite h).trans
    (mul_le_mul' le_rfl hnorm)
  have hcoefficient :
      (((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ ‖h‖ + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) + 1) * M) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hM
  refine ⟨hbound, ne_top_of_le_ne_top hcoefficient hbound, ENNReal.toReal_nonneg, ?_⟩
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add] using ENNReal.toReal_mono hcoefficient hbound

/-- Genuine norm time measurability on the closed subtype gives the actual
restricted-volume scalar measurability needed for time integration. No
outside-time continuity or finite norm is asserted by this statement. -/
theorem aestronglyMeasurable_bolNorm_spatialDensityIncrement_toReal
    {d : ℕ} {T : ℝ} {eta : ℝ → ℝ} {q : TimeDependentDensity d}
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (q s (x, v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Position d) :
    AEStronglyMeasurable (fun s : ℝ ↦
      (bolNorm (eta s) (fun z : PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|)).toReal)
      (volume.restrict (Icc 0 T)) := by
  have hm := (measurable_spatialDensityIncrement_bolNorms_on_interval
    heta hspatial hchar h).2.1
  exact (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hm).aestronglyMeasurable

/-- A uniform finite ordinary density norm plus the SAME density's actual
spatial and characteristic continuity proves half-singular time integrability
of its actual ordinary increment norm. No desired increment bound or
integrability premise is supplied, and the exact weight schedule is retained. -/
theorem intervalIntegrable_halfSingularKernel_bolNorm_spatialDensityIncrement_of_bolNorm_le
    {d : ℕ} {T : ℝ} {eta : ℝ → ℝ} {q : TimeDependentDensity d} {M : ℝ≥0∞}
    (hcover : LatticeBallsCover d)
    (hfinite : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d, q s z ≠ ⊤)
    (hM : M ≠ ⊤) (hnorm : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (eta s) (q s) ≤ M)
    (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d ↦ (q s (x, v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (h : Position d) {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
      (bolNorm (eta s) (fun z : PhasePoint d ↦
        ENNReal.ofReal |spatialDensityIncrement (q s) h z.1 z.2|)).toReal) volume 0 t := by
  apply intervalIntegrable_halfSingularKernel_mul_of_bounded
    (aestronglyMeasurable_bolNorm_spatialDensityIncrement_toReal heta hspatial hchar h)
    (M := ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ ‖h‖ + 2 * ((d : ℝ) + 1)} : ℝ) + 1) * M.toReal)
    _ ht
  intro s hs
  exact (bolNorm_spatialDensityIncrement_finite_real_bounds_of_bolNorm_le
    hcover (hfinite s hs) hM (hnorm s hs) h).2.2

end

end Boltzmann.Estimates
