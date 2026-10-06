module

public import Boltzmann.Main.ActualTimeJointAllVelocityRepresentative
public import Boltzmann.Estimates.SpatialGradientAE
public import Boltzmann.Main.OriginalPointwiseDuhamel

/-!
# One actual all-velocity Bol representative satisfying pointwise Duhamel

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original finite interval-classical source, original essential
weight 2*beta, JOINT initial actual Euclidean-gradient bound, normalized
initial datum and explicit literal unit-lattice-ball cover are unchanged.

ONE time-coherent family is obtained from the actual-source construction.
All its measurability, every-velocity spatial-AE equality, finite Gaussian,
weighted spatial Lipschitz, mass, ordinary density norm and characteristic
continuity properties are retained. Its actual physical collision domain
is the same domain used by the genuine time-L1 and Duhamel proof.

The pointwise Gaussian cap supplies the exact weighted cap before the
finite amplitude is reconstructed. Original-source time L1 and the actual
collision congruence precede FTC transfer. Spatial continuity of the actual
collision primitive then gives the formula at EVERY admitted time,
velocity and position. Zero-time Duhamel gives EXACT original initial data.
Every representation and evolution premise is discharged for this SAME q.

Rademacher separately gives genuine spatial-AE actual derivative and
Euclidean-gradient witnesses and their weighted cap at every velocity.
This does NOT assert everywhere spatial differentiability, a finite
gradient Bol norm, or the differentiated equation. Original exceptional
point values are not identified with q, and full (A.5), the general
source solution-class equivalence and Theorem 1 are not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The unchanged original source constructs ONE time-coherent, normalized,
finite ordinary-density-Bol representative with exact initial data and
actual Duhamel plus genuine time L1 at every admitted time and phase point.
Actual spatial derivative witnesses are retained only on their proved AE
events; no gradient Bol bound or original-pointwise equality is asserted. -/
theorem theoremOneClassical_exists_pointwiseDuhamel_allVelocity_bolRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
      gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
    let K : ℝ≥0 := ⟨theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d,
      theoremOneAllVelocitySpatialIncrementCoefficient_nonneg beta T A B₀ d⟩
    C ≠ ⊤ ∧ ∃ q : TimeDependentDensity d, ∃ finiteQ : IntervalCollisionIntegralsFinite T q,
      Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        Boltzmann.PhasePoint d ↦ q p.1.1 p.2) ∧
      (∀ s ∈ paperSolutionTimeInterval T,
        (∀ z : Boltzmann.PhasePoint d, q s z ≠ ⊤) ∧
        (∀ v : Boltzmann.Velocity d, Continuous (fun x : Boltzmann.Position d ↦ q s (x, v))) ∧
        (∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v)) ∧
        (∀ v : Boltzmann.Velocity d, LipschitzWith K
          (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) * (q s (x, v)).toReal)) ∧
        (∀ z : Boltzmann.PhasePoint d, q s z ≤ C * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2))) ∧
        bolNorm beta (q s) ≤ theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d ∧
        bolNorm beta (q s) ≠ ⊤ ∧ totalMass (q s) = 1) ∧
      (∀ w : Boltzmann.PhasePoint d,
        ContinuousOn (fun s : ℝ ↦ (q s (freeTransport s w)).toReal) (paperSolutionTimeInterval T)) ∧
      q 0 = (f₀ : NonnegativePhaseDensity d) ∧
      (∀ t ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d, ∀ x : Boltzmann.Position d,
        IntervalIntegrable (intervalDuhamelIntegrand T q finiteQ t (x, v)) volume 0 t ∧
          (q t (x, v)).toReal = (transportDensity t f₀ (x, v)).toReal +
            ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T q finiteQ t (x, v) s) ∧
      ∀ t ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
        HasFDerivAt (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal)
          (fderiv ℝ (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal) x) x ∧
        HasGradientAt (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal)
          (gradient (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal) x) x ∧
        Real.exp (beta * ‖v‖ ^ 2) *
          ‖gradient (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal) x‖ ≤ (K : ℝ) := by
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let K : ℝ≥0 := ⟨theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d,
    theoremOneAllVelocitySpatialIncrementCoefficient_nonneg beta T A B₀ d⟩
  obtain ⟨hC, q, hqjoint, hprops, hqcollision, hqtime⟩ :=
    theoremOneClassical_exists_timeJoint_allVelocity_bolRepresentative
      f₀ solution hd hcover hbeta hT bound regularity
  have hequal : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v) :=
    fun s hs ↦ (hprops s hs).2.2.1
  have hspatial : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith K (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) * (q s (x, v)).toReal) :=
    fun s hs ↦ (hprops s hs).2.2.2.1
  have hsource : ∀ s ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight beta z * q s z ≤ ENNReal.ofReal C.toReal := by
    intro s hs z
    rw [ENNReal.ofReal_toReal (show C ≠ ⊤ from hC)]
    calc
      maxwellianWeight beta z * q s z ≤ maxwellianWeight beta z *
          (C * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2))) :=
        mul_le_mul' le_rfl ((hprops s hs).2.2.2.2.1 z)
      _ = C := by
        rw [maxwellianWeight, mul_left_comm,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        simp only [neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  have hduhamel := theoremOneClassical_allVelocityRepresentative_pointwise_duhamel
    f₀ solution hd hbeta bound regularity hqcollision hqjoint hequal hsource hspatial
  have hinitial := theoremOneClassical_allVelocityRepresentative_initial_eq
    f₀ solution hd hbeta hT bound regularity hqcollision hqjoint hequal hsource hspatial
  refine ⟨hC, q, hqcollision, hqjoint, hprops, hqtime, hinitial, hduhamel, ?_⟩
  intro t ht
  exact forall_velocity_ae_spatial_hasFDerivAt_hasGradientAt_weighted_norm_le_of_lipschitz
    (hspatial t ht)

end

end Boltzmann.Main
