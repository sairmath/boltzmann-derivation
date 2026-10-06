module

public import Boltzmann.Main.ActualPointwiseAllVelocityBolRepresentative
public import Boltzmann.Estimates.SameRepresentativeClassical
public import Boltzmann.Estimates.TimeJointSpatialGradient

/-!
# One actual classical representative with a time-joint spatial gradient field

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the original equation (1.13), source assumptions (1.16)--(1.17),
and the density and gradient discussion surrounding (A.7)--(A.10).

The unchanged original source constructs ONE time-dependent density. Every
previously established field is retained for that same witness: joint
measurability on the literal closed time interval, every-velocity spatial-AE
equality to the original density, finite pointwise Gaussian control,
weighted spatial Lipschitz bounds, ordinary density Bol bound and finiteness,
unit mass, characteristic continuity, exact original initial data, actual
pointwise Duhamel with genuine time integrability, and spatial-AE derivative
witnesses. No representative is selected again or replaced during assembly.

The actual mild record is built from those retained fields. Gaussian and
spatial Lipschitz control, together with the same density's characteristic
continuity, give actual collision continuity before the within-interval FTC
bridge constructs the finite interval-classical solution for this SAME q.

The canonical coordinate-limit spatial field is jointly measurable on
closed-time-subtype times phase space. At EACH admitted time and EACH
velocity it is the actual Euclidean gradient on a genuine spatial-AE
event, with the exact weighted Lipschitz bound. No velocity-null mask or
common uncountable spatial event is used. This does not assert everywhere
spatial differentiability, a finite gradient Bol norm, the differentiated
equation, general weak/classical equivalence, or complete (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The original source yields ONE finite interval-classical representative,
retaining all pointwise-Duhamel and ordinary-density-Bol properties, with a
jointly measurable canonical field identified as its actual spatial gradient
at every time and velocity on the proved spatial-AE events. -/
theorem theoremOneClassical_exists_classical_gradient_allVelocity_bolRepresentative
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
      (∀ t ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
        HasFDerivAt (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal)
          (fderiv ℝ (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal) x) x ∧
        HasGradientAt (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal)
          (gradient (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal) x) x ∧
        Real.exp (beta * ‖v‖ ^ 2) *
          ‖gradient (fun y : Boltzmann.Position d ↦ (q t (y, v)).toReal) x‖ ≤ (K : ℝ)) ∧
      FiniteIntervalClassicalBoltzmannSolution T f₀ q ∧
      Measurable (timeJointSpatialGradient T q) ∧
      ∀ s : {s : ℝ // s ∈ paperSolutionTimeInterval T}, ∀ v : Boltzmann.Velocity d,
        ∀ᵐ x : Boltzmann.Position d ∂volume,
          HasFDerivAt (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal)
            (fderiv ℝ (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal) x) x ∧
          HasGradientAt (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal)
            (timeJointSpatialGradient T q (s, (x, v))) x ∧
          timeJointSpatialGradient T q (s, (x, v)) =
            gradient (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal) x ∧
          Real.exp (beta * ‖v‖ ^ 2) * ‖timeJointSpatialGradient T q (s, (x, v))‖ ≤ (K : ℝ) := by
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let K : ℝ≥0 := ⟨theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d,
    theoremOneAllVelocitySpatialIncrementCoefficient_nonneg beta T A B₀ d⟩
  obtain ⟨hC, q, finiteQ, hqjoint, hprops, hqtime, hinitial, hduhamel, hAEgradient⟩ :=
    theoremOneClassical_exists_pointwiseDuhamel_allVelocity_bolRepresentative
      f₀ solution hd hcover hbeta hT bound regularity
  have hqmeas (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : Measurable (q s) :=
    hqjoint.comp ((measurable_const : Measurable (fun _ : Boltzmann.PhasePoint d ↦
      (⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}))).prodMk measurable_id)
  have hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith K (fun x : Boltzmann.Position d ↦
        Real.exp (beta * ‖v‖ ^ 2) * (q s (x, v)).toReal) :=
    fun s hs ↦ (hprops s hs).2.2.2.1
  have hsource : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      q s z ≤ ENNReal.ofReal C.toReal * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
    intro s hs z
    rw [ENNReal.ofReal_toReal (show C ≠ ⊤ from hC)]
    exact (hprops s hs).2.2.2.2.1 z
  let mild : IntervalMildBoltzmannSolution T f₀ q := {
    collision_finite := finiteQ
    initial_eq := hinitial
    integrand_intervalIntegrable := fun t ht z ↦ (hduhamel t ht z.2 z.1).1
    duhamel := fun t ht z ↦ (hduhamel t ht z.2 z.1).2 }
  have hclassical : FiniteIntervalClassicalBoltzmannSolution T f₀ q :=
    mild.to_finiteIntervalClassical_of_pointwise_gaussian hqmeas hbeta hsource
      (fun s hs v ↦ lipschitzWith_density_toReal_of_weighted (hspatial s hs) v) hqtime
  exact ⟨hC, q, finiteQ, hqjoint, hprops, hqtime, hinitial, hduhamel, hAEgradient,
    hclassical, measurable_timeJointSpatialGradient hqjoint,
    forall_time_forall_velocity_ae_timeJointSpatialGradient_spec hspatial⟩

end

end Boltzmann.Main
