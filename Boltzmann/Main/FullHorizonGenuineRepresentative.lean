module

public import Boltzmann.Main.ActualClassicalGradientRepresentative
public import Boltzmann.Main.SameRepresentativeTotalizedGradientNorm
public import Boltzmann.Main.FullHorizonSpatialDifferentiability
public import Boltzmann.Estimates.GenuineTimeJointSpatialGradient

/-!
# Full-horizon genuine spatial regularity of the original-source representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the original assumptions (1.16)--(1.17), and Appendix A.

The original-source representative is selected exactly once. Every existing
field is retained for that SAME q, including its actual finite classical
record, pointwise Duhamel with genuine time integrability, original initial
data, unit mass, and each-time/every-velocity spatial-AE equality to f.

The already proved literal totalized-gradient joint norm provides a fixed
finite numerical M, without asserting differentiability. The actual uniform
restart and finite-grid theorem then derives genuine spatial differentiability
everywhere on the entire supplied closed horizon, from the original initial
regularity. The original beta and SAME q are unchanged throughout.

Only afterward is the existing measurable canonical gradient field identified
everywhere with the true gradient and its Riesz derivative. The original-beta
joint ordinary Bol bound is consequently a genuine gradient bound. No derivative
continuity, evolving norm or differentiability premise is added. No original
exceptional values are identified pointwise, and this does not assert the
differentiated equation, general solution-class equivalence or complete (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The unchanged original inputs give ONE representative retaining all earlier
fields, now with genuine everywhere spatial differentiability on the full
closed horizon and a finite original-beta joint density/gradient norm. -/
theorem theoremOneClassical_exists_fullHorizon_genuine_gradient_bolRepresentative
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
    let M := theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d +
      (d : ℝ≥0∞) * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d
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
      (∀ s : {s : ℝ // s ∈ paperSolutionTimeInterval T}, ∀ v : Boltzmann.Velocity d,
        ∀ᵐ x : Boltzmann.Position d ∂volume,
          HasFDerivAt (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal)
            (fderiv ℝ (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal) x) x ∧
          HasGradientAt (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal)
            (timeJointSpatialGradient T q (s, (x, v))) x ∧
          timeJointSpatialGradient T q (s, (x, v)) =
            gradient (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal) x ∧
          Real.exp (beta * ‖v‖ ^ 2) * ‖timeJointSpatialGradient T q (s, (x, v))‖ ≤ (K : ℝ)) ∧
      M ≠ ⊤ ∧
      (∀ t ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
        DifferentiableAt ℝ (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1) ∧
      (∀ t ∈ paperSolutionTimeInterval T,
        bolNorm beta (q t) + bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
          ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖) ≤ M ∧
        (bolNorm beta (q t) + bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
          ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖)) ≠ ⊤ ∧
        bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
          ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖) ≠ ⊤) ∧
      ∀ s : {s : ℝ // s ∈ paperSolutionTimeInterval T}, ∀ z : Boltzmann.PhasePoint d,
        timeJointSpatialGradient T q (s, z) =
          gradient (fun x : Boltzmann.Position d ↦ (q s.1 (x, z.2)).toReal) z.1 ∧
        HasGradientAt (fun x : Boltzmann.Position d ↦ (q s.1 (x, z.2)).toReal)
          (timeJointSpatialGradient T q (s, z)) z.1 ∧
        (InnerProductSpace.toDual ℝ (Boltzmann.Position d))
            (timeJointSpatialGradient T q (s, z)) =
          fderiv ℝ (fun x : Boltzmann.Position d ↦ (q s.1 (x, z.2)).toReal) z.1 ∧
        ‖timeJointSpatialGradient T q (s, z)‖ =
          ‖fderiv ℝ (fun x : Boltzmann.Position d ↦ (q s.1 (x, z.2)).toReal) z.1‖ ∧
        Real.exp (beta * ‖z.2‖ ^ 2) * ‖timeJointSpatialGradient T q (s, z)‖ ≤ (K : ℝ) := by
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let K : ℝ≥0 := ⟨theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d,
    theoremOneAllVelocitySpatialIncrementCoefficient_nonneg beta T A B₀ d⟩
  let M := theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d +
    (d : ℝ≥0∞) * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d
  obtain ⟨hC, q, finiteQ, hqjoint, hprops, hqtime, hinitial, hduhamel, hAEgradient,
      hclassical, hgradientMeas, hgradientSpec⟩ :=
    theoremOneClassical_exists_classical_gradient_allVelocity_bolRepresentative
      f₀ solution hd hcover hbeta hT bound regularity
  have hqmeas (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : Measurable (q s) :=
    hqjoint.comp ((measurable_const : Measurable (fun _ : Boltzmann.PhasePoint d ↦
      (⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}))).prodMk measurable_id)
  let mild : IntervalMildBoltzmannSolution T f₀ q := {
    collision_finite := finiteQ
    initial_eq := hinitial
    integrand_intervalIntegrable := fun t ht z ↦ (hduhamel t ht z.2 z.1).1
    duhamel := fun t ht z ↦ (hduhamel t ht z.2 z.1).2 }
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d,
      ENNReal.mul_ne_top (by simp)
        (theoremOneSpatialIncrementBolCoefficient_ne_top beta T A B₀ d)⟩
  have hjoint (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
      bolNorm beta (q t) + bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
        ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖) ≤ M ∧
      (bolNorm beta (q t) + bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
        ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖)) ≠ ⊤ :=
    theoremOneClassical_sameRepresentative_totalized_jointBolNorm_le_and_ne_top
      (d := d) (beta := beta) (T := T) (A := A) (B₀ := B₀) (q := q)
      f₀ solution hd hcover hbeta hT bound regularity mild hqmeas
      (fun s hs ↦ (hprops s hs).2.1) (fun s hs ↦ (hprops s hs).2.2.1) hqtime ht
  have hsource : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      q s z ≤ ENNReal.ofReal C.toReal * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
    intro s hs z
    rw [ENNReal.ofReal_toReal (show C ≠ ⊤ from hC)]
    exact (hprops s hs).2.2.2.2.1 z
  have hdiff : ∀ t ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      DifferentiableAt ℝ (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1 :=
    classical_spatial_differentiable_on_of_uniform_joint_bound
      (d := d) (beta := beta) (T := T) (A := C.toReal) (M := M)
      (initial := (f₀ : NonnegativePhaseDensity d)) (q := q)
      hbeta hM hd hcover hclassical
      (fun s hs ↦ (hprops s hs).2.2.2.2.2.2.2)
      (fun s hs ↦ (hprops s hs).2.1) hsource (fun s hs ↦ (hjoint s hs).1)
      regularity.spatial_differentiable
  have hfield := timeJointSpatialGradient_genuine_spec_of_differentiable hqjoint hdiff
  refine ⟨hC, q, finiteQ, hqjoint, hprops, hqtime, hinitial, hduhamel, hAEgradient,
    hclassical, hgradientMeas, hgradientSpec, hM, hdiff, ?_, ?_⟩
  · intro t ht
    exact ⟨(hjoint t ht).1, (hjoint t ht).2, (ENNReal.add_ne_top.mp (hjoint t ht).2).2⟩
  · intro s z
    have hs := hfield.2 s z
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_⟩
    have hweighted := (hdiff s.1 s.2 z).hasFDerivAt.const_mul
      (Real.exp (beta * ‖z.2‖ ^ 2))
    have hle := hweighted.le_of_lipschitz ((hprops s.1 s.2).2.2.2.1 z.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hle
    rw [hs.2.2.2]
    exact hle

end

end Boltzmann.Main
