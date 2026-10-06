module

public import Boltzmann.Main.ActualClassicalGradientRepresentative
public import Boltzmann.Main.SameRepresentativeTotalizedGradientNorm

/-!
# One actual representative with increment and totalized-gradient Bol bounds

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, original equation (1.13), actual norm (1.15), the JOINT initial
bound (1.17), and the derivative discussion after (A.10).

The unchanged original source produces ONE density q. Every field of the
existing classical/gradient representative theorem is retained for that SAME
witness, including its literal physical collision certificates, exact initial
data, every-point time-integrable Duhamel formula, characteristic-classical
solution, ordinary density norm, and jointly measurable canonical gradient
field with EACH-time EACH-velocity spatial-AE genuine derivative witnesses.

The actual mild record is rebuilt from those retained fields, without choosing
another representative. The proved original-source increment propagation and
the genuine coordinate-quotient/liminf bridge append uniform small-shift and
literal TOTALIZED-gradient ordinary Bol bounds at the ORIGINAL beta. The full
closed time interval includes zero horizon. The only numerical constants are
the already proved source coefficients, with the explicit gradient cost d.

The added numeric bound concerns mathlib's literal gradient, which is zero at
nondifferentiability points. It does NOT assert everywhere HasGradientAt, bound
the canonical limsup field at such points, prove the differentiated equation,
identify ordinary norms under AE equality, or complete classical (A.5). No old
property, source assumption, closed cell, velocity or gradient interpretation
is replaced or weakened.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- All existing classical representative fields and both new actual norm
bounds hold for ONE witness from only the unchanged original source. The
gradient norm is explicitly totalized; genuine derivative witnesses retain
their separate EACH-time EACH-velocity spatial-AE scope. -/
theorem theoremOneClassical_exists_increment_totalizedGradient_bolRepresentative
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
      (∀ s : {s : ℝ // s ∈ paperSolutionTimeInterval T}, ∀ v : Boltzmann.Velocity d,
        ∀ᵐ x : Boltzmann.Position d ∂volume,
          HasFDerivAt (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal)
            (fderiv ℝ (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal) x) x ∧
          HasGradientAt (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal)
            (timeJointSpatialGradient T q (s, (x, v))) x ∧
          timeJointSpatialGradient T q (s, (x, v)) =
            gradient (fun y : Boltzmann.Position d ↦ (q s.1 (y, v)).toReal) x ∧
          Real.exp (beta * ‖v‖ ^ 2) * ‖timeJointSpatialGradient T q (s, (x, v))‖ ≤ (K : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ h : Boltzmann.Position d, ‖h‖ ≤ 1 →
        bolNorm beta (fun z : Boltzmann.PhasePoint d ↦
          ENNReal.ofReal |spatialDensityIncrement (q t) h z.1 z.2|) ≤
            ENNReal.ofReal ‖h‖ * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d) ∧
      (∀ t ∈ Icc 0 T,
        bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
          ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖) ≤
            (d : ℝ≥0∞) * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d ∧
        bolNorm beta (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal
          ‖gradient (fun x : Boltzmann.Position d ↦ (q t (x, z.2)).toReal) z.1‖) ≠ ⊤) := by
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
  refine ⟨hC, q, finiteQ, hqjoint, hprops, hqtime, hinitial, hduhamel, hAEgradient,
    hclassical, hgradientMeas, hgradientSpec, ?_, ?_⟩
  · intro t ht h hh
    exact theoremOneClassical_sameRepresentative_beta_increment_le_of_nonneg
      f₀ solution hd hcover hbeta hT bound regularity mild hqmeas
      (fun s hs ↦ (hprops s hs).2.1)
      (fun s hs ↦ (hprops s hs).2.2.1) hqtime h hh ht
  · intro t ht
    exact theoremOneClassical_sameRepresentative_totalizedGradient_bolNorm_le_and_ne_top
      f₀ solution hd hcover hbeta hT bound regularity mild hqmeas
      (fun s hs ↦ (hprops s hs).2.1)
      (fun s hs ↦ (hprops s hs).2.2.1) hqtime ht

end

end Boltzmann.Main
