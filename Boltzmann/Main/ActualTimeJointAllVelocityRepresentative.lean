module

public import Boltzmann.Main.ActualAllVelocityBolRepresentative
public import Boltzmann.Estimates.CommonParameterRepresentativeMeasurable
public import Boltzmann.Estimates.AllVelocityRepresentativeTimeContinuity
public import Boltzmann.Main.TheoremOneMassNormalization

/-!
# One actual-source time-joint all-velocity representative family

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original finite interval-classical equation, source weight
2*beta, normalized initial density, JOINT initial density/spatial-gradient
bound, and explicit literal unit-lattice-ball cover are unchanged.

One spatially continuous representative is selected at each admitted
time. EVERY conclusion below concerns this SAME family. The selection is
not asserted measurable: genuine unmasked shrinking-ball averages of the
original jointly measurable weighted real density prove joint measurability
of the selected weighted real family on position times (time,velocity).
Finite-value inversion and exact positive Gaussian factors then give
joint measurability of the nonnegative family on the physical time subtype.

Each original velocity slice is preserved spatial-AE at each time, without
a common uncountable spatial event. Measurable spatial/velocity Fubini
gives phase-AE equality for mass transfer from the original proved unit
mass. The genuine finite pointwise Gaussian cap supplies actual physical
collision finiteness. The uniform weighted spatial Lipschitz estimate,
positive beta, and original characteristic continuity supply continuity
of this same family's real density along every characteristic.

Only the ambient notation extends the selected family by zero outside
the physical interval. No outside dynamics, representative equation,
Duhamel formula, original exceptional-point equality, gradient Bol bound,
complete (A.5), or Theorem 1 conclusion is asserted. Both endpoints and
the singleton physical interval are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

private theorem lipschitzWith_spatial_toReal_of_nonnegative_weight
    {d : ℕ} {q : NonnegativePhaseDensity d} {beta : ℝ} {K : ℝ≥0}
    (hbeta : 0 ≤ beta) (v : Boltzmann.Velocity d)
    (hlip : LipschitzWith K (fun x : Boltzmann.Position d =>
      Real.exp (beta * ‖v‖ ^ 2) * (q (x, v)).toReal)) :
    LipschitzWith K (fun x : Boltzmann.Position d => (q (x, v)).toReal) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hweighted := hlip.dist_le_mul x y
  have hdist : dist (Real.exp (beta * ‖v‖ ^ 2) * (q (x, v)).toReal)
      (Real.exp (beta * ‖v‖ ^ 2) * (q (y, v)).toReal) =
        Real.exp (beta * ‖v‖ ^ 2) * dist (q (x, v)).toReal (q (y, v)).toReal := by
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hdist] at hweighted
  have hone : 1 ≤ Real.exp (beta * ‖v‖ ^ 2) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hbeta (sq_nonneg ‖v‖))
  exact (le_mul_of_one_le_left (dist_nonneg) hone).trans hweighted

/-- The unchanged actual source constructs ONE jointly measurable family
with every-velocity spatial-AE equality, finite ordinary density norm,
true unit mass, physical collision finiteness and characteristic time
continuity. No desired family equation or measurability is an input. -/
theorem theoremOneClassical_exists_timeJoint_allVelocity_bolRepresentative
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
    C ≠ ⊤ ∧ ∃ q : TimeDependentDensity d,
      Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        Boltzmann.PhasePoint d => q p.1.1 p.2) ∧
      (∀ s ∈ paperSolutionTimeInterval T,
        (∀ z : Boltzmann.PhasePoint d, q s z ≠ ⊤) ∧
        (∀ v : Boltzmann.Velocity d, Continuous (fun x : Boltzmann.Position d => q s (x, v))) ∧
        (∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v)) ∧
        (∀ v : Boltzmann.Velocity d, LipschitzWith K
          (fun x : Boltzmann.Position d => Real.exp (beta * ‖v‖ ^ 2) * (q s (x, v)).toReal)) ∧
        (∀ z : Boltzmann.PhasePoint d, q s z ≤ C * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2))) ∧
        bolNorm beta (q s) ≤ theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d ∧
        bolNorm beta (q s) ≠ ⊤ ∧ totalMass (q s) = 1) ∧
      IntervalCollisionIntegralsFinite T q ∧
      (∀ w : Boltzmann.PhasePoint d,
        ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal) (paperSolutionTimeInterval T)) := by
  classical
  let I := {s : ℝ // s ∈ paperSolutionTimeInterval T}
  let C := ENNReal.ofReal B₀ + ENNReal.ofReal T *
    gaussianGainReserveCoefficient A (3 * beta / 2) (2 * beta) d
  let K : ℝ≥0 := ⟨theoremOneAllVelocitySpatialIncrementCoefficient beta T A B₀ d,
    theoremOneAllVelocitySpatialIncrementCoefficient_nonneg beta T A B₀ d⟩
  have hC : C ≠ ⊤ := (theoremOneClassical_reserved_forall_velocity_ae_weighted_preliminary
    f₀ solution hd hcover hbeta hT bound regularity).1
  have hexists (s : I) := theoremOneClassical_exists_measurable_allVelocity_bolRepresentative
    f₀ solution hd hcover hbeta hT bound regularity s.2
  choose Q hQmeas hQfinite hQcontinuous hQeq hQlip hQgaussian hQnorm hQnormfinite using hexists
  let q : TimeDependentDensity d := fun s =>
    if hs : s ∈ paperSolutionTimeInterval T then Q ⟨s, hs⟩ else fun _ => 0
  have hq_eq (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : q s = Q ⟨s, hs⟩ := by
    simp only [q, dite_eq_left hs]
  let F : Boltzmann.Position d × (I × Boltzmann.Velocity d) → ℝ := fun p =>
    Real.exp (beta * ‖p.2.2‖ ^ 2) * (f p.2.1.1 (p.1, p.2.2)).toReal
  let G : Boltzmann.Position d × (I × Boltzmann.Velocity d) → ℝ := fun p =>
    Real.exp (beta * ‖p.2.2‖ ^ 2) * (Q p.2.1 (p.1, p.2.2)).toReal
  have hcoordinates : Measurable (fun p : Boltzmann.Position d × (I × Boltzmann.Velocity d) =>
      (p.2.1, (p.1, p.2.2))) := by fun_prop
  have hweight : Measurable (fun p : Boltzmann.Position d × (I × Boltzmann.Velocity d) =>
      Real.exp (beta * ‖p.2.2‖ ^ 2)) := by fun_prop
  have hF : Measurable F := hweight.mul (solution.measurable_jointRealDensity.comp hcoordinates)
  have hG : Measurable G := by
    apply measurable_spatialRepresentative_of_forall_parameter_ae_eq
      (K := fun _ => K) hF
    · intro p
      exact hQlip p.1 p.2
    · intro p
      filter_upwards [hQeq p.1 p.2] with x hx
      exact congrArg (fun a : ℝ≥0∞ => Real.exp (beta * ‖p.2‖ ^ 2) * a.toReal) hx
  have hQreal : Measurable (fun p : I × Boltzmann.PhasePoint d => (Q p.1 p.2).toReal) := by
    have hc : Measurable (fun p : I × Boltzmann.PhasePoint d => (p.2.1, (p.1, p.2.2))) := by
      fun_prop
    have he : Measurable (fun p : I × Boltzmann.PhasePoint d =>
        Real.exp (-beta * ‖p.2.2‖ ^ 2)) := by fun_prop
    have hm := he.mul (hG.comp hc)
    convert hm using 1
    funext p
    change (Q p.1 p.2).toReal = Real.exp (-beta * ‖p.2.2‖ ^ 2) *
      (Real.exp (beta * ‖p.2.2‖ ^ 2) * (Q p.1 p.2).toReal)
    rw [← mul_assoc, ← Real.exp_add]
    simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hQjoint : Measurable (fun p : I × Boltzmann.PhasePoint d => Q p.1 p.2) := by
    have hm := hQreal.ennreal_ofReal
    simpa only [ENNReal.ofReal_toReal (hQfinite _ _)] using hm
  have hqjoint : Measurable (fun p : I × Boltzmann.PhasePoint d => q p.1.1 p.2) := by
    convert hQjoint using 1
    funext p
    rw [hq_eq p.1.1 p.1.2]
  have hmass (s : I) : totalMass (Q s) = 1 := by
    have hm : MeasurableSet {z : Boltzmann.PhasePoint d | Q s z = f s.1 z} :=
      measurableSet_eq_fun (hQmeas s) (solution.measurable_on_interval s.1 s.2)
    have hv : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
        ∀ᵐ x : Boltzmann.Position d ∂volume, Q s (x, v) = f s.1 (x, v) :=
      Filter.Eventually.of_forall (hQeq s)
    have hphase : Q s =ᵐ[volume] f s.1 := by
      rw [Boltzmann.phasePoint_volume_eq_prod]
      exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hv)
    exact (lintegral_congr_ae hphase).trans
      (theoremOneClassical_totalMass_eq_one f₀ solution hbeta bound s.2)
  have hqfinite : IntervalCollisionIntegralsFinite T q := by
    intro s hs z
    apply collisionIntegralsFinite_of_pointwise_gaussian C.toReal hbeta z.1 _ z.2
    intro v
    rw [ENNReal.ofReal_toReal hC, hq_eq s hs]
    exact hQgaussian ⟨s, hs⟩ (z.1, v)
  have hqtime (w : Boltzmann.PhasePoint d) :
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal) (paperSolutionTimeInterval T) := by
    apply solution.continuousOn_characteristic_realRepresentative_of_forall_velocity_ae_eq
      (q := fun s z => (q s z).toReal) (K := fun _ => K)
    · intro s hs v
      rw [hq_eq s hs]
      exact lipschitzWith_spatial_toReal_of_nonnegative_weight hbeta.le v (hQlip ⟨s, hs⟩ v)
    · intro s hs v
      rw [hq_eq s hs]
      exact (hQeq ⟨s, hs⟩ v).mono fun _ hx => congrArg ENNReal.toReal hx
  refine ⟨hC, q, hqjoint, ?_, hqfinite, hqtime⟩
  intro s hs
  rw [hq_eq s hs]
  exact ⟨hQfinite ⟨s, hs⟩, hQcontinuous ⟨s, hs⟩, hQeq ⟨s, hs⟩,
    hQlip ⟨s, hs⟩, hQgaussian ⟨s, hs⟩, hQnorm ⟨s, hs⟩,
    hQnormfinite ⟨s, hs⟩, hmass ⟨s, hs⟩⟩

end

end Boltzmann.Main
