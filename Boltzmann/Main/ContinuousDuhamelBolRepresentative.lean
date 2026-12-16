module

public import Boltzmann.Main.TimeContinuousWeightedBolRepresentative
public import Boltzmann.Estimates.DuhamelAECongruence
public import Boltzmann.Estimates.PointwiseCandidateDuhamel
public import Boltzmann.Estimates.CommonVelocityDuhamel
public import Boltzmann.Estimates.WeightedBolTimeKernel

/-!
# One continuous Bol representative with genuine spatial AE Duhamel dynamics

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. ONE candidate is obtained from the existing continuous weighted
Bol-representative construction. All of its literal closed-time properties
are retained: phase equality, normalization, finite Gaussian values, spatial
Lipschitz control, characteristic continuity, ordinary cell/norm lower
semicontinuity, and measurable finite positive-localization auxiliary sums.

The ambient function is constructed from that SAME candidate by zero
extension, with exact equality on every admitted time explicitly displayed.
Its joint measurability and actual collision domain are proved. Genuine
AE collision/Duhamel congruence transfers the equation; pointwise Gaussian
decay and the actual uniform weight reserve supply every-point time
integrability and spatial Lipschitz continuity of its collision integral.
Spatial continuity then upgrades the formula to every position for AE
velocity at EACH target time. The same candidate's genuine characteristic
continuity and collision primitive continuity synchronize this to ONE
velocity event for ALL admitted target times and positions. Each positive
lattice scale also has actual half-singular time integrability.

No separately obtained existential witnesses are conjoined. The original
exceptional values and ordinary norms are not identified with this
candidate. No every-velocity Duhamel identity, outside dynamics, finite
unweighted Bol norm, or complete (A.5) is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory

private theorem spatial_upgrade_of_phase_ae
    {d : ℕ} {F G : Boltzmann.PhasePoint d → ℝ}
    (heq : F =ᵐ[volume] G)
    (hF : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ F (x, v)))
    (hG : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ G (x, v))) :
    ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ x : Boltzmann.Position d, F (x, v) = G (x, v) := by
  rw [Boltzmann.phasePoint_volume_eq_prod] at heq
  have hswap := (Measure.measurePreserving_swap
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := (volume : Measure (Boltzmann.Position d)))).quasiMeasurePreserving.ae heq
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with v hv
  exact fun x ↦ congrFun (Measure.eq_of_ae_eq hv (hF v) (hG v)) x

end Boltzmann.Estimates

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The SAME original-source continuous weighted-Bol candidate has a
proved ambient zero extension with actual every-point collision-time
integrability and spatial Duhamel equality at each target for AE velocity.
Its complete closed-time topology and localized-norm properties are retained. -/
theorem theoremOneClassical_exists_timeContinuous_weightedBol_spatialDuhamelRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∃ q : {s : ℝ // s ∈ Icc 0 T} → NonnegativePhaseDensity d,
      Measurable (fun p : {s : ℝ // s ∈ Icc 0 T} × Boltzmann.PhasePoint d ↦ q p.1 p.2) ∧
        (∀ s, q s =ᵐ[volume] f s.1) ∧
        (∀ s, totalMass (q s) = 1) ∧
        (∀ s, ∀ z : Boltzmann.PhasePoint d, q s z ≠ ⊤) ∧
        (∀ s, ∀ z : Boltzmann.PhasePoint d, q s z ≤ ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s.1 * ‖z.2‖ ^ 2))) ∧
        (∀ s, ∀ v : Boltzmann.Velocity d,
          LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
            Real.exp ((1 + 2 *
              (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                Real.sqrt Real.pi) ^ 2 * T)))
            (fun x : Boltzmann.Position d ↦
              Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2) *
                (q s (x, v)).toReal)) ∧
        (∀ s, ∀ x : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
          CollisionIntegralsFinite (q s) x v) ∧
        (∀ w : Boltzmann.PhasePoint d,
          Continuous (fun s : {s : ℝ // s ∈ Icc 0 T} ↦
            (q s (freeTransport s.1 w)).toReal)) ∧
        (∀ k : Fin d → ℤ, LowerSemicontinuous
          (fun s ↦ bolLocalSup (theoremOneDecreasingWeight beta T s.1) (q s) k)) ∧
        LowerSemicontinuous
          (fun s ↦ bolNorm (theoremOneDecreasingWeight beta T s.1) (q s)) ∧
        (∀ lambda : ℝ,
          LowerSemicontinuous (fun s ↦ ∑' k : Fin d → ℤ,
            ENNReal.ofReal (latticeExponentialWeight lambda k) *
              bolLocalSup (theoremOneDecreasingWeight beta T s.1) (q s) k) ∧
          Measurable (fun s ↦ (∑' k : Fin d → ℤ,
            ENNReal.ofReal (latticeExponentialWeight lambda k) *
              bolLocalSup (theoremOneDecreasingWeight beta T s.1) (q s) k).toReal) ∧
          (∀ s, (∑' k : Fin d → ℤ,
            ENNReal.ofReal (latticeExponentialWeight lambda k) *
              bolLocalSup (theoremOneDecreasingWeight beta T s.1) (q s) k) ≤
            (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) *
              ENNReal.ofReal A) ∧
          (0 < lambda → ∀ s, (∑' k : Fin d → ℤ,
            ENNReal.ofReal (latticeExponentialWeight lambda k) *
              bolLocalSup (theoremOneDecreasingWeight beta T s.1) (q s) k) ≠ ⊤)) ∧
        ∃ g : TimeDependentDensity d, ∃ finiteG : IntervalCollisionIntegralsFinite T g,
          (∀ s : {s : ℝ // s ∈ Icc 0 T}, g s.1 = q s) ∧
          Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦ g p.1 p.2) ∧
          (∀ s ∉ Icc 0 T, g s = 0) ∧
          (∀ t : ℝ, ∀ z : Boltzmann.PhasePoint d,
            IntervalIntegrable (intervalDuhamelIntegrand T g finiteG t z) volume 0 t) ∧
          (∀ t : ℝ, ∀ v : Boltzmann.Velocity d,
            LipschitzWith ((collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toNNReal *
              Real.toNNReal (2 * max B₀ 0 *
                Real.exp ((1 + 2 *
                  (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                    Real.sqrt Real.pi) ^ 2 * T)) * Real.toNNReal |t|)
              (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) *
                ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s)) ∧
          (∀ t ∈ Icc 0 T, ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
            (g t z).toReal = (transportDensity t f₀ z).toReal +
              ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t z s) ∧
          (∀ t ∈ Icc 0 T, ∀ᵐ v : Boltzmann.Velocity d ∂volume,
            ∀ x : Boltzmann.Position d,
              (g t (x, v)).toReal = (transportDensity t f₀ (x, v)).toReal +
                ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s) ∧
          (∀ᵐ v : Boltzmann.Velocity d ∂volume,
            ∀ t ∈ Icc 0 T, ∀ x : Boltzmann.Position d,
              (g t (x, v)).toReal = (transportDensity t f₀ (x, v)).toReal +
                ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s) ∧
          ∀ lambda : ℝ, 0 < lambda → ∀ t ∈ Icc 0 T,
            IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) *
              (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
                bolLocalSup (theoremOneDecreasingWeight beta T s) (g s) k).toReal)
              volume 0 t := by
  classical
  obtain ⟨q, hq, hqeq, hqmass, hqfinite, hqGaussian, hqLip, hqCollision,
      hqchar, hqcell, hqnorm, hqweighted⟩ :=
    theoremOneClassical_exists_timeContinuous_measurable_weightedBolRepresentative
      f₀ solution hcover hbeta hT bound regularity
  refine ⟨q, hq, hqeq, hqmass, hqfinite, hqGaussian, hqLip, hqCollision,
    hqchar, hqcell, hqnorm, hqweighted, ?_⟩
  let g : TimeDependentDensity d := fun s z ↦
    if hs : s ∈ Icc 0 T then q ⟨s, hs⟩ z else 0
  have hinside (s : ℝ) (hs : s ∈ Icc 0 T) : g s = q ⟨s, hs⟩ := by
    funext z
    exact dite_eq_left hs
  have houtside (s : ℝ) (hs : s ∉ Icc 0 T) : g s = 0 := by
    funext z
    exact dite_eq_right hs
  have hg : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦ g p.1 p.2) := by
    let domain : Set (ℝ × Boltzmann.PhasePoint d) := {p | p.1 ∈ Icc 0 T}
    have hdomain : MeasurableSet domain := measurableSet_Icc.preimage measurable_fst
    refine measurable_of_restrict_of_restrict_compl hdomain ?_ ?_
    · have coordinates : Measurable (fun p : domain ↦
          ((⟨p.1.1, p.2⟩ : {s : ℝ // s ∈ Icc 0 T}), p.1.2)) := by fun_prop
      convert hq.comp coordinates using 1
      funext p
      exact congrFun (hinside p.1.1 p.2) p.1.2
    · have hz : domainᶜ.domRestrict (fun p ↦ g p.1 p.2) = fun _ ↦ 0 := by
        funext p
        exact congrFun (houtside p.1.1 p.2) p.1.2
      rw [hz]
      exact measurable_const
  have hgjoint : Measurable
      (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d ↦
        g p.1.1 p.2) := hg.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hgeq (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : g s =ᵐ[volume] f s := by
    rw [hinside s hs]
    exact hqeq ⟨s, hs⟩
  have finiteG : IntervalCollisionIntegralsFinite T g := by
    intro s hs z
    rw [hinside s hs]
    exact hqCollision ⟨s, hs⟩ z.1 z.2
  have hGaussian (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
      (z : Boltzmann.PhasePoint d) : g s z ≤ ENNReal.ofReal A *
        ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2)) := by
    rw [hinside s hs]
    exact hqGaussian ⟨s, hs⟩ z
  have hLip (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (v : Boltzmann.Velocity d) :
      LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
        Real.exp ((1 + 2 *
          (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
            Real.sqrt Real.pi) ^ 2 * T)))
        (fun x : Boltzmann.Position d ↦
          Real.exp (theoremOneDecreasingWeight beta T s * ‖v‖ ^ 2) * (g s (x, v)).toReal) := by
    rw [hinside s hs]
    exact hqLip ⟨s, hs⟩ v
  have hδ : 0 < beta / (T + 1) := (theoremOneDecreasingWeight_properties hbeta hT).1
  have hreserve (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      beta + beta / (T + 1) ≤ theoremOneDecreasingWeight beta T s := by
    have hden : T + 1 ≠ 0 := by linarith
    have hcancel : (beta / (T + 1)) * (T + 1) = beta := div_mul_cancel₀ beta hden
    have hst : (beta / (T + 1)) * s ≤ (beta / (T + 1)) * T :=
      mul_le_mul_of_nonneg_left hs.2 hδ.le
    unfold theoremOneDecreasingWeight
    nlinarith
  have hGaussianBase (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
      (z : Boltzmann.PhasePoint d) :
      g s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) := by
    apply (hGaussian s hs z).trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hweight : beta ≤ theoremOneDecreasingWeight beta T s :=
      ((theoremOneDecreasingWeight_properties hbeta hT).2.2.1 s hs).1
    nlinarith [mul_le_mul_of_nonneg_right hweight (sq_nonneg ‖z.2‖)]
  have hcap (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
      (z : Boltzmann.PhasePoint d) :
      maxwellianWeight (theoremOneDecreasingWeight beta T s) z * g s z ≤ ENNReal.ofReal A := by
    have hcancel : maxwellianWeight (theoremOneDecreasingWeight beta T s) z *
        ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2)) = 1 := by
      rw [maxwellianWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    calc
      _ ≤ maxwellianWeight (theoremOneDecreasingWeight beta T s) z *
          (ENNReal.ofReal A * ENNReal.ofReal
            (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2))) :=
        mul_le_mul' le_rfl (hGaussian s hs z)
      _ = ENNReal.ofReal A *
          (maxwellianWeight (theoremOneDecreasingWeight beta T s) z *
            ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2))) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hIntegral := intervalIntegrable_intervalDuhamelIntegrand_of_pointwise_gaussian
    finiteG hgjoint hbeta hGaussianBase
  have hIntegralLip := lipschitzWith_weighted_intervalDuhamelIntegral_of_pointwise_spatial_lipschitz
    finiteG hgjoint hbeta hδ hreserve hcap hLip
  have hDuhamel (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
        (g t z).toReal = (transportDensity t f₀ z).toReal +
          ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t z s :=
    (solution.ae_duhamel_congr_density_of_essSup finiteG hgjoint
      (fun s hs ↦ (hgeq s hs).symm) (by positivity : 0 < 2 * beta) bound t ht).mono
        fun _ hz ↦ hz.2
  have hspatial (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ v : Boltzmann.Velocity d ∂volume, ∀ x : Boltzmann.Position d,
        (g t (x, v)).toReal = (transportDensity t f₀ (x, v)).toReal +
          ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s := by
    have hleft (v : Boltzmann.Velocity d) :
      Continuous (fun x : Boltzmann.Position d ↦ (g t (x, v)).toReal) := by
      have hc := (hLip t ht v).continuous.const_mul
        (Real.exp (theoremOneDecreasingWeight beta T t * ‖v‖ ^ 2))⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using hc
    have hinitial (v : Boltzmann.Velocity d) :
      Continuous (fun x : Boltzmann.Position d ↦ (transportDensity t f₀ (x, v)).toReal) := by
      have hc : Continuous (fun x : Boltzmann.Position d ↦ (f₀ (x, v)).toReal) :=
        continuous_iff_continuousAt.mpr fun x ↦ (regularity.spatial_differentiable (x, v)).continuousAt
      change Continuous (fun x : Boltzmann.Position d ↦ (f₀ (x + (-t) • v, v)).toReal)
      exact hc.comp (continuous_id.add continuous_const)
    have hcollision (v : Boltzmann.Velocity d) :
      Continuous (fun x : Boltzmann.Position d ↦
        ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t (x, v) s) := by
      have hc := (hIntegralLip t v).continuous.const_mul (Real.exp (beta * ‖v‖ ^ 2))⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using hc
    exact spatial_upgrade_of_phase_ae (hDuhamel t ht) hleft
      (fun v ↦ (hinitial v).add (hcollision v))
  have hchar (w : Boltzmann.PhasePoint d) :
      Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
        (g s.1 (freeTransport s.1 w)).toReal) := by
    change Continuous (fun s : {s : ℝ // s ∈ Icc 0 T} ↦
      (g s.1 (freeTransport s.1 w)).toReal)
    convert hqchar w using 1
    funext s
    rw [hinside s.1 s.2]
  have hcommon := ae_velocity_forall_time_forall_position_duhamel_of_characteristic_continuous
    finiteG hgjoint hbeta hT hGaussianBase hchar hspatial
  refine ⟨g, finiteG, fun s ↦ hinside s.1 s.2, hg, houtside,
    hIntegral, hIntegralLip, hDuhamel, hspatial, hcommon, ?_⟩
  intro lambda hlambda t ht
  have hmeas : Measurable (fun s : {s : ℝ // s ∈ Icc 0 T} ↦
      (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
        bolLocalSup (theoremOneDecreasingWeight beta T s.1) (g s.1) k).toReal) := by
    convert (hqweighted lambda).2.1 using 1
    funext s
    rw [hinside s.1 s.2]
  exact intervalIntegrable_halfSingularKernel_weightedBol_of_pointwise_gaussian
    hlambda hGaussian hmeas ht

end

end Boltzmann.Main
