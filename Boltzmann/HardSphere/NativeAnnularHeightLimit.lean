module

public import Boltzmann.HardSphere.NativeZeroHeightProfileLimit
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile
public import Boltzmann.HardSphere.NativeCentralHeightBound
public import Boltzmann.HardSphere.ActualOutputNormal

/-!
# The actual ambient height integral tends to the native equator profile


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the equator step following (9.43). This proves the outer
dominated-convergence step for the SAME continuous compact paired test
vanishing near zero velocity. The positive-offset radius cutoff, inverse
radius and actual native sphere-height density are kept literally.

The finite majorant is derived, not assumed: compact support has a compact
velocity projection, the test has a global bound, native perpendicular
sphere mass is constant by the actual reflection, and the annular lower
radius bounds the inverse radius. The central height-density bound is
valid also for dimension two and its genuine exponent -1/2.

The limit retains the native unnormalized perpendicular sphere. No
conditional-height law, source identity, input integrability, finite
ambient volume, measurable-profile or dominated-convergence premise is
added. This is not yet zero-offset incidence measure equality or its
extension from compact tests to arbitrary measurable tests.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeAnnularHeightLimit

open MeasureTheory Filter Set NativeSphereExactHeightLaw
open NativePerpendicularSphereProfile ActualOutputNormal
open scoped ENNReal Topology

noncomputable section

/-- The exact positive-offset ambient expression converges from positive
offsets to the inverse-radius-weighted native equator profile of the SAME
paired test. Every bound and measurability assertion is derived. -/
theorem tendsto_lintegral_positive_height_to_equator
    {d : ℕ} (hd : 2 ≤ d) (n0 : CollisionNormal d)
    {F : CollisionNormal d × Velocity d → ℝ}
    (hF : Continuous F) (hcompact : HasCompactSupport F)
    {a : ℝ} (ha : 0 < a)
    (vanishesNearZero : ∀ (n : CollisionNormal d) (z : Velocity d),
      ‖z‖ < a → F (n, z) = 0) :
    Tendsto (fun epsilon : ℝ =>
      ∫⁻ z : Velocity d in {z | epsilon < ‖z‖},
        ENNReal.ofReal (‖z‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            ∫⁻ theta : Metric.sphere
                (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
              ENNReal.ofReal (F
                (heightChart (outputNormal n0 0 z) (epsilon / ‖z‖) theta, z))
              ∂((volume : Measure
                (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫⁻ z : Velocity d, ENNReal.ofReal (‖z‖⁻¹) *
        ∫⁻ theta : Metric.sphere
            (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
          ENNReal.ofReal (F (heightChart (outputNormal n0 0 z) 0 theta, z))
          ∂((volume : Measure
            (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere))) := by
  classical
  let normal : Velocity d → CollisionNormal d := outputNormal n0 0
  let profile : Velocity d → ℝ → ℝ≥0∞ := fun z h =>
    ∫⁻ theta : Metric.sphere
        (0 : (Submodule.span ℝ {(normal z : Velocity d)})ᗮ) 1,
      ENNReal.ofReal (F (heightChart (normal z) h theta, z))
      ∂((volume : Measure (Submodule.span ℝ {(normal z : Velocity d)})ᗮ).toSphere)
  let weighted : ℝ → Velocity d → ℝ≥0∞ := fun epsilon z =>
    ENNReal.ofReal (‖z‖⁻¹) *
      ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
        profile z (epsilon / ‖z‖)
  let cut : ℝ → Velocity d → ℝ≥0∞ := fun epsilon =>
    {z : Velocity d | epsilon < ‖z‖}.indicator (weighted epsilon)
  let K : Set (Velocity d) := Prod.snd '' tsupport F
  have compactK : IsCompact K := hcompact.image continuous_snd
  have measurableK : MeasurableSet K := compactK.measurableSet
  obtain ⟨C, bounded⟩ := (hcompact.isCompact_range hF).bddAbove
  let mass : ℝ≥0∞ :=
    (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere univ
  have finiteMass : mass ≠ ∞ := measure_ne_top _ univ
  have sphereMass (n : CollisionNormal d) :
      (volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere univ = mass := by
    have same := (measurePreserving_perpendicularSphereReflection n0 n).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [Set.preimage_univ] using same.symm
  have profileBound (z : Velocity d) (h : ℝ) : profile z h ≤ ENNReal.ofReal C * mass := by
    calc
      profile z h ≤ ∫⁻ _theta : Metric.sphere
          (0 : (Submodule.span ℝ {(normal z : Velocity d)})ᗮ) 1,
          ENNReal.ofReal C
          ∂((volume : Measure (Submodule.span ℝ {(normal z : Velocity d)})ᗮ).toSphere) := by
        apply lintegral_mono
        intro theta
        exact ENNReal.ofReal_le_ofReal (bounded (mem_range_self _))
      _ = _ := by rw [lintegral_const, sphereMass]
  have profileZero (z : Velocity d) (zero : ∀ n : CollisionNormal d, F (n, z) = 0)
      (h : ℝ) : profile z h = 0 := by
    dsimp only [profile]
    simp only [zero, ENNReal.ofReal_zero, lintegral_zero]
  have outside (n : CollisionNormal d) (z : Velocity d) (hz : z ∉ K) : F (n, z) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro member
    exact hz ⟨(n, z), member, rfl⟩
  let profileTest : Velocity d × (CollisionNormal d × ℝ × CollisionNormal d) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (F (p.2.2.2, p.1))
  have testMeasurable : Measurable profileTest :=
    (hF.measurable.comp (measurable_snd.snd.snd.prodMk measurable_fst)).ennreal_ofReal
  have nativeProfile := measurable_parameterized_heightProfile testMeasurable
  have profileMeasurable (epsilon : ℝ) :
      Measurable (fun z : Velocity d => profile z (epsilon / ‖z‖)) := by
    have input : Measurable (fun z : Velocity d =>
        (z, (normal z, epsilon / ‖z‖))) :=
      measurable_id.prodMk ((measurable_outputNormal n0 0).prodMk (by fun_prop))
    have composed := nativeProfile.comp input
    change Measurable (fun z : Velocity d => profile z (epsilon / ‖z‖)) at composed
    exact composed
  have cutMeasurable (epsilon : ℝ) : Measurable (cut epsilon) := by
    have coefficient : Measurable (fun z : Velocity d =>
        ENNReal.ofReal (‖z‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
      fun_prop
    exact (coefficient.mul (profileMeasurable epsilon)).indicator
      (measurable_norm measurableSet_Ioi)
  let bound : ℝ≥0∞ := (ENNReal.ofReal (a⁻¹) * 2) * (ENNReal.ofReal C * mass)
  have finiteBound : bound ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finiteMass)
  have integrableBound : (∫⁻ z : Velocity d, K.indicator (fun _ => bound) z) ≠ ∞ := by
    rw [lintegral_indicator_const measurableK]
    exact ENNReal.mul_ne_top finiteBound compactK.measure_lt_top.ne
  have boundEventually : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      ∀ z : Velocity d, cut epsilon z ≤ K.indicator (fun _ => bound) z := by
    have small : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), epsilon < a / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < a / 2))
    filter_upwards [self_mem_nhdsWithin, small] with epsilon positive small
    intro z
    by_cases hzK : z ∈ K
    · rw [Set.indicator_of_mem hzK]
      by_cases hz : ‖z‖ < a
      · have zero := profileZero z (fun n => vanishesNearZero n z hz)
        simp only [cut, weighted, Set.indicator_apply, zero, mul_zero, ite_self]
        exact bot_le
      · have lower : a ≤ ‖z‖ := le_of_not_gt hz
        have normPositive : 0 < ‖z‖ := lt_of_lt_of_le ha lower
        by_cases active : epsilon < ‖z‖
        · change {z : Velocity d | epsilon < ‖z‖}.indicator (weighted epsilon) z ≤ bound
          rw [Set.indicator_of_mem (show z ∈ {z : Velocity d | epsilon < ‖z‖} from active)]
          have heightSmall : |epsilon / ‖z‖| ≤ 1 / 2 := by
            rw [abs_of_nonneg (div_nonneg (le_of_lt positive) (norm_nonneg z))]
            apply (div_le_iff₀ normPositive).2
            linarith
          have densityBound :
              ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) ≤ 2 := by
            simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal
              (NativeCentralHeightBound.native_height_density_le_two hd heightSmall)
          exact mul_le_mul'
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ ha lower)) densityBound)
            (profileBound z (epsilon / ‖z‖))
        · change {z : Velocity d | epsilon < ‖z‖}.indicator (weighted epsilon) z ≤ bound
          rw [Set.indicator_of_notMem (show z ∉ {z : Velocity d | epsilon < ‖z‖} from active)]
          exact bot_le
    · rw [Set.indicator_of_notMem hzK]
      have zero := profileZero z (fun n => outside n z hzK)
      simp only [cut, weighted, Set.indicator_apply, zero, mul_zero, ite_self, le_refl]
  have pointwise (z : Velocity d) : Tendsto (fun epsilon : ℝ => cut epsilon z)
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (‖z‖⁻¹) * profile z 0)) := by
    by_cases hz : ‖z‖ < a
    · have zero := profileZero z (fun n => vanishesNearZero n z hz)
      simpa only [cut, weighted, Set.indicator_apply, zero, mul_zero, ite_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞))
          (𝓝[>] (0 : ℝ)) (𝓝 0))
    · have normPositive : 0 < ‖z‖ := lt_of_lt_of_le ha (le_of_not_gt hz)
      have ratio : Tendsto (fun epsilon : ℝ => epsilon / ‖z‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [zero_div, id_eq] using
          ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).div_const ‖z‖).mono_left
            nhdsWithin_le_nhds
      have profileLimit : Tendsto (fun epsilon : ℝ => profile z (epsilon / ‖z‖))
          (𝓝[>] (0 : ℝ)) (𝓝 (profile z 0)) :=
        (NativeZeroHeightProfileLimit.tendsto_lintegral_heightProfile_zero (normal z) z hF).comp ratio
      have baseLimit : Tendsto (fun epsilon : ℝ => 1 - (epsilon / ‖z‖) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
        simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using
          ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))).sub (ratio.pow 2))
      have densityLimit : Tendsto (fun epsilon : ℝ =>
          ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2)))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
        have powerLimit := (Real.continuousAt_rpow_const (1 : ℝ)
          (((d : ℝ) - 3) / 2) (Or.inl one_ne_zero)).tendsto.comp baseLimit
        simpa only [Real.one_rpow, ENNReal.ofReal_one, Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto _).comp powerLimit
      have productLimit := ENNReal.Tendsto.mul densityLimit (Or.inl one_ne_zero)
        profileLimit (Or.inr ENNReal.one_ne_top)
      have weightedLimit : Tendsto (fun epsilon : ℝ => weighted epsilon z)
          (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (‖z‖⁻¹) * profile z 0)) := by
        simpa only [weighted, one_mul, mul_assoc] using
          ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (‖z‖⁻¹))
            productLimit (Or.inr ENNReal.ofReal_ne_top)
      apply weightedLimit.congr'
      have active : ∀ᶠ epsilon in 𝓝[>] (0 : ℝ), epsilon < ‖z‖ :=
        nhdsWithin_le_nhds (Iio_mem_nhds normPositive)
      filter_upwards [active] with epsilon hactive
      exact (Set.indicator_of_mem
        (show z ∈ {z : Velocity d | epsilon < ‖z‖} from hactive) (weighted epsilon)).symm
  have convergence := tendsto_lintegral_filter_of_dominated_convergence
    (μ := (volume : Measure (Velocity d))) (K.indicator (fun _ => bound))
    (Filter.Eventually.of_forall cutMeasurable)
    (boundEventually.mono fun _ h => Filter.Eventually.of_forall h)
    integrableBound (Filter.Eventually.of_forall pointwise)
  have same (epsilon : ℝ) : (∫⁻ z : Velocity d, cut epsilon z) =
      ∫⁻ z : Velocity d in {z | epsilon < ‖z‖}, weighted epsilon z :=
    lintegral_indicator (measurable_norm measurableSet_Ioi) _
  simpa only [same, weighted, profile, normal] using convergence

end

end Boltzmann.HardSphere.NativeAnnularHeightLimit
