module

public import Boltzmann.HardSphere.NativePerpendicularSphereProfile
public import Boltzmann.HardSphere.ActualOutputNormal
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Topology.Order.Compact

/-!
# The actual right-hand native zero-offset incidence measure


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the equator step following (9.43). The right incidence
measure is independently defined as a genuine pushforward. Its source is
ambient velocity volume weighted by ofReal of the inverse norm, times
the native perpendicular sphere at one fixed reference normal. The
actual measurable reflection transports that sphere to the perpendicular
sphere at the totalized output direction, with native coefficient one.

The complete paired test is retained in the integral formula, including
infinite values. Compact sets away from zero velocity have finite mass:
compactness derives a positive lower velocity radius and a finite upper
radius, and the resulting native weighted ball bound is finite. The
zero-velocity fiber has zero mass directly from the density at zero.

No total-mass, profile-bound, integrability or left/right measure identity
is assumed. This file does not assert equator reciprocity or a prescribed-
height conditional law. The intrinsic sphere keeps its native measure,
including the unnormalized two-point sphere in dimension two.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeZeroOffsetRightMeasure

open MeasureTheory Set ActualOutputNormal NativePerpendicularSphereProfile
open MeasurableNormalReflection
open scoped ENNReal

noncomputable section

/-- The actual reflected perpendicular unit vector and the unchanged
ambient velocity, on one fixed native reference-sphere carrier. -/
def rightIncidenceMap {d : ℕ} (n0 : CollisionNormal d)
    (p : Velocity d × Metric.sphere
      (0 : (Submodule.span ℝ {(n0 : Velocity d)})ᗮ) 1) :
    CollisionNormal d × Velocity d :=
  (⟨((perpendicularSphereReflection n0 (outputNormal n0 0 p.1) p.2 :
      (Submodule.span ℝ {(outputNormal n0 0 p.1 : Velocity d)})ᗮ) : Velocity d), by
      simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe] using
        (perpendicularSphereReflection n0 (outputNormal n0 0 p.1) p.2).property⟩, p.1)

/-- Joint Borel measurability uses the actual reflection, not a continuous
frame or an assumed measurable family of perpendicular measures. -/
theorem measurable_rightIncidenceMap {d : ℕ} (n0 : CollisionNormal d) :
    Measurable (rightIncidenceMap n0) := by
  let K := (Submodule.span ℝ {(n0 : Velocity d)})ᗮ
  let S := Metric.sphere (0 : K) 1
  have input : Measurable (fun p : Velocity d × S =>
      (outputNormal n0 0 p.1, (p.2 : K))) :=
    ((measurable_outputNormal n0 0).comp measurable_fst).prodMk
      measurable_snd.subtype_val
  have reflected := (measurable_perpendicularReflection n0).comp input
  have normalMeasurable : Measurable
      (fun p : Velocity d × S => (rightIncidenceMap n0 p).1) := by
    apply Measurable.subtype_mk
    exact reflected
  exact normalMeasurable.prodMk measurable_fst

/-- A genuine paired incidence pushforward with inverse-radius ambient
density and the unnormalized native reference perpendicular sphere. -/
def rightIncidenceMeasure {d : ℕ} (n0 : CollisionNormal d) :
    Measure (CollisionNormal d × Velocity d) :=
  (((volume : Measure (Velocity d)).withDensity
      (fun z : Velocity d => ENNReal.ofReal (‖z‖⁻¹))).prod
        ((volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere)).map
    (rightIncidenceMap n0)

/-- The pushforward integrates the SAME arbitrary measurable paired test
as the literal inverse-radius/native-equator expression. -/
theorem lintegral_rightIncidenceMeasure
    {d : ℕ} (n0 : CollisionNormal d)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rightIncidenceMeasure n0) =
      ∫⁻ z : Velocity d, ENNReal.ofReal (‖z‖⁻¹) *
        ∫⁻ theta : Metric.sphere
            (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
          F (⟨((theta : (Submodule.span ℝ
              {(outputNormal n0 0 z : Velocity d)})ᗮ) : Velocity d), by
              simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                using theta.property⟩, z)
          ∂((volume : Measure
            (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere) := by
  have testMeasurable : Measurable (fun p : Velocity d × Metric.sphere
      (0 : (Submodule.span ℝ {(n0 : Velocity d)})ᗮ) 1 => F (rightIncidenceMap n0 p)) := by
    simpa only [Function.comp_def] using hF.comp (measurable_rightIncidenceMap n0)
  have densityMeasurable :
      Measurable (fun z : Velocity d => ENNReal.ofReal (‖z‖⁻¹)) := by
    fun_prop
  have profileMeasurable := testMeasurable.lintegral_prod_right'
    (ν := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere)
  rw [rightIncidenceMeasure, lintegral_map hF (measurable_rightIncidenceMap n0),
    lintegral_prod _ testMeasurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ densityMeasurable
      profileMeasurable]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (‖z‖⁻¹) * _ = ENNReal.ofReal (‖z‖⁻¹) * _
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (‖z‖⁻¹) * value)
  exact (MeasurePreserving.lintegral_map_equiv
    (fun theta : Metric.sphere
        (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1 =>
      F (⟨((theta : (Submodule.span ℝ
          {(outputNormal n0 0 z : Velocity d)})ᗮ) : Velocity d), by
          simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
            using theta.property⟩, z))
    (perpendicularSphereReflection n0 (outputNormal n0 0 z))
    (measurePreserving_perpendicularSphereReflection n0 (outputNormal n0 0 z))).symm

/-- Every compact paired set avoiding zero velocity has finite incidence
mass. Both annular radii are derived from the actual compact projection. -/
theorem rightIncidenceMeasure_compact_lt_top
    {d : ℕ} (n0 : CollisionNormal d)
    {C : Set (CollisionNormal d × Velocity d)} (hC : IsCompact C)
    (avoidsZero : C ⊆ {p | p.2 ≠ 0}) :
    rightIncidenceMeasure n0 C < ∞ := by
  let K : Set (Velocity d) := Prod.snd '' C
  let mu : Measure (Velocity d) := (volume : Measure (Velocity d)).withDensity
    (fun z : Velocity d => ENNReal.ofReal (‖z‖⁻¹))
  let sigma := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere
  have compactK : IsCompact K := hC.image continuous_snd
  have positive (z : Velocity d) (hz : z ∈ K) : 0 < ‖z‖ := by
    rcases hz with ⟨p, hp, rfl⟩
    exact norm_pos_iff.mpr (avoidsZero hp)
  obtain ⟨a, ha, lower⟩ :=
    compactK.exists_forall_le' continuous_norm.continuousOn positive
  obtain ⟨R, _hR, upper⟩ := compactK.isBounded.exists_pos_norm_le
  have inBall : K ⊆ Metric.closedBall (0 : Velocity d) R := by
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using upper z hz
  have finiteProjection : mu K < ∞ := by
    rw [show mu = (volume : Measure (Velocity d)).withDensity
      (fun z : Velocity d => ENNReal.ofReal (‖z‖⁻¹)) from rfl,
      withDensity_apply _ compactK.measurableSet]
    calc
      (∫⁻ z : Velocity d in K, ENNReal.ofReal (‖z‖⁻¹)) ≤
          ∫⁻ _z : Velocity d in K, ENNReal.ofReal (a⁻¹) :=
        setLIntegral_mono' compactK.measurableSet (fun z hz =>
          ENNReal.ofReal_le_ofReal (inv_anti₀ ha (lower z hz)))
      _ = ENNReal.ofReal (a⁻¹) * (volume : Measure (Velocity d)) K :=
        setLIntegral_const K _
      _ ≤ ENNReal.ofReal (a⁻¹) *
          (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) R) :=
        mul_le_mul' (le_refl _) (measure_mono inBall)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  have contained : rightIncidenceMap n0 ⁻¹' C ⊆ K ×ˢ Set.univ := by
    intro p hp
    exact ⟨⟨rightIncidenceMap n0 p, hp, rfl⟩, Set.mem_univ _⟩
  calc
    rightIncidenceMeasure n0 C =
        mu.prod sigma (rightIncidenceMap n0 ⁻¹' C) :=
      Measure.map_apply (measurable_rightIncidenceMap n0) hC.measurableSet
    _ ≤ mu.prod sigma (K ×ˢ Set.univ) := measure_mono contained
    _ = mu K * sigma Set.univ := Measure.prod_prod _ _
    _ < ∞ := ENNReal.mul_lt_top finiteProjection (measure_lt_top sigma Set.univ)

/-- Zero velocity has zero incidence mass because its actual ambient
density is zero, independently of any atomlessness argument. -/
theorem rightIncidenceMeasure_zeroVelocity
    {d : ℕ} (n0 : CollisionNormal d) :
    rightIncidenceMeasure n0 {p : CollisionNormal d × Velocity d | p.2 = 0} = 0 := by
  have measurableZero : MeasurableSet
      {p : CollisionNormal d × Velocity d | p.2 = 0} :=
    (isClosed_eq continuous_snd continuous_const).measurableSet
  have preimage : rightIncidenceMap n0 ⁻¹'
      {p : CollisionNormal d × Velocity d | p.2 = 0} =
      ({0} : Set (Velocity d)) ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, rightIncidenceMap,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [rightIncidenceMeasure,
    Measure.map_apply (measurable_rightIncidenceMap n0) measurableZero,
    preimage, Measure.prod_prod, withDensity_apply _ (measurableSet_singleton 0),
    lintegral_singleton]
  simp only [norm_zero, inv_zero, ENNReal.ofReal_zero, zero_mul]

end

end Boltzmann.HardSphere.NativeZeroOffsetRightMeasure
