module

public import Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A native positive-offset homogeneous slice


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.37)--(9.40). This is the ordinary-volume side of a positive-offset
homogenization argument. The actual native scalar/perpendicular chart and
Haar dilation prove that integrating offsets in (1,2) factors out one
explicit, positive, finite scalar. No conditional identity is evaluated
at a prescribed height, and no delta or collision-source law is assumed.

The SAME arbitrary measurable nonnegative test is retained, including
infinite integrals. The perpendicular volume is intrinsic Euclidean
volume, not ambient volume restricted to a hyperplane. An actual unit
normal suffices for every natural dimension; no dimension-two premise is
needed for this elementary native-volume identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeOffsetHomogeneousSlice

open MeasureTheory Set Module
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The finite positive offset multiplier; the exponent is the native
dimension of the perpendicular space. -/
def offsetMass (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Ioo 1 2, ENNReal.ofReal (t ^ (d - 1))

/-- The offset multiplier can be cancelled even when the test integral
is infinite. Its lower bound and finiteness are derived, not assumed. -/
theorem one_le_offsetMass_and_lt_top (d : ℕ) :
    1 ≤ offsetMass d ∧ offsetMass d < ∞ := by
  have intervalVolume : (volume : Measure ℝ) (Ioo 1 2) = 1 := by
    norm_num [Real.volume_Ioo]
  constructor
  · calc
      1 = ∫⁻ _t : ℝ in Ioo 1 2, (1 : ℝ≥0∞) := by
        rw [setLIntegral_const, intervalVolume, mul_one]
      _ ≤ offsetMass d := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro t ht
        have power := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
          ht.1.le (d - 1)
        simpa only [one_pow, ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal power
  · have upper : offsetMass d ≤ ENNReal.ofReal ((2 : ℝ) ^ (d - 1)) := by
      calc
        offsetMass d ≤ ∫⁻ _t : ℝ in Ioo 1 2,
            ENNReal.ofReal ((2 : ℝ) ^ (d - 1)) := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro t ht
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (le_trans (by norm_num) ht.1.le) ht.2.le (d - 1))
        _ = ENNReal.ofReal ((2 : ℝ) ^ (d - 1)) := by
          rw [setLIntegral_const, intervalVolume, mul_one]
    exact upper.trans_lt ENNReal.ofReal_lt_top

private theorem finrank_perpendicular {d : ℕ} (eta : CollisionNormal d) :
    Module.finrank ℝ (Submodule.span ℝ {(eta : Velocity d)})ᗮ = d - 1 := by
  have nonzero : (eta : Velocity d) ≠ 0 := by
    intro equal
    exact zero_ne_one (by
      simpa only [equal, norm_zero] using CollisionNormal.norm_coe eta)
  have dimension := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ {(eta : Velocity d)})
  rw [finrank_span_singleton nonzero, finrank_euclideanSpace_fin] at dimension
  omega

private theorem lintegral_rescaled_perpendicular {d : ℕ}
    (eta : CollisionNormal d) {F : Velocity d → ℝ≥0∞} (hF : Measurable F)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
      F (t⁻¹ • (t • (eta : Velocity d) + (sigma : Velocity d)))) =
      ENNReal.ofReal (t ^ (d - 1)) *
        ∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
          F ((eta : Velocity d) + (sigma : Velocity d)) := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let f : K → ℝ≥0∞ := fun sigma => F ((eta : Velocity d) + (sigma : Velocity d))
  have hf : Measurable f := hF.comp (measurable_const.add measurable_subtype_coe)
  have scaleLaw : Measure.map (fun sigma : K => t⁻¹ • sigma) volume =
      ENNReal.ofReal (t ^ (d - 1)) • (volume : Measure K) := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero ht.ne'),
      finrank_perpendicular eta, inv_pow, inv_inv,
      abs_of_nonneg (pow_nonneg ht.le (d - 1))]
  calc
    _ = ∫⁻ sigma : K, f (t⁻¹ • sigma) := by
      apply lintegral_congr
      intro sigma
      change F (t⁻¹ • (t • (eta : Velocity d) + (sigma : Velocity d))) =
        F ((eta : Velocity d) + t⁻¹ • (sigma : Velocity d))
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = ∫⁻ sigma : K, f sigma
        ∂Measure.map (fun sigma : K => t⁻¹ • sigma) volume :=
      (lintegral_map hf (measurable_const_smul t⁻¹)).symm
    _ = _ := by
      rw [scaleLaw, lintegral_smul_measure]
      rfl

/-- Ordinary native volume on a positive-width offset slab factors into
the exact positive offset mass and the SAME test on the unit-offset
intrinsic perpendicular slice. There is no finite-test-integral premise. -/
theorem lintegral_homogeneous_offset_slice {d : ℕ}
    (eta : CollisionNormal d) {F : Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : Velocity d,
      {z : Velocity d | inner ℝ z (eta : Velocity d) ∈ Ioo 1 2}.indicator
        (fun z => F ((inner ℝ z (eta : Velocity d))⁻¹ • z)) z) =
      offsetMass d *
        ∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
          F ((eta : Velocity d) + (sigma : Velocity d)) := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let H : Velocity d × (ℝ × K) → ℝ≥0∞ := fun p =>
    if p.2.1 ∈ Ioo 1 2 then F (p.2.1⁻¹ • p.1) else 0
  have hH : Measurable H := by
    apply Measurable.ite (measurable_snd.fst measurableSet_Ioo)
    · exact hF.comp (measurable_snd.fst.inv.smul measurable_fst)
    · exact measurable_const
  have native := NativeNormalPerpendicularCoordinates.lintegral_same_joint_test
    (0 : Velocity d) eta hH
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ sigma : K,
        if t ∈ Ioo 1 2 then
          F (t⁻¹ • (t • (eta : Velocity d) + (sigma : Velocity d))) else 0 := by
      simpa only [H, Set.indicator_apply, Set.mem_ofPred_eq,
        NativeNormalPerpendicularCoordinates.normalPerpendicularChart_symm_fst,
        sub_zero, zero_add] using native
    _ = ∫⁻ t : ℝ in Ioo 1 2, ∫⁻ sigma : K,
        F (t⁻¹ • (t • (eta : Velocity d) + (sigma : Velocity d))) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Ioo (1 : ℝ) 2
      · simp only [ite_eq_left ht, Set.indicator_of_mem ht]
      · simp only [ite_eq_right ht, Set.indicator_of_notMem ht, lintegral_zero]
    _ = ∫⁻ t : ℝ in Ioo 1 2, ENNReal.ofReal (t ^ (d - 1)) *
        ∫⁻ sigma : K, F ((eta : Velocity d) + (sigma : Velocity d)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact lintegral_rescaled_perpendicular eta hF
        (lt_trans (by norm_num : (0 : ℝ) < 1) ht.1)
    _ = _ := lintegral_mul_const _ (by fun_prop)

end

end Boltzmann.HardSphere.NativeOffsetHomogeneousSlice
