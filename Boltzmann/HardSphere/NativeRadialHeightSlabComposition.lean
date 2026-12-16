module

public import Boltzmann.HardSphere.NativePositiveOffsetRadialMass
public import Boltzmann.HardSphere.PositiveHeightReciprocalSubstitution
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exact radial and native-height slab composition


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). Native Tonelli, the proved actual radial cutoff mass,
and the proved reciprocal-height Jacobian compose into a scalar slab
identity. The literal height density (1-a^2)^((d-3)/2) stays inside the
same test throughout. Dimension two retains its negative half exponent.

The joint integrand's measurability is derived from Measurable J. The
nonpositive-height contribution vanishes by the actual positive-ray
cutoff, not by restricting an ambient almost-everywhere identity.
The offset multiplier is proved finite by its original provider;
J and every displayed integral may still be infinite. No conditional,
prescribed-height, physical source, or extra integrability law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeRadialHeightSlabComposition

open MeasureTheory Set NativeOffsetHomogeneousSlice NativePositiveOffsetRadialMass
open scoped ENNReal

noncomputable section

/-- The complete scalar radial/height slab integral equals the exact
reciprocal-radius expression, for the SAME arbitrary measurable J. -/
theorem lintegral_radial_height_slab_eq_reciprocal
    {d : ℕ} (hd : 2 ≤ d) {J : ℝ → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ (d - 1)) *
      ∫⁻ a : ℝ in Ioo (-1) 1,
        ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2)) *
          (Ioo (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) (r * a) * J a) =
      offsetMass d * ∫⁻ R : ℝ in Ioi 1,
        ENNReal.ofReal (R ^ ((d : ℝ) - 2)) *
          ENNReal.ofReal ((1 - (R⁻¹) ^ 2) ^ (((d : ℝ) - 3) / 2)) * J (R⁻¹) := by
  let w : ℝ → ℝ≥0∞ := fun a =>
    ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2))
  let k : ℝ → ℝ → ℝ≥0∞ := fun r a => ENNReal.ofReal (r ^ (d - 1)) *
    (Ioo (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) (r * a)
  have hw : Measurable w := by dsimp only [w]; fun_prop
  have cutoffMeasurable : Measurable ((Ioo (1 : ℝ) 2).indicator
      (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator measurableSet_Ioo
  have hk : Measurable (fun p : ℝ × ℝ => k p.1 p.2) := by
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 ^ (d - 1)))).mul
        (cutoffMeasurable.comp (measurable_fst.mul measurable_snd))
  have hJoint : Measurable (fun p : ℝ × ℝ => k p.1 p.2 * (w p.2 * J p.2)) :=
    hk.mul ((hw.comp measurable_snd).mul (hJ.comp measurable_snd))
  have hdOne : 1 ≤ d := by omega
  have evaluated (a : ℝ) :
      (∫⁻ r : ℝ in Ioi 0, k r a * (w a * J a)) =
        (Ioi (0 : ℝ)).indicator
          (fun a => offsetMass d * (ENNReal.ofReal (a ^ (-(d : ℝ))) * (w a * J a))) a := by
    have hka : Measurable (fun r : ℝ => k r a) :=
      hk.comp (measurable_id.prodMk
        (measurable_const : Measurable (fun _ : ℝ => a)))
    rw [lintegral_mul_const _ hka]
    dsimp only [k]
    by_cases ha : 0 < a
    · rw [Set.indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha),
        radial_cutoff_mass_eq_offsetMass hdOne ha]
      ac_rfl
    · rw [Set.indicator_of_notMem (show a ∉ Ioi (0 : ℝ) from ha),
        radial_cutoff_mass_eq_zero_of_nonpos d (le_of_not_gt ha), zero_mul]
  have positiveDomain : Ioi (0 : ℝ) ∩ Ioo (-1) 1 = Ioo 0 1 := by
    ext a
    constructor
    · intro ha
      exact ⟨ha.1, ha.2.2⟩
    · intro ha
      exact ⟨ha.1, lt_trans (by norm_num : (-1 : ℝ) < 0) ha.1, ha.2⟩
  calc
    _ = ∫⁻ r : ℝ in Ioi 0, ∫⁻ a : ℝ in Ioo (-1) 1,
        k r a * (w a * J a) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r _hr
      dsimp only
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro a _ha
      dsimp only [k, w]
      ac_rfl
    _ = ∫⁻ a : ℝ in Ioo (-1) 1, ∫⁻ r : ℝ in Ioi 0,
        k r a * (w a * J a) := lintegral_lintegral_swap hJoint.aemeasurable
    _ = ∫⁻ a : ℝ in Ioo (-1) 1, (Ioi (0 : ℝ)).indicator
        (fun a => offsetMass d * (ENNReal.ofReal (a ^ (-(d : ℝ))) * (w a * J a))) a := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro a _ha
      exact evaluated a
    _ = ∫⁻ a : ℝ in Ioo 0 1,
        offsetMass d * (ENNReal.ofReal (a ^ (-(d : ℝ))) * (w a * J a)) := by
      rw [setLIntegral_indicator measurableSet_Ioi, positiveDomain]
    _ = offsetMass d * ∫⁻ a : ℝ in Ioo 0 1,
        ENNReal.ofReal (a ^ (-(d : ℝ))) * (w a * J a) :=
      lintegral_const_mul' _ _ (one_le_offsetMass_and_lt_top d).2.ne
    _ = _ := by
      have reciprocal := PositiveHeightReciprocalSubstitution.lintegral_height_eq_reciprocal_radius
        d (fun a => w a * J a)
      simpa only [w, mul_assoc] using
        congrArg (fun value : ℝ≥0∞ => offsetMass d * value) reciprocal

end

end Boltzmann.HardSphere.NativeRadialHeightSlabComposition
