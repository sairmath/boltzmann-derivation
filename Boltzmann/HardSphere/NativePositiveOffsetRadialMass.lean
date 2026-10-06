module

public import Boltzmann.HardSphere.NativeOffsetHomogeneousSlice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Actual radial mass of a positive-offset slab


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). The actual real Lebesgue scaling r = a^(-1)*s
evaluates the positive-ray cutoff 1 < r*a < 2. Its radial mass is the
previously defined positive finite offsetMass d times a^(-d).
The radial power d-1 is a natural power; d >= 1 supplies the exact
successor identity connecting it to the real exponent -d. In particular,
d = 1 is retained. For nonpositive a the positive-ray cutoff is empty.

No sphere disintegration, prescribed-height trace, source law, or
finiteness of a separate test integral is assumed by this scalar step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePositiveOffsetRadialMass

open MeasureTheory Set NativeOffsetHomogeneousSlice
open scoped ENNReal

noncomputable section

private theorem lintegral_real_scale {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r : ℝ, f r) = ENNReal.ofReal b * ∫⁻ s : ℝ, f (b * s) := by
  calc
    _ = ∫⁻ r : ℝ, f r ∂(ENNReal.ofReal |b| •
        Measure.map (fun s : ℝ => b * s) volume) := by
      rw [Real.smul_map_volume_mul_left hb.ne']
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_map hf (measurable_const_mul b), abs_of_pos hb]
      rfl

/-- Exact radial mass of the literal positive-offset cutoff, derived
from native real Haar scaling and the existing offsetMass. -/
theorem radial_cutoff_mass_eq_offsetMass {d : ℕ} (hd : 1 ≤ d)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ (d - 1)) *
      (Ioo (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) (r * a)) =
      offsetMass d * ENNReal.ofReal (a ^ (-(d : ℝ))) := by
  let f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (d - 1)) *
    (Ioo (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) (r * a)
  let g : ℝ → ℝ≥0∞ := (Ioo (1 : ℝ) 2).indicator
    (fun s => ENNReal.ofReal (s ^ (d - 1)))
  have weightMeasurable : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1))) :=
    by fun_prop
  have cutoffMeasurable : Measurable ((Ioo (1 : ℝ) 2).indicator
      (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator measurableSet_Ioo
  have hf : Measurable f := weightMeasurable.mul
    (cutoffMeasurable.comp (measurable_id.mul measurable_const))
  have hg : Measurable g := weightMeasurable.indicator measurableSet_Ioo
  have supported : (Ioi (0 : ℝ)).indicator f = f := by
    funext r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · exact Set.indicator_of_mem hr f
    · have rNonpos : r ≤ 0 := le_of_not_gt hr
      have notCutoff : r * a ∉ Ioo (1 : ℝ) 2 := by
        intro member
        have nonpos := mul_nonpos_of_nonpos_of_nonneg rNonpos ha.le
        linarith [member.1]
      rw [Set.indicator_of_notMem hr]
      dsimp only [f]
      rw [Set.indicator_of_notMem notCutoff, mul_zero]
  have scaled : (fun s : ℝ => f (a⁻¹ * s)) =
      fun s => ENNReal.ofReal ((a⁻¹) ^ (d - 1)) * g s := by
    funext s
    have input : a⁻¹ * s * a = s := by
      calc
        a⁻¹ * s * a = s * (a⁻¹ * a) := by ring
        _ = s := by rw [inv_mul_cancel₀ ha.ne', mul_one]
    dsimp only [f, g]
    rw [input]
    by_cases hs : s ∈ Ioo (1 : ℝ) 2
    · simp only [Set.indicator_of_mem hs, mul_one]
      rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) _)]
    · simp only [Set.indicator_of_notMem hs, mul_zero]
  have integralG : (∫⁻ s : ℝ, g s) = offsetMass d :=
    lintegral_indicator measurableSet_Ioo _
  have power : a⁻¹ * (a⁻¹) ^ (d - 1) = a ^ (-(d : ℝ)) := by
    calc
      a⁻¹ * (a⁻¹) ^ (d - 1) = (a⁻¹) ^ ((d - 1) + 1) := (pow_succ' _ _).symm
      _ = (a⁻¹) ^ d := by rw [Nat.sub_add_cancel hd]
      _ = (a⁻¹) ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
      _ = a ^ (-(d : ℝ)) := (Real.rpow_neg_eq_inv_rpow _ _).symm
  calc
    _ = ∫⁻ r : ℝ, f r := by
      change (∫⁻ r : ℝ in Ioi 0, f r) = _
      rw [← lintegral_indicator measurableSet_Ioi, supported]
    _ = ENNReal.ofReal (a⁻¹) * ∫⁻ s : ℝ, f (a⁻¹ * s) :=
      lintegral_real_scale (inv_pos.mpr ha) hf
    _ = ENNReal.ofReal (a⁻¹) *
        (ENNReal.ofReal ((a⁻¹) ^ (d - 1)) * offsetMass d) := by
      rw [scaled, lintegral_const_mul _ hg, integralG]
    _ = offsetMass d * ENNReal.ofReal (a ^ (-(d : ℝ))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), power, mul_comm]

/-- A nonpositive scalar offset makes the literal cutoff empty on the
positive radial half-line, without any dimension restriction. -/
theorem radial_cutoff_mass_eq_zero_of_nonpos (d : ℕ)
    {a : ℝ} (ha : a ≤ 0) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ (d - 1)) *
      (Ioo (1 : ℝ) 2).indicator (fun _ => (1 : ℝ≥0∞)) (r * a)) = 0 := by
  apply setLIntegral_eq_zero measurableSet_Ioi
  intro r hr
  have notCutoff : r * a ∉ Ioo (1 : ℝ) 2 := by
    intro member
    have nonpos := mul_nonpos_of_nonneg_of_nonpos hr.le ha
    linarith [member.1]
  simp only [Set.indicator_of_notMem notCutoff, mul_zero]
  rfl

end

end Boltzmann.HardSphere.NativePositiveOffsetRadialMass
