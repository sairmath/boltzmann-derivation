module

public import Boltzmann.Molecule.Definition73RadialContactMeasure
public import Boltzmann.HardSphere.ActualOutputNormal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Native radial incidence weight in ambient coordinates

Locked arXiv:2408.07818v3, P9.3(2), Case 2, printed81, (9.39)--(9.40).
The native radial weight R^(d-2) is exactly ambient volume weighted by
1/norm(z). The original radius threshold and complete normal/radius test
are retained. This consumes the existing genuine native polar map law.
The direction at zero is totalized explicitly, but the open positive
radius domain excludes it. No finite integral or conditional law is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeRadialIncidenceAmbient

open MeasureTheory Set ActualOutputNormal
open scoped ENNReal

noncomputable section

private theorem lintegral_native_polar {d : ℕ} (hd : 0 < d)
    {Q : Velocity d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ z : Velocity d, Q z) =
      ∫⁻ n : CollisionNormal d,
        (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ (d - 1)) *
          Q (r • (n : Velocity d))) ∂collisionSphereMeasure d := by
  rw [← (Molecule.measurePreserving_definition73Polar hd).lintegral_comp hQ]
  have joint : Measurable (fun p : CollisionNormal d × Ioi (0 : ℝ) =>
      Q (p.2.1 • (p.1 : Velocity d))) := hQ.comp (by fun_prop)
  rw [lintegral_prod _ joint.aemeasurable]
  apply lintegral_congr
  intro n
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
  · exact lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * Q (r • (n : Velocity d)))
  · exact hQ.comp (by fun_prop)

/-- Exact conversion of the native radial incidence weight into ambient
volume, keeping the SAME measurable test, normal, and strict threshold. -/
theorem lintegral_radial_weight_eq_ambient {d : ℕ} (hd : 2 ≤ d)
    (n0 : CollisionNormal d) (c : ℝ) (hc : 0 ≤ c)
    {P : CollisionNormal d × ℝ → ℝ≥0∞} (hP : Measurable P) :
    (∫⁻ n : CollisionNormal d,
      (∫⁻ r : ℝ in Ioi c, ENNReal.ofReal (r ^ ((d : ℝ) - 2)) * P (n, r))
      ∂collisionSphereMeasure d) =
      ∫⁻ z : Velocity d in {z | c < ‖z‖},
        ENNReal.ofReal (‖z‖⁻¹) * P (outputNormal n0 0 z, ‖z‖) := by
  classical
  let S : Set (Velocity d) := {z | c < ‖z‖}
  have hS : MeasurableSet S := measurable_norm measurableSet_Ioi
  let Q : Velocity d → ℝ≥0∞ := S.indicator
    (fun z => ENNReal.ofReal (‖z‖⁻¹) * P (outputNormal n0 0 z, ‖z‖))
  have hQ : Measurable Q :=
    ((by fun_prop : Measurable (fun z : Velocity d => ENNReal.ofReal (‖z‖⁻¹))).mul
      (hP.comp ((measurable_outputNormal n0 0).prodMk measurable_norm))).indicator hS
  have coefficient {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal (r⁻¹) =
        ENNReal.ofReal (r ^ ((d : ℝ) - 2)) := by
    have exponent : (d : ℝ) - 2 = ((d - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega)]
      push_cast
      ring
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), exponent,
      Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv]
  have ray (n : CollisionNormal d) {r : ℝ} (hr : 0 < r) :
      Q (r • (n : Velocity d)) =
        if c < r then ENNReal.ofReal (r⁻¹) * P (n, r) else 0 := by
    have direction : outputNormal n0 0 (r • (n : Velocity d)) = n := by
      simpa only [zero_add] using outputNormal_add_pos_smul n0 n 0 hr
    simp only [Q, S, Set.indicator, Set.mem_ofPred_eq, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, CollisionNormal.norm_coe, mul_one, direction]
  have domain : Ioi c ∩ Ioi (0 : ℝ) = Ioi c :=
    inter_eq_left.mpr (fun _ hr => lt_of_le_of_lt hc hr)
  symm
  calc
    _ = ∫⁻ z : Velocity d, Q z := (lintegral_indicator hS _).symm
    _ = ∫⁻ n : CollisionNormal d,
        (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ (d - 1)) *
          Q (r • (n : Velocity d))) ∂collisionSphereMeasure d :=
      lintegral_native_polar (by omega) hQ
    _ = _ := by
      apply lintegral_congr
      intro n
      calc
        _ = ∫⁻ r : ℝ in Ioi 0, (Ioi c).indicator
            (fun r => ENNReal.ofReal (r ^ ((d : ℝ) - 2)) * P (n, r)) r := by
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro r hr
          dsimp only
          rw [ray n hr]
          by_cases bound : c < r
          · rw [ite_eq_left bound, indicator_of_mem (show r ∈ Ioi c from bound),
              ← mul_assoc, coefficient hr]
          · rw [ite_eq_right bound, indicator_of_notMem (show r ∉ Ioi c from bound), mul_zero]
        _ = _ := by rw [setLIntegral_indicator measurableSet_Ioi, domain]

end

end Boltzmann.HardSphere.NativeRadialIncidenceAmbient
