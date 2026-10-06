module

public import Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates

/-!
# Fixed-normal positive-flux disintegration with the same velocity test



Locked arXiv:2408.07818v3, (9.31)--(9.32), printed page 80. At one
actual unit normal, the partner velocity is decomposed into its relative
normal scalar and intrinsic perpendicular component. The SAME joint test
retains the partner and the first outgoing velocity. Positive normal flux
restricts the scalar to the positive ray, with radius zero killed exactly.

The perpendicular measure is native subspace volume, not ambient volume
restricted to a hyperplane. No finite transverse integral, source-fiber
identity, varying-normal measurability, or positive-dimension premise is
assumed. All nonnegative tests may take the value infinity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.FixedNormalPositiveFlux

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The exact fixed-normal positive flux becomes r dr times native
perpendicular volume, preserving both velocities in the original test. -/
theorem lintegral_fixed_normal_positive_flux {d : ℕ} (v : Velocity d)
    (omega : CollisionNormal d) {J : Velocity d × Velocity d → ℝ≥0∞}
    (measurableJ : Measurable J) :
    (∫⁻ u : Velocity d,
      ENNReal.ofReal (max (inner ℝ (u - v) (omega : Velocity d)) 0) *
        J (u, v + inner ℝ (u - v) (omega : Velocity d) • (omega : Velocity d))) =
      ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal r.1 *
        (∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
          J (v + r.1 • (omega : Velocity d) + (w : Velocity d),
            v + r.1 • (omega : Velocity d)))
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
  let H : Velocity d × (ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (max p.2.1 0) *
      J (p.1, v + p.2.1 • (omega : Velocity d))
  have measurableH : Measurable H := by
    dsimp only [H]
    fun_prop
  have native := NativeNormalPerpendicularCoordinates.lintegral_same_joint_test
    v omega measurableH
  calc
    _ = ∫⁻ r : ℝ, ∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
        ENNReal.ofReal (max r 0) *
          J (v + r • (omega : Velocity d) + (w : Velocity d),
            v + r • (omega : Velocity d)) := by
      simpa only [H,
        NativeNormalPerpendicularCoordinates.normalPerpendicularChart_symm_fst] using native
    _ = ∫⁻ r : ℝ, ENNReal.ofReal (max r 0) *
        (∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
          J (v + r • (omega : Velocity d) + (w : Velocity d),
            v + r • (omega : Velocity d))) := by
      apply lintegral_congr
      intro r
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        (∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
          J (v + r • (omega : Velocity d) + (w : Velocity d),
            v + r • (omega : Velocity d))) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro r
      by_cases positive : 0 < r
      · rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from positive),
          max_eq_left positive.le]
      · have nonpositive : r ≤ 0 := le_of_not_gt positive
        simp only [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from positive),
          max_eq_right nonpositive,
          ENNReal.ofReal_zero, zero_mul]
    _ = _ := (lintegral_subtype_comap measurableSet_Ioi _).symm

end

end Boltzmann.HardSphere.FixedNormalPositiveFlux
