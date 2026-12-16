module

public import Boltzmann.HardSphere.NativeOffsetHomogeneousSlice
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Native incidence as an ordinary homogeneous slab integral


Locked arXiv:2408.07818v3, P9.3(2) Case2, printed81, (9.39)--(9.40).
Integrating the proved native unit-offset identity in the actual normal
and applying ordinary Tonelli gives a genuine ambient/sphere integral.
The full normal-and-position test survives; no conditional measure is
specialized at a prescribed height. The multiplier is proved finite and
positive even when either side has infinite integral.

This is the first half of an exact incidence/coarea transport, not the
final radial density or a physical fixed-end source identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeIncidenceHomogeneousSlab

open MeasureTheory Set NativeOffsetHomogeneousSlice
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The complete native unit-offset incidence integral, multiplied by
its actual finite positive slab mass, equals an ordinary ambient/sphere
integral of the SAME test. No finite-test-integral premise is needed. -/
theorem offsetMass_mul_incidence_eq_ambient_slab {d : ℕ}
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    offsetMass d *
      (∫⁻ eta, ∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        F (eta, (eta : Velocity d) + (sigma : Velocity d))
        ∂(volume : Measure (Submodule.span ℝ {(eta : Velocity d)})ᗮ)
        ∂collisionSphereMeasure d) =
      ∫⁻ z : Velocity d, ∫⁻ eta,
        (if inner ℝ z (eta : Velocity d) ∈ Ioo 1 2 then
          F (eta, (inner ℝ z (eta : Velocity d))⁻¹ • z) else 0)
        ∂collisionSphereMeasure d := by
  let G : CollisionNormal d × Velocity d → ℝ≥0∞ := fun p =>
    if inner ℝ p.2 (p.1 : Velocity d) ∈ Ioo 1 2 then
      F (p.1, (inner ℝ p.2 (p.1 : Velocity d))⁻¹ • p.2) else 0
  have scalarMeasurable : Measurable
      (fun p : CollisionNormal d × Velocity d => inner ℝ p.2 (p.1 : Velocity d)) := by
    fun_prop
  have hG : Measurable G := by
    apply Measurable.ite (scalarMeasurable measurableSet_Ioo)
    · exact hF.comp (measurable_fst.prodMk
        (scalarMeasurable.inv.smul measurable_snd))
    · exact measurable_const
  calc
    _ = ∫⁻ eta, offsetMass d *
        (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
          F (eta, (eta : Velocity d) + (sigma : Velocity d)))
        ∂collisionSphereMeasure d :=
      (lintegral_const_mul' _ _ (one_le_offsetMass_and_lt_top d).2.ne).symm
    _ = ∫⁻ eta, (∫⁻ z : Velocity d, G (eta, z)) ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro eta
      have slice := lintegral_homogeneous_offset_slice eta
        (F := fun z : Velocity d => F (eta, z))
        (hF.comp (measurable_const.prodMk measurable_id))
      simpa only [G, Set.indicator_apply, Set.mem_ofPred_eq] using slice.symm
    _ = _ := lintegral_lintegral_swap hG.aemeasurable

end

end Boltzmann.HardSphere.NativeIncidenceHomogeneousSlab
