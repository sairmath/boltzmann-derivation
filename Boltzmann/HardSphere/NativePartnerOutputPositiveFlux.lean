module

public import Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates
public import Boltzmann.HardSphere.Collision

/-!
# Native positive flux with the actual partner output retained


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed page 82,
(9.43)--(9.44). At a fixed actual unit normal, native partner velocity
volume splits with coefficient one into its real normal coordinate and
intrinsic perpendicular volume. The actual SECOND collision output is
v+w, whereas the first output is v+a*omega; these are not interchanged.
The SAME measurable test retains both the original partner and its
actual second output, and may take infinite values.

The native surface convention uses the negative of the paper's contact
separation normal. Thus a = inner(u-v,omega) is the paper's positive
incoming coefficient inner(v-u,omegaPaper), and u = (v+w)-a*omegaPaper.
No signed clock is changed by this local velocity identity.

The real scalar is integrated over all of R: ofReal automatically kills
nonpositive flux. No integrability, finite-profile, source, conditional
fiber, equator-reciprocity or Jacobian premise is supplied or concluded.
The perpendicular measure is native subspace volume, not ambient volume
restricted to a hyperplane. An actual unit normal is the only dimension
requirement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePartnerOutputPositiveFlux

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Exact native normal/perpendicular disintegration of the positive flux,
retaining the SAME original partner and actual second collision output. -/
theorem lintegral_partner_output_positive_flux
    {d : ℕ} (v : Velocity d) (omega : CollisionNormal d)
    {J : Velocity d × Velocity d → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ u : Velocity d,
      ENNReal.ofReal (inner ℝ (u - v) (omega : Velocity d)) *
        J (u, postPartnerVelocity v u (omega : Velocity d))) =
      ∫⁻ a : ℝ, ENNReal.ofReal a *
        (∫⁻ w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ,
          J (v + a • (omega : Velocity d) + (w : Velocity d),
            v + (w : Velocity d))) := by
  have partner (a : ℝ) (w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ) :
      postPartnerVelocity v (v + a • (omega : Velocity d) + (w : Velocity d))
        (omega : Velocity d) = v + (w : Velocity d) := by
    have orthogonal : inner ℝ (w : Velocity d) (omega : Velocity d) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
    have coefficient :
        collisionCoefficient v (v + a • (omega : Velocity d) + (w : Velocity d))
          (omega : Velocity d) = -a := by
      rw [collisionCoefficient, inner_sub_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq,
        CollisionNormal.norm_coe, one_pow, mul_one, orthogonal]
      ring
    rw [postPartnerVelocity, coefficient, neg_smul]
    abel
  let H : Velocity d × (ℝ × (Submodule.span ℝ {(omega : Velocity d)})ᗮ) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal p.2.1 *
      J (p.1, postPartnerVelocity v p.1 (omega : Velocity d))
  have partnerMeasurable : Measurable
      (fun p : Velocity d × (ℝ × (Submodule.span ℝ {(omega : Velocity d)})ᗮ) =>
        postPartnerVelocity v p.1 (omega : Velocity d)) :=
    (measurable_collisionMap_fixedNormal (omega : Velocity d)).snd.comp
      (measurable_const.prodMk measurable_fst)
  have tested := hJ.comp (measurable_fst.prodMk partnerMeasurable)
  have hH : Measurable H := measurable_snd.fst.ennreal_ofReal.mul tested
  have native := NativeNormalPerpendicularCoordinates.lintegral_same_joint_test v omega hH
  calc
    _ = ∫⁻ a : ℝ, ∫⁻ w : (Submodule.span ℝ {(omega : Velocity d)})ᗮ,
        ENNReal.ofReal a *
          J (v + a • (omega : Velocity d) + (w : Velocity d),
            v + (w : Velocity d)) := by
      simpa only [H, NativeNormalPerpendicularCoordinates.normalPerpendicularChart_symm_fst,
        partner] using native
    _ = _ := by
      apply lintegral_congr
      intro a
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Boltzmann.HardSphere.NativePartnerOutputPositiveFlux
