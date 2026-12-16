module

public import Boltzmann.Molecule.Definition73NativePartnerOutputSurface
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Positive-radius relative-velocity boundaries of the actual contact surface


Locked arXiv:2408.07818v3, Remark 7.4 and Proposition 9.3(2), printed
64--65 and 78--82. The six unordered pairs of the four ACTUAL contact
velocities are retained. In the genuine native normal/perpendicular
coordinates their distances are |a|, norm w, or norm (a * omega + w).

Positive-radius Haar spheres are null even when the perpendicular space
has dimension zero. No atomlessness of the normal sphere is used: the
native S0 case is unchanged. The final theorem concerns the existing
slot-zero contact surface, including its actual flux and signed clock.
No two-contact lift, original-source frontier, finite source, profile
convergence, physical fixed-fiber or splitting-selection law is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualContactRelativeVelocityBoundary

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open NativePartnerOutputJoint
open HardSphere.NativeNormalPerpendicularCoordinates
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The six unordered relative-velocity levels of the complete contact
joint: top/top, the four top/bottom pairs, and bottom/bottom. -/
def velocityBoundary {d : ℕ} (r : ℝ) : Set (ContactJoint d) :=
  {joint |
    ‖joint.2.2.1.2 - joint.2.2.2.2‖ = r ∨
    ‖joint.2.2.1.2 - joint.2.1.1.2‖ = r ∨
    ‖joint.2.2.1.2 - joint.2.1.2.2‖ = r ∨
    ‖joint.2.2.2.2 - joint.2.1.1.2‖ = r ∨
    ‖joint.2.2.2.2 - joint.2.1.2.2‖ = r ∨
    ‖joint.2.1.1.2 - joint.2.1.2.2‖ = r}

private theorem measurableSet_velocityBoundary {d : ℕ} (r : ℝ) :
    MeasurableSet (velocityBoundary (d := d) r) := by
  unfold velocityBoundary
  simp only [Set.ofPred_or]
  repeat' apply MeasurableSet.union
  all_goals exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- Exact classification of all six levels on the actual partner-output
joint; neither the bottom-second velocity nor the signed time is replaced. -/
theorem partnerOutputJoint_mem_velocityBoundary_iff
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (a r : ℝ)
    (w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)) :
    partnerOutputJoint epsilon anchor time omega a w ∈ velocityBoundary r ↔
      |a| = r ∨ ‖w‖ = r ∨
        ‖a • (omega : Velocity d) + (w : Velocity d)‖ = r := by
  have orthogonal : inner ℝ (w : Velocity d) (a • (omega : Velocity d)) = 0 := by
    rw [real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property, mul_zero]
  have opposite : ‖a • (omega : Velocity d) - (w : Velocity d)‖ =
      ‖a • (omega : Velocity d) + (w : Velocity d)‖ :=
    norm_sub_eq_norm_add orthogonal
  have topTop : anchor.2 -
      (anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) =
        -(a • (omega : Velocity d) + (w : Velocity d)) := by module
  have topFirst : anchor.2 - (anchor.2 + a • (omega : Velocity d)) =
      -(a • (omega : Velocity d)) := by module
  have topSecond : anchor.2 - (anchor.2 + (w : Velocity d)) =
      -(w : Velocity d) := by module
  have partnerFirst :
      (anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) -
        (anchor.2 + a • (omega : Velocity d)) = (w : Velocity d) := by module
  have partnerSecond :
      (anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) -
        (anchor.2 + (w : Velocity d)) = a • (omega : Velocity d) := by module
  have bottomBottom : (anchor.2 + a • (omega : Velocity d)) -
      (anchor.2 + (w : Velocity d)) =
        a • (omega : Velocity d) - (w : Velocity d) := by module
  change
    (‖anchor.2 - (anchor.2 + a • (omega : Velocity d) + (w : Velocity d))‖ = r ∨
      ‖anchor.2 - (anchor.2 + a • (omega : Velocity d))‖ = r ∨
      ‖anchor.2 - (anchor.2 + (w : Velocity d))‖ = r ∨
      ‖(anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) -
        (anchor.2 + a • (omega : Velocity d))‖ = r ∨
      ‖(anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) -
        (anchor.2 + (w : Velocity d))‖ = r ∨
      ‖(anchor.2 + a • (omega : Velocity d)) - (anchor.2 + (w : Velocity d))‖ = r) ↔ _
  rw [topTop, topFirst, topSecond, partnerFirst, partnerSecond, bottomBottom, opposite]
  simp only [norm_neg, norm_smul, Real.norm_eq_abs,
    HardSphere.CollisionNormal.norm_coe, mul_one, Submodule.norm_coe]
  tauto

/-- The exact three native coordinate levels are null for a positive
radius. This uses product Haar volume, not restricted ambient volume. -/
theorem native_coordinate_boundary_eq_zero
    {d : ℕ} (omega : HardSphere.CollisionNormal d) {r : ℝ} (hr : 0 < r) :
    ((volume : Measure ℝ).prod
      (volume : Measure ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)))
      {p | |p.1| = r ∨ ‖p.2‖ = r ∨
        ‖p.1 • (omega : Velocity d) + (p.2 : Velocity d)‖ = r} = 0 := by
  let K := (Submodule.span ℝ {(omega : Velocity d)})ᗮ
  let mu : Measure (ℝ × ↥K) := (volume : Measure ℝ).prod (volume : Measure ↥K)
  have scalarNull : mu (Prod.fst ⁻¹' Metric.sphere (0 : ℝ) r) = 0 :=
    (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ↥K))).preimage_null
        (Measure.addHaar_sphere_of_ne_zero (volume : Measure ℝ) 0 hr.ne')
  have perpendicularNull : mu (Prod.snd ⁻¹' Metric.sphere (0 : ↥K) r) = 0 :=
    (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ↥K))).preimage_null
        (Measure.addHaar_sphere_of_ne_zero (volume : Measure ↥K) 0 hr.ne')
  have ambientNull : mu
      ((normalPerpendicularChart 0 omega) ⁻¹' Metric.sphere (0 : Velocity d) r) = 0 :=
    (measurePreserving_normalPerpendicularChart 0 omega).quasiMeasurePreserving.preimage_null
      (Measure.addHaar_sphere_of_ne_zero (volume : Measure (Velocity d)) 0 hr.ne')
  have sets :
      {p : ℝ × ↥K | |p.1| = r ∨ ‖p.2‖ = r ∨
        ‖p.1 • (omega : Velocity d) + (p.2 : Velocity d)‖ = r} =
      (Prod.fst ⁻¹' Metric.sphere (0 : ℝ) r) ∪
        ((Prod.snd ⁻¹' Metric.sphere (0 : ↥K) r) ∪
          ((normalPerpendicularChart 0 omega) ⁻¹' Metric.sphere (0 : Velocity d) r)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Metric.mem_sphere,
      dist_zero_right, Real.norm_eq_abs, normalPerpendicularChart_apply, zero_add]
  change mu _ = 0
  rw [sets]
  exact measure_union_null_iff.mpr
    ⟨scalarNull, measure_union_null_iff.mpr ⟨perpendicularNull, ambientNull⟩⟩

/-- Under the existing actual first-top-slot contact surface, every one of
the six positive-radius relative-velocity levels has zero mass jointly.
The flux, signed clock, native normal sphere and all four phases remain
those of the original surface law. No total-mass finiteness is used. -/
theorem surface_velocityBoundary_eq_zero
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    {r : ℝ} (hr : 0 < r) :
    surfaceParameterMeasure epsilon anchor
      ((slotSurfaceDecoder epsilon 0 anchor) ⁻¹' velocityBoundary r) = 0 := by
  let J : ContactJoint d → ℝ≥0∞ :=
    (velocityBoundary r).indicator (fun _ => 1)
  have hJ : Measurable J :=
    measurable_const.indicator (measurableSet_velocityBoundary r)
  have nativeZero (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      (∫⁻ a : ℝ, ENNReal.ofReal a *
        (∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
          J (partnerOutputJoint epsilon anchor time omega a w))) = 0 := by
    have outside : ∀ᵐ p : ℝ × ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)
        ∂((volume : Measure ℝ).prod
          (volume : Measure ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ))),
        ¬ (|p.1| = r ∨ ‖p.2‖ = r ∨
          ‖p.1 • (omega : Velocity d) + (p.2 : Velocity d)‖ = r) :=
      measure_eq_zero_iff_ae_notMem.mp (native_coordinate_boundary_eq_zero omega hr)
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [Measure.ae_ae_of_ae_prod outside] with a ha
    have innerZero :
        (∫⁻ w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ),
          J (partnerOutputJoint epsilon anchor time omega a w)) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ha] with w hw
      have notMember : partnerOutputJoint epsilon anchor time omega a w ∉
          velocityBoundary r := fun member =>
        hw ((partnerOutputJoint_mem_velocityBoundary_iff epsilon anchor time omega a r w).mp member)
      exact Set.indicator_of_notMem notMember _
    simp only [innerZero, mul_zero, Pi.zero_apply]
  have measurablePreimage := (measurableSet_velocityBoundary (d := d) r).preimage
    (measurable_slotSurfaceDecoder epsilon 0 anchor)
  rw [← lintegral_indicator_one measurablePreimage]
  change (∫⁻ parameters, J (slotSurfaceDecoder epsilon 0 anchor parameters)
    ∂surfaceParameterMeasure epsilon anchor) = 0
  rw [NativePartnerOutputSurface.lintegral_surface_eq_partner_output he anchor hJ]
  simp only [nativeZero, lintegral_zero, mul_zero]

end

end Boltzmann.Molecule.ActualContactRelativeVelocityBoundary
