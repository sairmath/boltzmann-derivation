module

public import Boltzmann.Molecule.Definition73CollisionJointReversal
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# One fixed original top phase and its genuine contact-surface source

For every supplied SECOND original top phase, independently construct a
measure on the other original top velocity, the signed real time, and the
actual radius-epsilon contact surface. Its density is the opposite-sign
top flux, with the original epsilon denominator and surface normalization.
Decode BOTH original bottom phases and BOTH original top phases, including
the collision position shear. This construction precedes its comparison
with the actual reverse-contact kernel integrated over the complementary
top phase.

The full joint equality and SAME arbitrary measurable nonnegative test are
proved by the existing exact radial/time disintegration, translation of the
original first zero-time position, and native position/velocity Fubini. A
chosen original bottom slot remains a distribution coordinate of this
measure, NOT a prescribed singleton on which an ambient AE law is restricted.
Only the existing surface identity needs positive dimension and radius.

This local regular-contact statement does not construct an ordinary kernel
at simultaneously prescribed bottom and top phases. It does not identify
unrestricted Delta, perform cross-atom reordering, or close Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedTopContactSurface

open Classical MeasureTheory ProbabilityTheory
open CollisionJointReversal CollisionJointSurfaceReversal
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

variable {d : ℕ}

abbrev SurfaceParameters (d : ℕ) := Velocity d × (ℝ × Velocity d)
abbrev ContactJoint (d : ℕ) :=
  ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d))

/-- Native complementary top velocity, real time, and unnormalized sphere
measure. This is not defined using any source marginal or reverse kernel. -/
def surfaceBase (d : ℕ) (epsilon : ℝ) : Measure (SurfaceParameters d) :=
  (volume : Measure (Velocity d)).prod
    ((volume : Measure ℝ).prod (definition73RadialContactMeasure d epsilon))

/-- The actual reverse flux, once, with the original epsilon denominator. -/
def reverseSurfaceFlux (epsilon : ℝ) (anchor : PhasePoint d)
    (parameters : SurfaceParameters d) : ℝ≥0∞ :=
  ENNReal.ofReal (-min (-⟪parameters.1 - anchor.2, parameters.2.2⟫_ℝ / epsilon) 0)

theorem measurable_reverseSurfaceFlux (epsilon : ℝ) (anchor : PhasePoint d) :
    Measurable (reverseSurfaceFlux epsilon anchor) := by
  unfold reverseSurfaceFlux
  fun_prop

/-- Independently constructed surface law, BEFORE the reverse-kernel
comparison. No contact fiber is replaced by unit mass. -/
def surfaceParameterMeasure (epsilon : ℝ) (anchor : PhasePoint d) :
    Measure (SurfaceParameters d) :=
  (surfaceBase d epsilon).withDensity (reverseSurfaceFlux epsilon anchor)

/-- Decode the same signed time, the full original recovered bottom pair,
and the full original top pair. The second top is the supplied anchor. -/
def surfaceDecoder (epsilon : ℝ) (anchor : PhasePoint d)
    (parameters : SurfaceParameters d) : ContactJoint d :=
  (parameters.2.1,
    (recoveredIncoming epsilon parameters.2.2 parameters.2.1
      (parameters.1, anchor.2) anchor.1,
     surfacePhasePair parameters.2.2 parameters.2.1
      (parameters.1, anchor.2) anchor.1))

theorem measurable_surfaceDecoder (epsilon : ℝ) (anchor : PhasePoint d) :
    Measurable (surfaceDecoder epsilon anchor) := by
  unfold surfaceDecoder recoveredIncoming surfacePhasePair reversedSecondPositionShift
    HardSphere.collisionMap HardSphere.postVelocity HardSphere.postPartnerVelocity
    HardSphere.collisionCoefficient
  fun_prop

theorem surfaceDecoder_time (epsilon : ℝ) (anchor : PhasePoint d)
    (parameters : SurfaceParameters d) :
    (surfaceDecoder epsilon anchor parameters).1 = parameters.2.1 := rfl

theorem surfaceDecoder_topSecond (epsilon : ℝ) (anchor : PhasePoint d)
    (parameters : SurfaceParameters d) :
    (surfaceDecoder epsilon anchor parameters).2.2.2 = anchor := rfl

theorem surfaceDecoder_bottom (epsilon : ℝ) (anchor : PhasePoint d)
    (parameters : SurfaceParameters d) :
    (surfaceDecoder epsilon anchor parameters).2.1 =
      recoveredIncoming epsilon parameters.2.2 parameters.2.1
        (parameters.1, anchor.2) anchor.1 := rfl

/-- The resulting full original-coordinate measure, independently built
from the literal contact surface and its printed reverse flux. -/
def anchoredSurfaceMeasure (epsilon : ℝ) (anchor : PhasePoint d) :
    Measure (ContactJoint d) :=
  (surfaceParameterMeasure epsilon anchor).map (surfaceDecoder epsilon anchor)

private instance radialContact_finite (epsilon : ℝ) :
    IsFiniteMeasure (definition73RadialContactMeasure d epsilon) :=
  ⟨lt_top_iff_ne_top.mpr (definition73RadialContactMeasure_mass d epsilon).2⟩

private instance phaseVolume_sigmaFinite :
    SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

theorem isSFinite_surfaceParameterMeasure (epsilon : ℝ) (anchor : PhasePoint d) :
    SFinite (surfaceParameterMeasure epsilon anchor) := by
  letI : IsFiniteMeasure (definition73RadialContactMeasure d epsilon) :=
    radialContact_finite epsilon
  letI : SFinite ((volume : Measure ℝ).prod
      (definition73RadialContactMeasure d epsilon)) := inferInstance
  letI : SFinite (surfaceBase d epsilon) := by
    unfold surfaceBase
    infer_instance
  unfold surfaceParameterMeasure
  infer_instance

/-- Exact ordered integral of the independently constructed parameter law.
The SAME test retains all original coordinates; no factorization is used. -/
theorem lintegral_anchoredSurfaceMeasure (epsilon : ℝ) (anchor : PhasePoint d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ joint, Q joint ∂anchoredSurfaceMeasure epsilon anchor =
      ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius,
        ENNReal.ofReal (-min (-⟪velocity - anchor.2, radius⟫_ℝ / epsilon) 0) *
          Q (time, (recoveredIncoming epsilon radius time
              (velocity, anchor.2) anchor.1,
            surfacePhasePair radius time (velocity, anchor.2) anchor.1))
        ∂definition73RadialContactMeasure d epsilon := by
  have hjoint : Measurable (fun parameters : SurfaceParameters d =>
      Q (surfaceDecoder epsilon anchor parameters)) :=
    hQ.comp (measurable_surfaceDecoder epsilon anchor)
  have htest : Measurable (fun parameters : SurfaceParameters d =>
      reverseSurfaceFlux epsilon anchor parameters *
        Q (surfaceDecoder epsilon anchor parameters)) :=
    (measurable_reverseSurfaceFlux epsilon anchor).mul hjoint
  rw [anchoredSurfaceMeasure,
    lintegral_map hQ (measurable_surfaceDecoder epsilon anchor),
    surfaceParameterMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_reverseSurfaceFlux epsilon anchor)
      hjoint, surfaceBase]
  change (∫⁻ parameters : SurfaceParameters d,
    reverseSurfaceFlux epsilon anchor parameters *
      Q (surfaceDecoder epsilon anchor parameters)
    ∂(volume : Measure (Velocity d)).prod
      ((volume : Measure ℝ).prod (definition73RadialContactMeasure d epsilon))) = _
  rw [lintegral_prod _ htest.aemeasurable]
  apply lintegral_congr
  intro velocity
  exact lintegral_prod _ (htest.comp measurable_prodMk_left).aemeasurable

/-- The complementary top phase is integrated with its NATIVE phase
volume through the existing actual reverse contact law. All original
bottoms, both tops, and the signed clock remain in the joint output. -/
def anchoredReverseMeasure (epsilon : ℝ) (anchor : PhasePoint d) :
    Measure (ContactJoint d) :=
  ((volume : Measure (PhasePoint d)) ⊗ₘ
    (reverseContactKernel d epsilon).comap
      (fun partner : PhasePoint d => (partner, anchor))
      (measurable_id.prodMk measurable_const)).map
    (fun point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      (point.2.1, (point.2.2, (point.1, anchor))))

theorem lintegral_anchoredReverseMeasure (epsilon : ℝ) (anchor : PhasePoint d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ joint, Q joint ∂anchoredReverseMeasure epsilon anchor =
      ∫⁻ partner : PhasePoint d, ∫⁻ output,
        Q (output.1, (output.2, (partner, anchor)))
          ∂reverseContactKernel d epsilon (partner, anchor) := by
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  have hreader : Measurable
      (fun point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
        (point.2.1, (point.2.2, (point.1, anchor)))) := by fun_prop
  have htest : Measurable
      (fun point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
        Q (point.2.1, (point.2.2, (point.1, anchor)))) := hQ.comp hreader
  rw [anchoredReverseMeasure, lintegral_map hQ hreader,
    Measure.lintegral_compProd htest]
  rfl

/-- The essential fixed-velocity slice. Only the first ORIGINAL top
position is integrated; the second full top phase is held pointwise fixed.
Its reverse contact law is the exact contact-surface density below. -/
theorem lintegral_reverseContact_fixedVelocity_surface (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d) (velocity : Velocity d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ position : Velocity d, ∫⁻ output,
      Q (output.1, (output.2, ((position, velocity), anchor)))
        ∂reverseContactKernel d epsilon ((position, velocity), anchor)) =
      ∫⁻ time : ℝ, ∫⁻ radius,
        ENNReal.ofReal (-min (-⟪velocity - anchor.2, radius⟫_ℝ / epsilon) 0) *
          Q (time, (recoveredIncoming epsilon radius time
              (velocity, anchor.2) anchor.1,
            surfacePhasePair radius time (velocity, anchor.2) anchor.1))
        ∂definition73RadialContactMeasure d epsilon := by
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  let G : Velocity d × ℝ → ℝ≥0∞ := fun point =>
    Q (point.2,
      (recoveredIncoming epsilon (point.1 + point.2 • (velocity - anchor.2))
        point.2 (velocity, anchor.2) anchor.1,
       ((point.1 + anchor.1, velocity), anchor)))
  have hG : Measurable G := by
    apply hQ.comp
    unfold recoveredIncoming surfacePhasePair reversedSecondPositionShift
      HardSphere.collisionMap HardSphere.postVelocity HardSphere.postPartnerVelocity
      HardSphere.collisionCoefficient
    fun_prop
  have hinner : Measurable (fun position : Velocity d =>
      ∫⁻ output, Q (output.1, (output.2, ((position, velocity), anchor)))
        ∂reverseContactKernel d epsilon ((position, velocity), anchor)) := by
    let kernel := (reverseContactKernel d epsilon).comap
      (fun position : Velocity d => ((position, velocity), anchor)) (by fun_prop)
    have hcoordinates : Measurable
        (fun point : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) =>
          (point.2.1, (point.2.2, ((point.1, velocity), anchor)))) := by fun_prop
    exact (hQ.comp hcoordinates).lintegral_kernel_prod_right' (κ := kernel)
  symm
  calc
    _ = ∫⁻ x, ∫⁻ reversedTime, G (x, -reversedTime)
        ∂(definition73RadialTimeMeasure x (-(velocity - anchor.2)) epsilon).withDensity
          (definition73RadialFlux x (-(velocity - anchor.2))) := by
      simpa only [G, sub_add_cancel, surfacePhasePair] using
        lintegral_reversedFluxSurface_eq_radialTime hd he (velocity - anchor.2) hG
    _ = ∫⁻ x, ∫⁻ output,
        Q (-output.1, (reversePair output.2, ((x + anchor.1, velocity), anchor)))
          ∂definition73RegularContactKernel d .C
            (epsilon, reversePair ((x + anchor.1, velocity), anchor)) := by
      apply lintegral_congr
      intro x
      let top : PhasePoint d × PhasePoint d := ((x + anchor.1, velocity), anchor)
      have htest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          Q (-output.1, (reversePair output.2, top))) :=
        hQ.comp (measurable_fst.neg.prodMk
          ((measurable_reversePair.comp measurable_snd).prodMk measurable_const))
      have houtput : Measurable (fun time : ℝ =>
          (time, definition73SerialOutput .C epsilon (time, reversePair top))) :=
        measurable_id.prodMk
          ((continuous_definition73SerialOutput .C epsilon).measurable.comp
            (measurable_id.prodMk measurable_const))
      rw [definition73RegularContactKernel_eq_radialTimeFlux_pushforward .C epsilon
        (reversePair top), lintegral_map htest houtput]
      have hrelative : (reversePair top).1.1 - (reversePair top).2.1 = x := by
        simp only [top, reversePair, add_sub_cancel_right]
      have hvelocity : (reversePair top).1.2 - (reversePair top).2.2 =
          -(velocity - anchor.2) := by
        dsimp only [top, reversePair]
        module
      rw [hrelative, hvelocity]
      apply lintegral_congr
      intro reversedTime
      have hsurface : surfacePhasePair (x + (-reversedTime) • (velocity - anchor.2))
          (-reversedTime) (velocity, anchor.2) anchor.1 = top := by
        simp only [surfacePhasePair, top, add_sub_cancel_right, Prod.mk.eta]
      simp only [G, recoveredIncoming_eq_reverseSerial, hsurface, neg_neg]
      rfl
    _ = ∫⁻ x, ∫⁻ output,
        Q (output.1, (output.2, ((x + anchor.1, velocity), anchor)))
          ∂reverseContactKernel d epsilon ((x + anchor.1, velocity), anchor) := by
      apply lintegral_congr
      intro x
      have htest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          Q (output.1, (output.2, ((x + anchor.1, velocity), anchor)))) :=
        hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      rw [reverseContactKernel_apply, lintegral_map htest measurable_reverseOutput]
      rfl
    _ = _ := (measurePreserving_add_right (volume : Measure (Velocity d))
      anchor.1).lintegral_comp hinner

/-- At EVERY supplied original top-second phase, the true complementary
top-volume/reverse-contact law equals the independently constructed surface
integral. Both bottom phases, both tops, and signed time remain in SAME Q. -/
theorem lintegral_reverseContact_anchor_surface (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ partner : PhasePoint d, ∫⁻ output,
      Q (output.1, (output.2, (partner, anchor)))
        ∂reverseContactKernel d epsilon (partner, anchor)) =
      ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius,
        ENNReal.ofReal (-min (-⟪velocity - anchor.2, radius⟫_ℝ / epsilon) 0) *
          Q (time, (recoveredIncoming epsilon radius time
              (velocity, anchor.2) anchor.1,
            surfacePhasePair radius time (velocity, anchor.2) anchor.1))
        ∂definition73RadialContactMeasure d epsilon := by
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  have hinner : Measurable (fun partner : PhasePoint d =>
      ∫⁻ output, Q (output.1, (output.2, (partner, anchor)))
        ∂reverseContactKernel d epsilon (partner, anchor)) := by
    let kernel := (reverseContactKernel d epsilon).comap
      (fun partner : PhasePoint d => (partner, anchor))
      (measurable_id.prodMk measurable_const)
    have hcoordinates : Measurable
        (fun point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
          (point.2.1, (point.2.2, (point.1, anchor)))) := by fun_prop
    exact (hQ.comp hcoordinates).lintegral_kernel_prod_right' (κ := kernel)
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ position : Velocity d, ∫⁻ output,
        Q (output.1, (output.2, ((position, velocity), anchor)))
          ∂reverseContactKernel d epsilon ((position, velocity), anchor) :=
      lintegral_prod_symm _ hinner.aemeasurable
    _ = _ := lintegral_congr fun velocity =>
      lintegral_reverseContact_fixedVelocity_surface hd he anchor velocity hQ

/-- Full joint measure equality, not only tests of an outgoing marginal.
The right side was independently constructed before comparison. -/
theorem anchoredReverseMeasure_eq_surface (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d) :
    anchoredReverseMeasure epsilon anchor = anchoredSurfaceMeasure epsilon anchor := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_anchoredReverseMeasure epsilon anchor hQ,
    lintegral_anchoredSurfaceMeasure epsilon anchor hQ]
  exact lintegral_reverseContact_anchor_surface hd he anchor hQ

/-- Keep one actual ordered bottom slot alongside the COMPLETE joint state.
This is a distribution coordinate, not conditioning on a null singleton. -/
def retainBottomSlot (slot : Fin 2) (joint : ContactJoint d) :
    PhasePoint d × ContactJoint d :=
  (definition73PhasePairAtSlot joint.2.1 slot, joint)

theorem measurable_retainBottomSlot (slot : Fin 2) :
    Measurable (retainBottomSlot (d := d) slot) := by
  unfold retainBottomSlot definition73PhasePairAtSlot
  split_ifs <;> fun_prop

/-- Exact independently constructed surface representation of the literal
bottom-parameter distribution at every supplied top anchor. No bottom
phase is integrated against an assumed independent marginal measure. -/
theorem anchoredReverseMeasure_map_retainedBottomSlot (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d) (slot : Fin 2) :
    (anchoredReverseMeasure epsilon anchor).map (retainBottomSlot slot) =
      (surfaceParameterMeasure epsilon anchor).map
        (fun parameters => retainBottomSlot slot (surfaceDecoder epsilon anchor parameters)) := by
  rw [anchoredReverseMeasure_eq_surface hd he anchor, anchoredSurfaceMeasure,
    Measure.map_map (measurable_retainBottomSlot slot)
      (measurable_surfaceDecoder epsilon anchor)]
  rfl

end

end Boltzmann.Molecule.FixedTopContactSurface
