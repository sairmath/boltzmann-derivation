module

public import Boltzmann.Molecule.Definition73FixedTopSlotSurface

/-!
# Joint measurability of the actual fixed-top surface profile



Locked arXiv:2408.07818v3, (9.30)--(9.32), printed pages 79--80, and
the actual contact-surface construction in Definition 7.3. The surface
base measure is independent of the supplied anchor. Its actual reverse
flux and complete signed-time/bottom-pair/top-pair decoder are jointly
measurable as the anchor and arbitrary passive parameters vary.

Consequently the SAME measurable joint test has a jointly measurable
surface profile. The required original first-top slot is included; the
existing literal slot orientation gives the statement for either slot.
No measurable-family, finite-profile, contact, radius-sign, dimension,
standard-Borel, source-law or mixed-boundary premise is supplied. This
is not the composition of two contacts or a fixed-output conditional law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ContactSurfaceProfileMeasurable

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open CollisionJointSurfaceReversal
open scoped ENNReal

noncomputable section

private theorem measurable_slotSurfaceDecoder_joint {d : ℕ}
    (epsilon : ℝ) (slot : Fin 2) :
    Measurable (fun p : PhasePoint d × SurfaceParameters d =>
      slotSurfaceDecoder epsilon slot p.1 p.2) := by
  have decoded : Measurable (fun p : PhasePoint d × SurfaceParameters d =>
      surfaceDecoder epsilon p.1 p.2) := by
    unfold surfaceDecoder recoveredIncoming surfacePhasePair reversedSecondPositionShift
      HardSphere.collisionMap HardSphere.postVelocity HardSphere.postPartnerVelocity
      HardSphere.collisionCoefficient
    fun_prop
  exact (measurable_orientJoint slot).comp decoded

/-- At every supplied parameter, the actual surface law is exactly the
anchor-independent base integral with its original reverse flux once. -/
theorem lintegral_surface_profile_eq_base {P : Type*} [MeasurableSpace P] {d : ℕ}
    (epsilon : ℝ) (slot : Fin 2) (anchor : P → PhasePoint d)
    {Q : P × ContactJoint d → ℝ≥0∞} (measurableQ : Measurable Q) (p : P) :
    (∫⁻ parameters : SurfaceParameters d,
      Q (p, slotSurfaceDecoder epsilon slot (anchor p) parameters)
      ∂surfaceParameterMeasure epsilon (anchor p)) =
    ∫⁻ parameters : SurfaceParameters d,
      reverseSurfaceFlux epsilon (anchor p) parameters *
        Q (p, slotSurfaceDecoder epsilon slot (anchor p) parameters)
      ∂surfaceBase d epsilon := by
  exact lintegral_withDensity_eq_lintegral_mul _
    (measurable_reverseSurfaceFlux epsilon (anchor p))
    (measurableQ.comp (measurable_const.prodMk
      (measurable_slotSurfaceDecoder epsilon slot (anchor p))))

/-- Joint measurability follows from the actual anchor-independent base,
not from an assumed measurable family of surface measures. Passive
parameters need only carry a measurable space. Infinite values are allowed. -/
theorem measurable_surface_profile {P : Type*} [MeasurableSpace P] {d : ℕ}
    (epsilon : ℝ) (slot : Fin 2) (anchor : P → PhasePoint d)
    (measurableAnchor : Measurable anchor)
    {Q : P × ContactJoint d → ℝ≥0∞} (measurableQ : Measurable Q) :
    Measurable (fun p : P => ∫⁻ parameters : SurfaceParameters d,
      Q (p, slotSurfaceDecoder epsilon slot (anchor p) parameters)
        ∂surfaceParameterMeasure epsilon (anchor p)) := by
  letI : IsFiniteMeasure (definition73RadialContactMeasure d epsilon) :=
    ⟨lt_top_iff_ne_top.mpr (definition73RadialContactMeasure_mass d epsilon).2⟩
  letI : SFinite (surfaceBase d epsilon) := by
    unfold surfaceBase
    infer_instance
  have decoderInput : Measurable
      (fun p : P × SurfaceParameters d => (anchor p.1, p.2)) :=
    (measurableAnchor.comp measurable_fst).prodMk measurable_snd
  have decoded := (measurable_slotSurfaceDecoder_joint epsilon slot).comp decoderInput
  have tested := measurableQ.comp (measurable_fst.prodMk decoded)
  have flux : Measurable (fun p : P × SurfaceParameters d =>
      reverseSurfaceFlux epsilon (anchor p.1) p.2) := by
    unfold reverseSurfaceFlux
    fun_prop
  have weighted := flux.mul tested
  have integrated := weighted.lintegral_prod_right' (ν := surfaceBase d epsilon)
  have same :
      (fun p : P => ∫⁻ parameters : SurfaceParameters d,
        Q (p, slotSurfaceDecoder epsilon slot (anchor p) parameters)
          ∂surfaceParameterMeasure epsilon (anchor p)) =
      (fun p : P => ∫⁻ parameters : SurfaceParameters d,
        reverseSurfaceFlux epsilon (anchor p) parameters *
          Q (p, slotSurfaceDecoder epsilon slot (anchor p) parameters)
          ∂surfaceBase d epsilon) := by
    funext p
    exact lintegral_surface_profile_eq_base epsilon slot anchor measurableQ p
  rw [same]
  exact integrated

end

end Boltzmann.Molecule.ContactSurfaceProfileMeasurable
