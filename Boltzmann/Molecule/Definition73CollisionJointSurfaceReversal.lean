module

public import Boltzmann.Molecule.Definition73CollisionSurfaceSliceIntegral
public import Boltzmann.Molecule.Definition73FluxWeightedDisintegration
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Joint fixed-top surface reversal and exact reversed contact-time mass

Locked source: equations (7.3)--(7.4), Remark 7.7, Definition 8.12,
Proposition 8.14 and Remark 8.15, printed pages 64--74 of the locked paper.

The existing collision surface-slice theorem tests only the outgoing pair.
The equality below retains the SAME jointly measurable test of BOTH the
original incoming pair and the outgoing pair, together with the signed
time. Its explicit recovered incoming positions retain the collision
position shear. Ordinary ordered velocity-pair and second-position volume
is transformed by a fixed-normal collision involution and a translation,
both with unit normalization. The scalar contact surface and the printed
opposite-sign flux are retained, not replaced by unit density.

The second exact identity reverses time in the genuine radial/contact
disintegration. Unlike the existing outgoing domination estimate, it does
not discard the zero-or-Dirac reverse-contact fiber into an inequality.
These are normalization-preserving local steps toward a fixed-top
disintegration. They do NOT yet assemble the full incoming-volume joint
law into an outgoing-volume conditional kernel. In particular, there is
no restriction of a deterministic output law to a prescribed singleton,
no arbitrary-fixed-end operator, and no unrestricted Delta claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CollisionJointSurfaceReversal

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The literal ordered phase pair with contact separation `r` at signed
time `t`, supplied velocities and second zero-time position. -/
def surfacePhasePair {d : ℕ} (r : Velocity d) (t : ℝ)
    (velocities : Velocity d × Velocity d) (secondPosition : Velocity d) :
    PhasePoint d × PhasePoint d :=
  ((r - t • (velocities.1 - velocities.2) + secondPosition, velocities.1),
    (secondPosition, velocities.2))

/-- The actual second-position shift created by collision reversal. -/
def reversedSecondPositionShift {d : ℕ} (epsilon : ℝ) (r : Velocity d) (t : ℝ)
    (outgoingVelocities : Velocity d × Velocity d) : Velocity d :=
  t • ((HardSphere.collisionMap outgoingVelocities.1 outgoingVelocities.2
    (epsilon⁻¹ • r)).2 - outgoingVelocities.2)

/-- Actual original incoming phases recovered from both top velocities,
the top second-position parameter, and the same contact surface and time. -/
def recoveredIncoming {d : ℕ} (epsilon : ℝ) (r : Velocity d) (t : ℝ)
    (outgoingVelocities : Velocity d × Velocity d) (secondPosition : Velocity d) :
    PhasePoint d × PhasePoint d :=
  surfacePhasePair r t
    (HardSphere.collisionMap outgoingVelocities.1 outgoingVelocities.2 (epsilon⁻¹ • r))
    (secondPosition - reversedSecondPositionShift epsilon r t outgoingVelocities)

/-- Translation of the top position parameter exactly recovers the
original pre-translation input, with no branch or coordinate swap. -/
theorem recoveredIncoming_add_shift {d : ℕ} (epsilon : ℝ)
    (r : Velocity d) (t : ℝ) (w : Velocity d × Velocity d) (b : Velocity d) :
    recoveredIncoming epsilon r t w
        (b + reversedSecondPositionShift epsilon r t w) =
      surfacePhasePair r t (HardSphere.collisionMap w.1 w.2 (epsilon⁻¹ • r)) b := by
  simp only [recoveredIncoming, add_sub_cancel_right]

/-- The genuine C update of the recovered original input is the supplied
ordered top pair in the same surface coordinates. Both outgoing branches
and their zero-time positions are retained. -/
theorem serialOutput_recoveredIncoming {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (r : Velocity d) (hr : ‖r‖ = epsilon) (t : ℝ)
    (w : Velocity d × Velocity d) (b : Velocity d) :
    definition73SerialOutput .C epsilon (t, recoveredIncoming epsilon r t w b) =
      surfacePhasePair r t w b := by
  have reversal := definition73SerialOutput_collision_surface_reversal
    he r w.1 w.2 (b - reversedSecondPositionShift epsilon r t w) t hr
  simpa only [recoveredIncoming, surfacePhasePair, reversedSecondPositionShift,
    sub_add_cancel] using reversal

/-- The original incoming negative-part flux is exactly the opposite-sign
top flux; the original denominator epsilon is not normalized away. -/
theorem incomingFlux_recoveredIncoming {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (r : Velocity d) (hr : ‖r‖ = epsilon) (t : ℝ)
    (w : Velocity d × Velocity d) (b : Velocity d) :
    definition73IncomingFlux epsilon (t, recoveredIncoming epsilon r t w b) =
      ENNReal.ofReal (-min (-⟪w.1 - w.2, r⟫_ℝ / epsilon) 0) := by
  exact definition73IncomingFlux_collision_surface_reversal
    he r w.1 w.2 (b - reversedSecondPositionShift epsilon r t w) t hr

/-- Genuine joint slice transport. The old incoming phases remain in the
test after the velocity involution and second-position translation. Thus
this identity is stronger than an outgoing-marginal estimate and does not
replace a general joint observable by a product or an outgoing-only test. -/
theorem lintegral_collisionSurfaceSlice_joint_reversal
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (r : Velocity d) (hr : ‖r‖ = epsilon) (t : ℝ)
    {Q : ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d,
      definition73IncomingFlux epsilon (t, surfacePhasePair r t v b) *
        Q (t, (surfacePhasePair r t v b,
          definition73SerialOutput .C epsilon (t, surfacePhasePair r t v b)))) =
      ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        ENNReal.ofReal (-min (-⟪w.1 - w.2, r⟫_ℝ / epsilon) 0) *
          Q (t, (recoveredIncoming epsilon r t w b, surfacePhasePair r t w b)) := by
  let omega : Velocity d := epsilon⁻¹ • r
  let weight (w : Velocity d × Velocity d) : ℝ≥0∞ :=
    ENNReal.ofReal (-min (-⟪w.1 - w.2, r⟫_ℝ / epsilon) 0)
  have hunit : ‖omega‖ = 1 := by
    dsimp only [omega]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he, hr,
      inv_mul_cancel₀ he.ne']
  change (∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d,
      definition73IncomingFlux epsilon (t, surfacePhasePair r t v b) *
        Q (t, (surfacePhasePair r t v b,
          definition73SerialOutput .C epsilon (t, surfacePhasePair r t v b)))) =
    ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d,
      weight w * Q (t, (recoveredIncoming epsilon r t w b, surfacePhasePair r t w b))
  calc
    _ = ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        definition73IncomingFlux epsilon
            (t, surfacePhasePair r t (HardSphere.collisionMap w.1 w.2 omega) b) *
          Q (t, (surfacePhasePair r t (HardSphere.collisionMap w.1 w.2 omega) b,
            definition73SerialOutput .C epsilon
              (t, surfacePhasePair r t (HardSphere.collisionMap w.1 w.2 omega) b))) :=
      (HardSphere.lintegral_collisionMap omega hunit
        (fun v : Velocity d × Velocity d => ∫⁻ b : Velocity d,
          definition73IncomingFlux epsilon (t, surfacePhasePair r t v b) *
            Q (t, (surfacePhasePair r t v b,
              definition73SerialOutput .C epsilon (t, surfacePhasePair r t v b))))).symm
    _ = ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        weight w *
          Q (t, (recoveredIncoming epsilon r t w
              (b + reversedSecondPositionShift epsilon r t w),
            surfacePhasePair r t w (b + reversedSecondPositionShift epsilon r t w))) := by
      apply lintegral_congr
      intro w
      apply lintegral_congr
      intro b
      rw [recoveredIncoming_add_shift]
      have flux := definition73IncomingFlux_collision_surface_reversal he r w.1 w.2 b t hr
      have phases := definition73SerialOutput_collision_surface_reversal he r w.1 w.2 b t hr
      simpa only [surfacePhasePair, reversedSecondPositionShift, omega, weight] using
        congrArg₂ (fun (a : ℝ≥0∞) (outgoing : PhasePoint d × PhasePoint d) =>
          a * Q (t, (surfacePhasePair r t (HardSphere.collisionMap w.1 w.2 omega) b,
            outgoing))) flux phases
    _ = _ := by
      apply lintegral_congr
      intro w
      have hcoordinates : Measurable (fun b : Velocity d =>
          (t, (recoveredIncoming epsilon r t w b, surfacePhasePair r t w b))) := by
        unfold recoveredIncoming surfacePhasePair
        fun_prop
      have htest : Measurable (fun b : Velocity d =>
          weight w * Q (t, (recoveredIncoming epsilon r t w b, surfacePhasePair r t w b))) :=
        measurable_const.mul (hQ.comp hcoordinates)
      exact (measurePreserving_add_right (volume : Measure (Velocity d))
        (reversedSecondPositionShift epsilon r t w)).lintegral_comp htest

/-- Exact reversed radial/time disintegration, preserving the full signed
time test and the actual reverse zero-or-Dirac fiber. No bound by ordinary
volume, contact-existence hypothesis, or discarded indicator is used. -/
theorem lintegral_reversedFluxSurface_eq_radialTime
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (u : Velocity d) {F : Velocity d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t : ℝ, ∫⁻ r,
      ENNReal.ofReal (-min (-⟪u, r⟫_ℝ / epsilon) 0) * F (r - t • u, t)
        ∂definition73RadialContactMeasure d epsilon) =
      ∫⁻ x, ∫⁻ s, F (x, -s)
        ∂(definition73RadialTimeMeasure x (-u) epsilon).withDensity
          (definition73RadialFlux x (-u)) := by
  have reversed := lintegral_definition73RadialIncomingDisintegration_withFlux hd he (-u)
    (F := fun p : Velocity d × ℝ => F (p.1, -p.2))
    (hF.comp (measurable_fst.prodMk measurable_snd.neg))
  calc
    _ = ∫⁻ s : ℝ, ∫⁻ r,
        ENNReal.ofReal (-min (-⟪u, r⟫_ℝ / epsilon) 0) * F (r - (-s) • u, -s)
          ∂definition73RadialContactMeasure d epsilon :=
      (lintegral_neg_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ => ∫⁻ r,
          ENNReal.ofReal (-min (-⟪u, r⟫_ℝ / epsilon) 0) * F (r - t • u, t)
            ∂definition73RadialContactMeasure d epsilon)).symm
    _ = _ := by
      simpa only [inner_neg_left, neg_smul, smul_neg] using reversed.symm

end
end Boltzmann.Molecule.CollisionJointSurfaceReversal
