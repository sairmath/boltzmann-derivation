module

public import Boltzmann.Molecule.Definition73CollisionSurfaceOutputReversal
public import Boltzmann.HardSphere.CollisionMeasure

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: the exact fixed-surface collision slice integral

Locked source: arXiv:2408.07818v3, equation (1.14), equation (7.3), and
Remark 7.4(1), printed pages 6 and 64--65. Fix the actual radius-epsilon
surface point `r` and a real time `t`. The outer integral below uses ordinary
volume on the ordered velocity pair, and the inner integral uses ordinary
volume on the second incoming zero-time position `b`.

The normal `epsilon⁻¹ • r` is fixed throughout the velocity substitution,
and its unit norm is derived from the actual radius equation. The existing
fixed-normal collision change of variables and the exact C surface-output
identities give the reversed flux and the literal second-position shift.
For each fixed new velocity pair, ordinary translation invariance removes
that shift from the `b` integral. No factor is normalized or canceled.

This is an equality of actual nonnegative integrals, allowing infinite
values. Measurability of the original ordered phase-pair test is explicit.
No input-dependent-normal measure-preservation claim, contact-time volume
replacement, finiteness, incoming-sign, outgoing-measure domination, or
prefix absolute-continuity premise is introduced. Time and surface
integration for the full outgoing marginal remain a separate step.
-/

namespace Boltzmann.Molecule

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- On each actual fixed contact surface and time slice, collision reversal
in the outer ordered velocity pair and translation of the inner second
position give precisely the opposite-sign-flux phase integral. -/
theorem lintegral_definition73CollisionSurfaceSlice_reversal
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (r : Velocity d) (hr : ‖r‖ = epsilon) (t : ℝ)
    {G : PhasePoint d × PhasePoint d → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d,
      definition73IncomingFlux epsilon
          (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2))) *
        G (definition73SerialOutput .C epsilon
          (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2))))) =
      ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        ENNReal.ofReal (-min (-⟪w.1 - w.2, r⟫_ℝ / epsilon) 0) *
          G ((r - t • (w.1 - w.2) + b, w.1), (b, w.2)) := by
  let omega : Velocity d := epsilon⁻¹ • r
  let input (v : Velocity d × Velocity d) (b : Velocity d) :
      ℝ × (PhasePoint d × PhasePoint d) :=
    (t, ((r - t • (v.1 - v.2) + b, v.1), (b, v.2)))
  let weight (w : Velocity d × Velocity d) : ℝ≥0∞ :=
    ENNReal.ofReal (-min (-⟪w.1 - w.2, r⟫_ℝ / epsilon) 0)
  let output (w : Velocity d × Velocity d) (b : Velocity d) :
      PhasePoint d × PhasePoint d :=
    ((r - t • (w.1 - w.2) + b, w.1), (b, w.2))
  let shift (w : Velocity d × Velocity d) : Velocity d :=
    t • ((HardSphere.collisionMap w.1 w.2 omega).2 - w.2)
  have hunit : ‖omega‖ = 1 := by
    dsimp only [omega]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he, hr,
      inv_mul_cancel₀ he.ne']
  change (∫⁻ v : Velocity d × Velocity d, ∫⁻ b : Velocity d,
      definition73IncomingFlux epsilon (input v b) *
        G (definition73SerialOutput .C epsilon (input v b))) =
    ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d, weight w * G (output w b)
  calc
    _ = ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        definition73IncomingFlux epsilon (input (HardSphere.collisionMap w.1 w.2 omega) b) *
          G (definition73SerialOutput .C epsilon
            (input (HardSphere.collisionMap w.1 w.2 omega) b)) :=
      (HardSphere.lintegral_collisionMap omega hunit
        (fun v : Velocity d × Velocity d ↦ ∫⁻ b : Velocity d,
          definition73IncomingFlux epsilon (input v b) *
            G (definition73SerialOutput .C epsilon (input v b)))).symm
    _ = ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        weight w * G (output w (b + shift w)) := by
      apply lintegral_congr
      intro w
      apply lintegral_congr
      intro b
      have hflux := definition73IncomingFlux_collision_surface_reversal
        he r w.1 w.2 b t hr
      have houtput := definition73SerialOutput_collision_surface_reversal
        he r w.1 w.2 b t hr
      simpa only [input, weight, output, shift, omega] using
        (congrArg₂ (fun (flux : ℝ≥0∞) (q : PhasePoint d × PhasePoint d) ↦ flux * G q)
          hflux houtput)
    _ = ∫⁻ w : Velocity d × Velocity d, ∫⁻ b : Velocity d,
        weight w * G (output w b) := by
      apply lintegral_congr
      intro w
      have houtput : Measurable (output w) := by
        dsimp only [output]
        fun_prop
      have htest : Measurable (fun b : Velocity d ↦ weight w * G (output w b)) :=
        measurable_const.mul (hG.comp houtput)
      exact (measurePreserving_add_right (volume : Measure (Velocity d))
        (shift w)).lintegral_comp htest

end

end Boltzmann.Molecule
