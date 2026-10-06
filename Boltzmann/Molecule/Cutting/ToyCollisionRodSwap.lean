module

public import Boltzmann.Molecule.Definition73RegularContactKernel

/-!
# Actual serial collision at an affine crossing with fixed rank offsets

Two affine ghost coordinates coincide at the stated event time. Giving
their physical rank particles the offsets r*epsilon and (r+1)*epsilon
places them at contact. The original C serial rule then exchanges the
ghost phases while keeping each physical rank offset on its own particle.
The virtual positions, normal, incoming sign, and contact kernel are all
the original Definition 7.3 objects. This is one local collision identity;
it does not assert a globally consistent molecule reader or support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

private theorem rod_contact_displacement
    {d : ℕ} (direction : Velocity d) (epsilon rank x y v w t : ℝ)
    (hcross : x + t * v = y + t * w) :
    (x + rank * epsilon) • direction - (y + (rank + 1) * epsilon) • direction +
      t • (v • direction - w • direction) = (-epsilon) • direction := by
  rw [← sub_smul, ← sub_smul, smul_smul, ← add_smul]
  congr 1
  nlinarith [hcross]

/-- The original normal and C output at one actual affine crossing, with
the physical rank offsets retained in both outgoing virtual positions. -/
theorem toy_definition73_rod_crossing_serial
    {d : ℕ} (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (rank x y v w t : ℝ)
    (hcross : x + t * v = y + t * w) :
    let incoming : PhasePoint d × PhasePoint d :=
      (((x + rank * epsilon) • direction, v • direction),
        ((y + (rank + 1) * epsilon) • direction, w • direction))
    definition73ContactNormal epsilon (t, incoming) = -direction ∧
      HardSphere.collisionCoefficient incoming.1.2 incoming.2.2
        (definition73ContactNormal epsilon (t, incoming)) = w - v ∧
      definition73SerialOutput .C epsilon (t, incoming) =
        (((y + rank * epsilon) • direction, w • direction),
          ((x + (rank + 1) * epsilon) • direction, v • direction)) := by
  dsimp only
  have hnormal : definition73ContactNormal epsilon
      (t, (((x + rank * epsilon) • direction, v • direction),
        ((y + (rank + 1) * epsilon) • direction, w • direction))) = -direction := by
    unfold definition73ContactNormal
    rw [rod_contact_displacement direction epsilon rank x y v w t hcross,
      smul_smul, mul_neg, inv_mul_cancel₀ hepsilon.ne', neg_one_smul]
  have hinner : ⟪direction, direction⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit]
    norm_num
  have hcoefficient : HardSphere.collisionCoefficient (v • direction) (w • direction)
      (-direction) = w - v := by
    simp only [HardSphere.collisionCoefficient, inner_neg_right, inner_sub_left,
      real_inner_smul_left, hinner, mul_one]
    ring
  refine ⟨hnormal, by rw [hnormal, hcoefficient], ?_⟩
  have hfirst : HardSphere.postVelocity (v • direction) (w • direction) (-direction) =
      w • direction := by
    rw [HardSphere.postVelocity, hcoefficient]
    module
  have hsecond : HardSphere.postPartnerVelocity (v • direction) (w • direction)
      (-direction) = v • direction := by
    rw [HardSphere.postPartnerVelocity, hcoefficient]
    module
  dsimp only [definition73SerialOutput]
  rw [hnormal, hfirst, hsecond]
  apply Prod.ext <;> apply Prod.ext
  · calc
      (x + rank * epsilon) • direction + t • (v • direction - w • direction) =
          (x + rank * epsilon + t * (v - w)) • direction := by module
      _ = (y + rank * epsilon) • direction :=
        congrArg (fun scalar : ℝ => scalar • direction) (by nlinarith [hcross])
  · rfl
  · calc
      (y + (rank + 1) * epsilon) • direction + t • (w • direction - v • direction) =
          (y + (rank + 1) * epsilon + t * (w - v)) • direction := by module
      _ = (x + (rank + 1) * epsilon) • direction :=
        congrArg (fun scalar : ℝ => scalar • direction) (by nlinarith [hcross])
  · rfl

/-- If the left physical particle approaches the right one, this same
crossing is an actual strict incoming contact and its original regular
contact kernel is the Dirac measure at the stated time and swapped phases.
No totalized zero-kernel branch or new contact law is used. -/
theorem toy_definition73_rod_crossing_regular_kernel
    {d : ℕ} (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (rank x y v w t : ℝ)
    (hcross : x + t * v = y + t * w) (hincoming : w < v) :
    let incoming : PhasePoint d × PhasePoint d :=
      (((x + rank * epsilon) • direction, v • direction),
        ((y + (rank + 1) * epsilon) • direction, w • direction))
    t ∈ definition73IncomingTimes (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2) ∧
      ‖incoming.1.1 - incoming.2.1 + t • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
      definition73RegularContactKernel d .C (epsilon, incoming) =
        Measure.dirac (t,
          (((y + rank * epsilon) • direction, w • direction),
            ((x + (rank + 1) * epsilon) • direction, v • direction))) := by
  dsimp only
  have hinner : ⟪direction, direction⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit]
    norm_num
  have ht : t ∈ definition73IncomingTimes
      ((x + rank * epsilon) • direction - (y + (rank + 1) * epsilon) • direction)
      (v • direction - w • direction) := by
    change ⟪v • direction - w • direction,
      (x + rank * epsilon) • direction - (y + (rank + 1) * epsilon) • direction +
        t • (v • direction - w • direction)⟫_ℝ < 0
    rw [rod_contact_displacement direction epsilon rank x y v w t hcross]
    rw [← sub_smul, real_inner_smul_left, real_inner_smul_right, hinner, mul_one]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hincoming) (neg_neg_of_pos hepsilon)
  have hc : ‖(x + rank * epsilon) • direction -
      (y + (rank + 1) * epsilon) • direction +
        t • (v • direction - w • direction)‖ = epsilon := by
    rw [rod_contact_displacement direction epsilon rank x y v w t hcross,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hepsilon, hunit, mul_one]
  refine ⟨ht, hc, ?_⟩
  rw [definition73RegularContactKernel_eq_dirac .C
    (((x + rank * epsilon) • direction, v • direction),
      ((y + (rank + 1) * epsilon) • direction, w • direction)) ht hc]
  exact congrArg (fun output : PhasePoint d × PhasePoint d => Measure.dirac (t, output))
    (toy_definition73_rod_crossing_serial direction hunit epsilon hepsilon
      rank x y v w t hcross).2.2

end

end Boltzmann.Molecule
