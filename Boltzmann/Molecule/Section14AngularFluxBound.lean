module

public import Boltzmann.Molecule.Section14AngularDraw

/-!
# Section 14: the native angular flux is bounded by the original pair speed

C reverses both velocities and O retains them; either original anchored
slot gives the same relative speed. Cauchy--Schwarz on the actual unit
sphere bounds the single native flux without contact or density premises.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical FixedTopSlotSurface
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem inner_flux_le {d : ℕ} (velocity : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪velocity, (omega : Velocity d)⟫_ℝ) 0 ≤ ‖velocity‖ := by
  have scalar : -min (⟪velocity, (omega : Velocity d)⟫_ℝ) 0 ≤ |⟪velocity, (omega : Velocity d)⟫_ℝ| := by
    rcases le_total (⟪velocity, (omega : Velocity d)⟫_ℝ) 0 with negative | positive
    · rw [min_eq_left negative]
      exact neg_le_abs _
    · rw [min_eq_right positive, neg_zero]
      exact abs_nonneg _
  have bound := abs_real_inner_le_norm velocity (omega : Velocity d)
  rw [HardSphere.CollisionNormal.norm_coe, mul_one] at bound
  exact scalar.trans bound

private theorem anchor_free_speed {d : ℕ} (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ)
    (anchor : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    (section14AngularDraw kind slot epsilon anchor parameters).2.2 ≤
      ENNReal.ofReal (1 + ‖anchor.2 - (section14AngularDraw kind slot epsilon anchor parameters).1.2‖) := by
  cases kind
  · change ENNReal.ofReal (-min (⟪-anchor.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ) 0) ≤
      ENNReal.ofReal (1 + ‖anchor.2 - -parameters.2.2‖)
    apply ENNReal.ofReal_le_ofReal
    have speed : ‖-anchor.2 - parameters.2.2‖ = ‖anchor.2 - -parameters.2.2‖ := by
      rw [show -anchor.2 - parameters.2.2 = -(anchor.2 - -parameters.2.2) by abel, norm_neg]
    have bound := inner_flux_le (-anchor.2 - parameters.2.2) parameters.2.1
    rw [speed] at bound
    linarith
  · change ENNReal.ofReal (-min (⟪anchor.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ) 0) ≤
      ENNReal.ofReal (1 + ‖anchor.2 - parameters.2.2‖)
    exact ENNReal.ofReal_le_ofReal ((inner_flux_le (anchor.2 - parameters.2.2) parameters.2.1).trans (by linarith))

/-- The actual single angular flux is at most one plus the relative speed
of the same ORIGINAL ordered top pair, for C/O and either anchor slot. -/
theorem section14AngularDraw_flux_le {d : ℕ} (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ)
    (anchor : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let draw := section14AngularDraw kind slot epsilon anchor parameters
    let pair := topAtSlot slot anchor draw.1
    draw.2.2 ≤ ENNReal.ofReal (1 + ‖pair.1.2 - pair.2.2‖) := by
  have bound := anchor_free_speed kind slot epsilon anchor parameters
  fin_cases slot
  · exact bound
  · change _ ≤ ENNReal.ofReal (1 + ‖(section14AngularDraw kind 1 epsilon anchor parameters).1.2 - anchor.2‖)
    rw [norm_sub_rev]
    exact bound

end

end Boltzmann.Molecule
