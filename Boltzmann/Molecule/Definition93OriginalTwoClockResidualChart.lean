module

public import Boltzmann.Basic.PhaseSpace

/-!
# The original two-clock serial residual coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), equations (9.33)--(9.34),
printed pages 79--80. The two original serial trajectory residuals form
an explicit measurable equivalence whenever the two real clocks differ.
The inverse retains both endpoint phases and both signed clocks exactly.
Its zero residual is the original common phase forced by the constraints.

All natural dimensions, including zero, are retained. No contact, time
domain, source law, endpoint bound, or velocity separation is assumed.
This module proves coordinates only: no measure/Jacobian formula, singular
fiber evaluation, source identification, or Proposition 9.3 gain is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoClockResidualChart

noncomputable section

variable {d : ℕ}

/-- The two literal original position residuals, in their printed order. -/
def residual (t1 t2 : ℝ) (z1 z7 phase : PhasePoint d) : PhasePoint d :=
  (phase.1 - z1.1 + t1 • (phase.2 - z1.2),
    z7.1 - phase.1 + t2 • (z7.2 - phase.2))

/-- Explicit reconstruction from the two residuals. This expression is
total, but it is an inverse only when the original clocks differ. -/
def inverseResidual (t1 t2 : ℝ) (z1 z7 r : PhasePoint d) : PhasePoint d :=
  let velocity := (t2 - t1)⁻¹ •
    ((z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2) - r.1 - r.2)
  (z1.1 + t1 • z1.2 + r.1 - t1 • velocity, velocity)

private theorem inverseResidual_residual (t1 t2 : ℝ) (different : t1 ≠ t2)
    (z1 z7 phase : PhasePoint d) :
    inverseResidual t1 t2 z1 z7 (residual t1 t2 z1 z7 phase) = phase := by
  have gap_ne : t2 - t1 ≠ 0 := sub_ne_zero.mpr different.symm
  have velocity_eq :
      (inverseResidual t1 t2 z1 z7 (residual t1 t2 z1 z7 phase)).2 = phase.2 := by
    change (t2 - t1)⁻¹ •
      ((z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2) -
        (phase.1 - z1.1 + t1 • (phase.2 - z1.2)) -
        (z7.1 - phase.1 + t2 • (z7.2 - phase.2))) = phase.2
    rw [show (z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2) -
        (phase.1 - z1.1 + t1 • (phase.2 - z1.2)) -
        (z7.1 - phase.1 + t2 • (z7.2 - phase.2)) =
          (t2 - t1) • phase.2 by module]
    exact inv_smul_smul₀ gap_ne phase.2
  apply Prod.ext
  · change z1.1 + t1 • z1.2 + (residual t1 t2 z1 z7 phase).1 -
      t1 • (inverseResidual t1 t2 z1 z7 (residual t1 t2 z1 z7 phase)).2 = phase.1
    rw [velocity_eq]
    change z1.1 + t1 • z1.2 +
      (phase.1 - z1.1 + t1 • (phase.2 - z1.2)) - t1 • phase.2 = phase.1
    module
  · exact velocity_eq

private theorem residual_inverseResidual (t1 t2 : ℝ) (different : t1 ≠ t2)
    (z1 z7 r : PhasePoint d) :
    residual t1 t2 z1 z7 (inverseResidual t1 t2 z1 z7 r) = r := by
  have gap_ne : t2 - t1 ≠ 0 := sub_ne_zero.mpr different.symm
  let velocity := (inverseResidual t1 t2 z1 z7 r).2
  have gap_velocity : (t2 - t1) • velocity =
      (z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2) - r.1 - r.2 := by
    change (t2 - t1) • ((t2 - t1)⁻¹ •
      ((z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2) - r.1 - r.2)) = _
    exact smul_inv_smul₀ gap_ne _
  apply Prod.ext
  · change (z1.1 + t1 • z1.2 + r.1 - t1 • velocity) - z1.1 +
      t1 • (velocity - z1.2) = r.1
    module
  · change z7.1 - (z1.1 + t1 • z1.2 + r.1 - t1 • velocity) +
      t2 • (z7.2 - velocity) = r.2
    calc
      _ = r.2 + (((z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2) -
          r.1 - r.2) - (t2 - t1) • velocity) := by module
      _ = r.2 := by rw [gap_velocity, sub_self, add_zero]

/-- Genuine residual coordinates on the original position/velocity carrier,
with no change to the two original real clocks or fixed endpoint phases. -/
def residualChart (t1 t2 : ℝ) (different : t1 ≠ t2)
    (z1 z7 : PhasePoint d) : PhasePoint d ≃ᵐ PhasePoint d where
  toEquiv :=
    { toFun := residual t1 t2 z1 z7
      invFun := inverseResidual t1 t2 z1 z7
      left_inv := inverseResidual_residual t1 t2 different z1 z7
      right_inv := residual_inverseResidual t1 t2 different z1 z7 }
  measurable_toFun := by
    change Measurable (residual t1 t2 z1 z7)
    unfold residual
    fun_prop
  measurable_invFun := by
    change Measurable (inverseResidual t1 t2 z1 z7)
    unfold inverseResidual
    fun_prop

/-- The chart reads precisely the original two serial residuals. -/
theorem residualChart_apply (t1 t2 : ℝ) (different : t1 ≠ t2)
    (z1 z7 phase : PhasePoint d) :
    residualChart t1 t2 different z1 z7 phase =
      (phase.1 - z1.1 + t1 • (phase.2 - z1.2),
        z7.1 - phase.1 + t2 • (z7.2 - phase.2)) := rfl

/-- The chart's inverse is the explicit signed-time reconstruction. -/
theorem residualChart_symm_apply (t1 t2 : ℝ) (different : t1 ≠ t2)
    (z1 z7 r : PhasePoint d) :
    (residualChart t1 t2 different z1 z7).symm r =
      inverseResidual t1 t2 z1 z7 r := rfl

/-- Zero residual recovers the SAME common phase in (9.34), with the
original two clocks and original endpoint transport positions. -/
theorem residualChart_symm_zero (t1 t2 : ℝ) (different : t1 ≠ t2)
    (z1 z7 : PhasePoint d) :
    let velocity := (t2 - t1)⁻¹ •
      ((z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2))
    (residualChart t1 t2 different z1 z7).symm 0 =
      (z1.1 + t1 • z1.2 - t1 • velocity, velocity) := by
  change
    (z1.1 + t1 • z1.2 + (0 : Velocity d) - t1 • ((t2 - t1)⁻¹ •
        ((z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2) - 0 - 0)),
      (t2 - t1)⁻¹ • ((z7.1 + t2 • z7.2) - (z1.1 + t1 • z1.2) - 0 - 0)) = _
  simp only [sub_zero, add_zero]

end

end Boltzmann.Molecule.OriginalTwoClockResidualChart
