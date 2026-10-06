module

public import Boltzmann.Molecule.Definition73RadialTimeRadiusInversion
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Definition 7.3: radius inversion with the actual incoming spatial parameter

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the radial/time calculation in Proposition 7.5, printed page 66.
The radius integral of the actual radial-time measure is combined with
ordinary incoming-position volume by Tonelli. The resulting time/spatial
integral has the literal strict incoming domain and separation radius.

All dimensions, relative velocities and measurable nonnegative tests are
retained, including infinite integrals and zero velocity. There is no
surface coefficient in this identity and no second ordinary time measure
inside the singular time fiber. This is an aggregate identity in radius,
not a fixed-radius disintegration or the global associated Delta product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Joint radius/position measurability uses the actual radial-time kernel,
including its proved s-finiteness, not a selected measurable replacement. -/
theorem measurable_lintegral_definition73RadialTimeMeasure_radius_position {d : ℕ}
    (u : Velocity d) {G : ℝ × (Velocity d × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    Measurable (fun p : ℝ × Velocity d ↦
      ∫⁻ t, G (p.1, (p.2, t)) ∂definition73RadialTimeMeasure p.2 u p.1) := by
  letI : IsSFiniteKernel (definition73RadialTimeKernel d) :=
    isSFiniteKernel_definition73RadialTimeKernel d
  have htest : Measurable (fun p : ((Velocity d × Velocity d) × ℝ) × ℝ ↦
      G (p.1.2, (p.1.1.1, p.2))) := hG.comp (by fun_prop)
  have hkernel : Measurable (fun q : (Velocity d × Velocity d) × ℝ ↦
      ∫⁻ t, G (q.2, (q.1.1, t)) ∂definition73RadialTimeKernel d q) :=
    htest.lintegral_kernel_prod_right' (κ := definition73RadialTimeKernel d)
  have hparameters : Measurable (fun p : ℝ × Velocity d ↦ ((p.2, u), p.1)) := by
    fun_prop
  change Measurable (fun p : ℝ × Velocity d ↦
    ∫⁻ t, G (p.1, (p.2, t)) ∂definition73RadialTimeKernel d ((p.2, u), p.1))
  exact hkernel.comp hparameters

/-- Positive-radius inversion commutes with incoming-position integration.
The strict incoming time slice becomes the corresponding spatial slice
after Tonelli; no fixed-radius equality is extracted from this aggregate. -/
theorem lintegral_definition73RadialTimeMeasure_radius_position_inversion {d : ℕ}
    (u : Velocity d) {G : ℝ × (Velocity d × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ rho in Ioi (0 : ℝ), ∫⁻ x,
        ∫⁻ t, G (rho, (x, t)) ∂definition73RadialTimeMeasure x u rho =
      ∫⁻ t, ∫⁻ x in {x : Velocity d | ⟪u, x + t • u⟫_ℝ < 0},
        G (‖x + t • u‖, (x, t)) := by
  let S : Set (Velocity d × ℝ) := {p | ⟪u, p.1 + p.2 • u⟫_ℝ < 0}
  let F : Velocity d × ℝ → ℝ≥0∞ :=
    fun p ↦ G (‖p.1 + p.2 • u‖, p)
  have hS : MeasurableSet S :=
    (isOpen_lt
      (by fun_prop : Continuous (fun p : Velocity d × ℝ ↦
        ⟪u, p.1 + p.2 • u⟫_ℝ)) continuous_const).measurableSet
  have hF : Measurable F := hG.comp (by fun_prop)
  have htest : Measurable (S.indicator F) := hF.indicator hS
  calc
    _ = ∫⁻ x, ∫⁻ rho in Ioi (0 : ℝ),
        ∫⁻ t, G (rho, (x, t)) ∂definition73RadialTimeMeasure x u rho :=
      lintegral_lintegral_swap
        (measurable_lintegral_definition73RadialTimeMeasure_radius_position u hG).aemeasurable
    _ = ∫⁻ x, ∫⁻ t in definition73IncomingTimes x u,
        G (‖x + t • u‖, (x, t)) := by
      apply lintegral_congr
      intro x
      have hx : Measurable (fun p : ℝ × ℝ ↦ G (p.1, (x, p.2))) :=
        hG.comp (by fun_prop)
      exact lintegral_definition73RadialTimeMeasure_radius_inversion x u hx
    _ = ∫⁻ x, ∫⁻ t, (S.indicator F) (x, t) := by
      apply lintegral_congr
      intro x
      have hs : MeasurableSet (definition73IncomingTimes x u) :=
        (isOpen_lt
          (by fun_prop : Continuous (fun t : ℝ ↦ ⟪u, x + t • u⟫_ℝ))
          continuous_const).measurableSet
      rw [← lintegral_indicator hs]
      rfl
    _ = ∫⁻ t, ∫⁻ x, (S.indicator F) (x, t) :=
      lintegral_lintegral_swap htest.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro t
      have hs : MeasurableSet {x : Velocity d | ⟪u, x + t • u⟫_ℝ < 0} :=
        (isOpen_lt
          (by fun_prop : Continuous (fun x : Velocity d ↦ ⟪u, x + t • u⟫_ℝ))
          continuous_const).measurableSet
      rw [← lintegral_indicator hs]
      rfl

end

end Boltzmann.Molecule
