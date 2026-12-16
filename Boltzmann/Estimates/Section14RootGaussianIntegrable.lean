module

public import Boltzmann.Estimates.Section14RootClassGaussianBound

/-! # Proposition 14.4: integrability of the actual root Gaussian majorant -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped InnerProductSpace
noncomputable section

/-- The incoming Gaussian majorant is integrable against the original
clock, full-sphere and partner-velocity measure. The previously proved
hard-sphere Gaussian moment supplies the velocity/sphere factor; the
finite clock interval supplies the remaining factor. Consumer: actual
P14.4 infinite coefficient/integral interchange, then P6.1/Theorem1. -/
theorem integrable_section14RootGaussianIntegrand {d : ℕ} {b : ℝ} (positive : 0 < b)
    (time : ℝ) (rootPhase : PhasePoint d) :
    Integrable (section14RootGaussianIntegrand b time rootPhase)
      (Measure.prod (volume : Measure ℝ)
        (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))) := by
  have clockFinite : (volume : Measure ℝ) (Set.Ioo 0 time) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have clock : Integrable ((Set.Ioo 0 time).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) clockFinite).integrable_indicator measurableSet_Ioo
  have angular := ((integrable_collisionKernel_mul_gaussian positive rootPhase.2).swap).const_mul
    (Real.exp (-b * ‖rootPhase.2‖ ^ 2))
  apply (clock.mul_prod angular).congr
  apply Filter.Eventually.of_forall
  intro parameters
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · simp only [section14RootGaussianIntegrand, ite_eq_left member, Set.indicator_of_mem member, one_mul,
      Function.comp_apply, Prod.swap, collisionKernel, HardSphere.collisionCoefficient]
    ring
  · simp only [section14RootGaussianIntegrand, ite_eq_right member, Set.indicator_of_notMem member, zero_mul]

/-- The actual positive collision flux and incoming Gaussian are
nonnegative at every integration parameter. -/
theorem section14RootGaussianIntegrand_nonneg {d : ℕ} (b time : ℝ) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    0 ≤ section14RootGaussianIntegrand b time rootPhase parameters := by
  unfold section14RootGaussianIntegrand
  split_ifs <;> positivity

end
end Boltzmann.Molecule
