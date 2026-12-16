module

public import Boltzmann.Main.UniformClassicalRestart
public import Boltzmann.ForMathlib.UniformIntervalPropagation

/-!
# Genuine spatial differentiability on the full supplied horizon

Source context: locked paper pages 5--7 and 188--189. This exact consumer
combines the uniform actual local restart with finite-grid induction.
The same specified density remains fixed throughout. Only its original
initial slice is assumed genuinely spatially differentiable. The global
joint numeric bound controls the literal totalized gradient and does not
by itself assert differentiability; the local comparison construction
supplies that missing fact at every point of each closed forward step.

No change of solution, target weight, endpoint carrier or exceptional
values occurs. No arbitrarily shrinking step or closure-under-limits
assumption is used. The numerical bound, Gaussian control, normalization
and spatial continuity remain explicit here; source-facing consumers must
derive them from the original source before invoking this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The SAME classical solution is genuinely spatially differentiable
everywhere on its supplied horizon, from its known initial regularity
and fixed finite joint norm, without an evolving differentiability input. -/
theorem classical_spatial_differentiable_on_of_uniform_joint_bound
    {d : ℕ} {beta T A : ℝ} {M : ℝ≥0∞}
    {initial : NonnegativePhaseDensity d} {q : TimeDependentDensity d}
    (hbeta : 0 < beta) (hM : M ≠ ⊤)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial q)
    (hmass : ∀ s ∈ paperSolutionTimeInterval T, totalMass (q s) = 1)
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d => q s (x,v)))
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta*‖z.2‖^2)))
    (hjoint : ∀ s ∈ paperSolutionTimeInterval T,
      bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ M)
    (hinitial : ∀ z : PhasePoint d,
      DifferentiableAt ℝ (fun x : Position d => (initial (x,z.2)).toReal) z.1) :
    ∀ t ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      DifferentiableAt ℝ (fun x : Position d => (q t (x,z.2)).toReal) z.1 := by
  obtain ⟨delta, hdelta, hrestart⟩ :=
    exists_pos_uniform_classical_spatial_differentiability_restart
      hbeta hM hd hcover
  have hzero : ∀ z : PhasePoint d,
      DifferentiableAt ℝ (fun x : Position d => (q 0 (x,z.2)).toReal) z.1 := by
    rw [solution.equation.initial_eq]
    exact hinitial
  exact forall_mem_Icc_of_uniform_forward_step hdelta hzero
    (hrestart T A initial q solution hmass hspatial source hjoint)

end

end Boltzmann.Main
