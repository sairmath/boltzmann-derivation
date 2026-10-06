module

public import Boltzmann.Estimates.TimeJointSpatialGradient

/-!
# Genuine identification of the existing time-joint spatial gradient

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the original spatial-gradient bound (1.17) and Appendix A.

For the SAME specified density, genuine spatial differentiability at every
admitted point identifies the EXISTING canonical time-joint field with the
literal Euclidean gradient at every such point. Restricted-time joint
measurability is retained, and the exact Riesz derivative and norm identities
are recorded. There is no new field, exceptional-set replacement, global-time
measurability premise, propagated differentiability, or norm estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory

noncomputable section

/-- Supplied genuine differentiability identifies the same canonical field
everywhere on the exact closed time carrier, with its actual Riesz derivative.
No sign condition on the horizon or continuity in velocity is needed. -/
theorem timeJointSpatialGradient_genuine_spec_of_differentiable
    {d : ℕ} {T : ℝ} {q : TimeDependentDensity d}
    (hq : Measurable (fun p :
      {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d ↦ q p.1.1 p.2))
    (hdiff : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      DifferentiableAt ℝ (fun x : Position d ↦ (q s (x, z.2)).toReal) z.1) :
    Measurable (timeJointSpatialGradient T q) ∧
      ∀ s : {s : ℝ // s ∈ paperSolutionTimeInterval T}, ∀ z : PhasePoint d,
        timeJointSpatialGradient T q (s, z) =
          gradient (fun x : Position d ↦ (q s.1 (x, z.2)).toReal) z.1 ∧
        HasGradientAt (fun x : Position d ↦ (q s.1 (x, z.2)).toReal)
          (timeJointSpatialGradient T q (s, z)) z.1 ∧
        (InnerProductSpace.toDual ℝ (Position d))
            (timeJointSpatialGradient T q (s, z)) =
          fderiv ℝ (fun x : Position d ↦ (q s.1 (x, z.2)).toReal) z.1 ∧
        ‖timeJointSpatialGradient T q (s, z)‖ =
          ‖fderiv ℝ (fun x : Position d ↦ (q s.1 (x, z.2)).toReal) z.1‖ := by
  refine ⟨measurable_timeJointSpatialGradient hq, ?_⟩
  intro s z
  have hd := hdiff s.1 s.2 z
  have heq : timeJointSpatialGradient T q (s, z) =
      gradient (fun x : Position d ↦ (q s.1 (x, z.2)).toReal) z.1 :=
    parameterizedSpatialGradient_eq_gradient_of_hasFDerivAt
      (F := fun r : Position d ×
        ({s : ℝ // s ∈ paperSolutionTimeInterval T} × Velocity d) ↦
          (q r.2.1.1 (r.1, r.2.2)).toReal)
      (p := (s, z.2)) hd.hasFDerivAt
  have hdual : (InnerProductSpace.toDual ℝ (Position d))
        (timeJointSpatialGradient T q (s, z)) =
      fderiv ℝ (fun x : Position d ↦ (q s.1 (x, z.2)).toReal) z.1 := by
    rw [heq, toDual_gradient]
  refine ⟨heq, heq.symm ▸ hd.hasGradientAt, hdual, ?_⟩
  simpa only [hdual] using
    ((InnerProductSpace.toDual ℝ (Position d)).norm_map
      (timeJointSpatialGradient T q (s, z))).symm

end

end Boltzmann.Estimates
