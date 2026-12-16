module

public import Boltzmann.Estimates.ParameterizedSpatialDerivative
public import Boltzmann.Estimates.SpatialGradientAE
public import Boltzmann.Kinetic.IntervalClassicalSolution

/-!
# A same-density time-joint measurable spatial gradient field

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equation (1.17) and the gradient step following (A.10).

The specified density is unchanged. The canonical coordinate-limsup field is
applied to the real density after the explicit permutation
`(x, (s, v)) ↔ (s, (x, v))`, with `s` on the literal closed time subtype.
This gives ONE jointly measurable vector field. At EACH admitted time and
EACH velocity, genuine spatial derivative witnesses are obtained from the
weighted Lipschitz slices and Rademacher BEFORE this field is identified with
the actual Euclidean gradient and its exact weighted norm is bounded.

There is no parameter-null mask, velocity continuity, outside-time assertion,
everywhere differentiability, new density witness, gradient Bol-norm estimate,
or differentiated collision/Duhamel equation. No claim is made about the
gradient interpretation of the field at nondifferentiable spatial points.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped NNReal

noncomputable section

/-- The same specified density's canonical spatial vector field on the exact
closed-time-subtype product with phase space. -/
def timeJointSpatialGradient {d : ℕ} (T : ℝ) (q : TimeDependentDensity d)
    (p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d) : Position d :=
  parameterizedSpatialGradient
    (fun r : Position d × ({s : ℝ // s ∈ paperSolutionTimeInterval T} × Velocity d) ↦
      (q r.2.1.1 (r.1, r.2.2)).toReal)
    (p.2.1, (p.1, p.2.2))

/-- Actual restricted-time joint density measurability gives joint gradient-field
measurability by a literal coordinate permutation and the measurable quotient
construction; no time or velocity continuity is required. -/
theorem measurable_timeJointSpatialGradient
    {d : ℕ} {T : ℝ} {q : TimeDependentDensity d}
    (hq : Measurable (fun p :
      {s : ℝ // s ∈ paperSolutionTimeInterval T} × PhasePoint d ↦ q p.1.1 p.2)) :
    Measurable (timeJointSpatialGradient T q) := by
  have hF : Measurable (fun r :
      Position d × ({s : ℝ // s ∈ paperSolutionTimeInterval T} × Velocity d) ↦
        (q r.2.1.1 (r.1, r.2.2)).toReal) :=
    hq.ennreal_toReal.comp
      (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  exact (measurable_parameterizedSpatialGradient hF).comp
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-- For EVERY admitted time and EVERY velocity, the SAME canonical field is
the actual gradient on a genuine spatial-AE differentiability event, with the
exact weighted Lipschitz norm bound. The event may depend on both parameters. -/
theorem forall_time_forall_velocity_ae_timeJointSpatialGradient_spec
    {d : ℕ} {T b : ℝ} {q : TimeDependentDensity d} {K : ℝ≥0}
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      LipschitzWith K (fun x : Position d ↦
        Real.exp (b * ‖v‖ ^ 2) * (q s (x, v)).toReal)) :
    ∀ s : {s : ℝ // s ∈ paperSolutionTimeInterval T}, ∀ v : Velocity d,
      ∀ᵐ x : Position d ∂volume,
        HasFDerivAt (fun y : Position d ↦ (q s.1 (y, v)).toReal)
          (fderiv ℝ (fun y : Position d ↦ (q s.1 (y, v)).toReal) x) x ∧
        HasGradientAt (fun y : Position d ↦ (q s.1 (y, v)).toReal)
          (timeJointSpatialGradient T q (s, (x, v))) x ∧
        timeJointSpatialGradient T q (s, (x, v)) =
          gradient (fun y : Position d ↦ (q s.1 (y, v)).toReal) x ∧
        Real.exp (b * ‖v‖ ^ 2) * ‖timeJointSpatialGradient T q (s, (x, v))‖ ≤ (K : ℝ) := by
  intro s v
  filter_upwards
    [forall_velocity_ae_spatial_hasFDerivAt_hasGradientAt_weighted_norm_le_of_lipschitz
      (spatial s.1 s.2) v] with x hx
  have heq : timeJointSpatialGradient T q (s, (x, v)) =
      gradient (fun y : Position d ↦ (q s.1 (y, v)).toReal) x :=
    parameterizedSpatialGradient_eq_gradient_of_hasFDerivAt
      (F := fun r : Position d ×
        ({s : ℝ // s ∈ paperSolutionTimeInterval T} × Velocity d) ↦
          (q r.2.1.1 (r.1, r.2.2)).toReal)
      (p := (s, v)) hx.1
  exact ⟨hx.1, heq.symm ▸ hx.2.1, heq, heq.symm ▸ hx.2.2⟩

end

end Boltzmann.Estimates
