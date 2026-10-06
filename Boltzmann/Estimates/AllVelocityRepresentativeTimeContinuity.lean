module

public import Boltzmann.Kinetic.IntervalClassicalSolution
public import Boltzmann.Estimates.LipschitzRepresentativeTimeContinuity
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Characteristic continuity of an all-velocity spatial representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original finite interval-classical solution supplies actual
characteristic continuity through its within-interval derivative. The
candidate real representative is fixed throughout this proof.

At each fixed velocity, a spatial Lipschitz constant uniform over the
physical time interval and each-time spatial AE equality suffice. Genuine
spatial translation gives the corresponding characteristic-coordinate AE
equality separately at each time. The existing equi-Lipschitz sequence
argument uses only countably many such events for each convergent sequence
and upgrades the representative's time continuity at every position.

No velocity regularity, candidate joint measurability, candidate equation,
target-continuity premise, or common uncountable spatial AE event is assumed.
Both endpoints and the singleton physical interval are retained. Nothing is
asserted about outside-time dynamics or original exceptional spatial values.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Boltzmann.Estimates
open scoped NNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

/-- On the literal closed-time subtype, the same real spatial representative
is continuous along EVERY characteristic. The spatial Lipschitz constant
may depend on velocity but is uniform in admitted time. -/
theorem FiniteIntervalClassicalBoltzmannSolution.continuous_characteristic_realRepresentative_of_forall_velocity_ae_eq
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    {q : {s : ℝ // s ∈ paperSolutionTimeInterval T} → Boltzmann.PhasePoint d → ℝ}
    {K : Boltzmann.Velocity d → ℝ≥0}
    (hlip : ∀ s, ∀ v : Boltzmann.Velocity d,
      LipschitzWith (K v) (fun x : Boltzmann.Position d ↦ q s (x, v)))
    (heq : ∀ s, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = (f s.1 (x, v)).toReal)
    (w : Boltzmann.PhasePoint d) :
    Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦
      q s (freeTransport s.1 w)) := by
  let I := {s : ℝ // s ∈ paperSolutionTimeInterval T}
  let R : I → Boltzmann.Position d → ℝ := fun s x ↦ q s (x + s.1 • w.2, w.2)
  let F : I → Boltzmann.Position d → ℝ := fun s x ↦
    (f s.1 (freeTransport s.1 (x, w.2))).toReal
  have hR (s : I) : LipschitzWith (K w.2) (R s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [R, dist_add_right] using
      (hlip s w.2).dist_le_mul (x + s.1 • w.2) (y + s.1 • w.2)
  have hRF (s : I) : R s =ᵐ[volume] F s := by
    exact (measurePreserving_add_right
      (volume : Measure (Boltzmann.Position d)) (s.1 • w.2)).quasiMeasurePreserving.ae
        (heq s w.2)
  have hF : ∀ᵐ x : Boltzmann.Position d ∂volume,
      Continuous (fun s : I ↦ F s x) :=
    Filter.Eventually.of_forall fun x ↦
      (solution.equation.characteristic_continuousOn (x, w.2)).domRestrict
  exact continuous_parameter_of_ae_eq_uniform_spatial_lipschitz hR hRF hF w.1

/-- Ambient notation for the same closed-interval result. Only admitted
values and their each-velocity representation fields are used; no outside
time continuity or nondegenerate horizon is required. -/
theorem FiniteIntervalClassicalBoltzmannSolution.continuousOn_characteristic_realRepresentative_of_forall_velocity_ae_eq
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    {q : ℝ → Boltzmann.PhasePoint d → ℝ} {K : Boltzmann.Velocity d → ℝ≥0}
    (hlip : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith (K v) (fun x : Boltzmann.Position d ↦ q s (x, v)))
    (heq : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = (f s (x, v)).toReal)
    (w : Boltzmann.PhasePoint d) :
    ContinuousOn (fun s : ℝ ↦ q s (freeTransport s w)) (paperSolutionTimeInterval T) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact solution.continuous_characteristic_realRepresentative_of_forall_velocity_ae_eq
    (q := fun s ↦ q s.1) (fun s ↦ hlip s.1 s.2) (fun s ↦ heq s.1 s.2) w

end

end Boltzmann.Kinetic
