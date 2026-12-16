module

public import Boltzmann.Main.SpatialLipschitzRepresentative
public import Boltzmann.Kinetic.IntervalSolutionJointMeasurable
public import Mathlib.Topology.Bases

/-!
# One spatial full-measure event for all admitted characteristic times

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The characteristic derivative in the unchanged interval solution
gives continuity on the literal closed time subtype, including its endpoints.
The already-proved essential translation estimate gives spatial Lipschitz
representatives at each admitted time, with a constant bounded by the same
explicit constant evaluated at T. Genuine spatial translation transfers
those slice estimates into characteristic coordinates.

Only a countable dense sequence of admitted times is intersected at the
velocity and two spatial AE levels. At each resulting spatial pair, the
inequality is closed in time by actual characteristic continuity, so density
upgrades the countable-time estimate to EVERY admitted time. No product
time null set is discarded; singleton intervals T = 0 are retained.

This supplies common good velocities supporting spatial representatives
at every time. It does not select a time-joint representative, identify
original exceptional spatial values, or assert a new pointwise equation
or ordinary Bol-norm propagation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The actual weighted characteristic density obeys its uniform spatial
pair estimate at every admitted time on one common velocity/spatial-pair
AE event. No time slice is removed. -/
theorem theoremOneClassical_ae_velocity_ae_spatial_pair_forall_time_characteristic_dist_le
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        ∀ᵐ y : Boltzmann.Position d ∂volume,
          ∀ s : {s : ℝ // s ∈ Icc 0 T},
            dist
              (Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2) *
                (f s.1 (freeTransport s.1 (x, v))).toReal)
              (Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2) *
                (f s.1 (freeTransport s.1 (y, v))).toReal) ≤
              (Real.toNNReal (2 * max B₀ 0 *
                Real.exp ((1 + 2 *
                  (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                    Real.sqrt Real.pi) ^ 2 * T)) : ℝ) * dist x y := by
  let I := {s : ℝ // s ∈ Icc 0 T}
  letI : Nonempty I := ⟨⟨0, le_rfl, hT⟩⟩
  let C : ℝ := (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal
  let K : ℝ≥0 := Real.toNNReal (2 * max B₀ 0 *
    Real.exp ((1 + 2 * C * Real.sqrt Real.pi) ^ 2 * T))
  let F : I → Boltzmann.Position d → Boltzmann.Velocity d → ℝ := fun s x v ↦
    Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2) *
      (f s.1 (freeTransport s.1 (x, v))).toReal
  have each (s : I) : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ᵐ x : Boltzmann.Position d ∂volume,
        ∀ᵐ y : Boltzmann.Position d ∂volume,
          dist (F s x v) (F s y v) ≤ (K : ℝ) * dist x y := by
    have hK : Real.toNNReal (2 * max B₀ 0 *
        Real.exp ((1 + 2 * C * Real.sqrt Real.pi) ^ 2 * s.1)) ≤ K := by
      apply Real.toNNReal_mono
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.2.2 (sq_nonneg _)))
        (by positivity)
    filter_upwards
      [theoremOneClassical_ae_velocity_existsUnique_weighted_spatial_lipschitzRepresentative
        f₀ solution hcover hbeta hT bound regularity s.2] with v hv
    obtain ⟨G, hGlip, hGf⟩ := hv.exists
    have hGlip' : LipschitzWith K G := hGlip.weaken hK
    have hGeq := (measurePreserving_add_right (volume : Measure (Boltzmann.Position d))
      (s.1 • v)).quasiMeasurePreserving.ae hGf
    change ∀ᵐ x : Boltzmann.Position d ∂volume, G (x + s.1 • v) = F s x v at hGeq
    filter_upwards [hGeq] with x hx
    filter_upwards [hGeq] with y hy
    rw [← hx, ← hy]
    simpa only [dist_add_right] using hGlip'.dist_le_mul (x + s.1 • v) (y + s.1 • v)
  have hcontinuous (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
      Continuous (fun s : I ↦ F s x v) := by
    have hweight : Continuous (fun s : I ↦
        Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2)) := by
      unfold theoremOneDecreasingWeight
      fun_prop
    exact hweight.mul (solution.equation.characteristic_continuousOn (x, v)).domRestrict
  let q : ℕ → I := TopologicalSpace.denseSeq I
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq I
  have hall : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ n : ℕ, ∀ᵐ x : Boltzmann.Position d ∂volume,
        ∀ᵐ y : Boltzmann.Position d ∂volume,
          dist (F (q n) x v) (F (q n) y v) ≤ (K : ℝ) * dist x y :=
    ae_all_iff.mpr fun n ↦ each (q n)
  filter_upwards [hall] with v hv
  filter_upwards [ae_all_iff.mpr hv] with x hx
  filter_upwards [ae_all_iff.mpr hx] with y hy
  intro s
  have hclosed : IsClosed {s : I | dist (F s x v) (F s y v) ≤ (K : ℝ) * dist x y} :=
    isClosed_le ((hcontinuous x v).dist (hcontinuous y v)) continuous_const
  have hsubset : range q ⊆ {s : I | dist (F s x v) (F s y v) ≤ (K : ℝ) * dist x y} := by
    rintro _ ⟨n, rfl⟩
    exact hy n
  exact closure_minimal hsubset hclosed (hq s)

/-- Almost every velocity simultaneously admits a unique spatial
Lipschitz representative of the weighted characteristic density at EVERY
admitted time, with one uniform constant and without removing any time. -/
theorem theoremOneClassical_ae_velocity_forall_time_existsUnique_characteristic_spatialLipschitzRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∀ s : {s : ℝ // s ∈ Icc 0 T},
        ∃! G : Boltzmann.Position d → ℝ,
          LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
            Real.exp ((1 + 2 *
              (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                Real.sqrt Real.pi) ^ 2 * T))) G ∧
            G =ᵐ[volume] (fun x : Boltzmann.Position d ↦
              Real.exp (theoremOneDecreasingWeight beta T s.1 * ‖v‖ ^ 2) *
                (f s.1 (freeTransport s.1 (x, v))).toReal) := by
  filter_upwards
    [theoremOneClassical_ae_velocity_ae_spatial_pair_forall_time_characteristic_dist_le
      f₀ solution hcover hbeta hT bound regularity] with v hv
  intro s
  apply existsUnique_lipschitzRepresentative_of_ae_pair volume
  filter_upwards [hv] with x hx
  exact hx.mono fun y hy ↦ hy s

end

end Boltzmann.Main
