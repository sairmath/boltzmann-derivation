module

public import Boltzmann.Main.TimeJointSpatialRepresentative
public import Boltzmann.Estimates.DuhamelAECongruence

/-!
# An actual-source time-joint representative with AE Duhamel dynamics

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the actual Duhamel formula (A.6). The previously
constructed time-joint Gaussian spatial representative preserves phase
almost-everywhere equality at EVERY admitted time. It is extended by zero
outside the literal closed interval solely to use the ambient integration
syntax. This extension is proved jointly measurable; no outside dynamics
are introduced.

Each admitted slice retains unit mass, pointwise finiteness, Gaussian
decay and the exact uniform weighted spatial Lipschitz bound. Its actual
collision domain is derived from these previously proved properties.
The established collision/transport AE congruence theorem then transfers
actual Duhamel time integrability and the integral identity from the
original solution. No candidate equation, desired integral identity or
additional integrability hypothesis is assumed.

For EACH target time the conclusions hold at almost every phase point.
The exceptional phase event may depend on that target, and bad velocity
slices are not upgraded to pointwise identities. This is not a classical
solution equivalence, an assertion about original exceptional values,
or an ordinary Bol-norm propagation theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The original source assumptions give a jointly measurable ambient
candidate with derived physical interval domain and actual AE Duhamel
integrability/identity at each target time. Its only outside-interval
values are the explicitly stated zero extension. -/
theorem theoremOneClassical_exists_timeJoint_spatialLipschitz_aeDuhamelRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀) :
    ∃ g : TimeDependentDensity d, ∃ finiteG : IntervalCollisionIntegralsFinite T g,
      Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦ g p.1 p.2) ∧
        (∀ s ∉ Icc 0 T, g s = 0) ∧
        (∀ s ∈ Icc 0 T, g s =ᵐ[volume] f s) ∧
        (∀ s ∈ Icc 0 T, totalMass (g s) = 1) ∧
        (∀ s ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d, g s z ≠ ⊤) ∧
        (∀ s ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d, g s z ≤ ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T s * ‖z.2‖ ^ 2))) ∧
        (∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
          LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
            Real.exp ((1 + 2 *
              (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                Real.sqrt Real.pi) ^ 2 * T)))
            (fun x : Boltzmann.Position d ↦
              Real.exp (theoremOneDecreasingWeight beta T s * ‖v‖ ^ 2) *
                (g s (x, v)).toReal)) ∧
        ∀ t ∈ Icc 0 T, ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
          IntervalIntegrable (intervalDuhamelIntegrand T g finiteG t z) volume 0 t ∧
            (g t z).toReal = (transportDensity t f₀ z).toReal +
              ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t z s := by
  classical
  obtain ⟨q, hq, hqeq, hqmass, hqfinite, hqGaussian, hqLip, hqCollision⟩ :=
    theoremOneClassical_exists_timeJoint_gaussian_spatialLipschitzRepresentative
      f₀ solution hcover hbeta hT bound regularity
  let g : TimeDependentDensity d := fun s z ↦
    if hs : s ∈ Icc 0 T then q ⟨s, hs⟩ z else 0
  have hinside (s : ℝ) (hs : s ∈ Icc 0 T) : g s = q ⟨s, hs⟩ := by
    funext z
    exact dite_eq_left hs
  have houtside (s : ℝ) (hs : s ∉ Icc 0 T) : g s = 0 := by
    funext z
    exact dite_eq_right hs
  have hg : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦ g p.1 p.2) := by
    let domain : Set (ℝ × Boltzmann.PhasePoint d) := {p | p.1 ∈ Icc 0 T}
    have hdomain : MeasurableSet domain := measurableSet_Icc.preimage measurable_fst
    refine measurable_of_restrict_of_restrict_compl hdomain ?_ ?_
    · have coordinates : Measurable (fun p : domain ↦
          ((⟨p.1.1, p.2⟩ : {s : ℝ // s ∈ Icc 0 T}), p.1.2)) := by
        fun_prop
      convert hq.comp coordinates using 1
      funext p
      exact congrFun (hinside p.1.1 p.2) p.1.2
    · have hz : domainᶜ.domRestrict (fun p ↦ g p.1 p.2) = fun _ ↦ 0 := by
        funext p
        exact congrFun (houtside p.1.1 p.2) p.1.2
      rw [hz]
      exact measurable_const
  have hgjoint : Measurable
      (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d ↦
        g p.1.1 p.2) := by
    change Measurable (fun p : {s : ℝ // s ∈ Icc 0 T} × Boltzmann.PhasePoint d ↦
      g p.1.1 p.2)
    convert hq using 1
    funext p
    exact congrFun (hinside p.1.1 p.1.2) p.2
  have hgeq (s : ℝ) (hs : s ∈ Icc 0 T) : g s =ᵐ[volume] f s := by
    rw [hinside s hs]
    exact hqeq ⟨s, hs⟩
  have finiteG : IntervalCollisionIntegralsFinite T g := by
    intro s hs z
    rw [hinside s hs]
    exact hqCollision ⟨s, hs⟩ z.1 z.2
  refine ⟨g, finiteG, hg, houtside, hgeq, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [hinside s hs]
    exact hqmass ⟨s, hs⟩
  · intro s hs z
    rw [hinside s hs]
    exact hqfinite ⟨s, hs⟩ z
  · intro s hs z
    rw [hinside s hs]
    exact hqGaussian ⟨s, hs⟩ z
  · intro s hs v
    rw [hinside s hs]
    exact hqLip ⟨s, hs⟩ v
  · intro t ht
    exact solution.ae_duhamel_congr_density_of_essSup finiteG hgjoint
      (fun s hs ↦ (hgeq s hs).symm) (by positivity : 0 < 2 * beta) bound t ht

end

end Boltzmann.Main
