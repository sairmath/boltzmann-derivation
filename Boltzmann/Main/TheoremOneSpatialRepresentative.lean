module

public import Boltzmann.Main.SpatialLipschitzRepresentative
public import Boltzmann.Main.TheoremOneMassNormalization
public import Boltzmann.Estimates.MeasurableSpatialRepresentative
public import Boltzmann.Estimates.ClippedMaxwellianRepresentative

/-!
# An actual-source fixed-time spatially Lipschitz density representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The unchanged finite-interval solution, original joint initial
density/spatial-gradient bound, source essential Gaussian bound, and
explicit lattice cover give the already-proved essential translation
modulus. Its almost-everywhere velocity slices admit Lipschitz spatial
representatives. Normalized shrinking-ball averages prove that those
representatives can be selected jointly measurably, with zero values on
a measurable null set of bad velocities.

Clipping the weighted real representative to the actual source amplitude
and undoing the positive Maxwellian weight gives a nonnegative, finite,
measurable phase density with unit mass and an everywhere Gaussian bound. Its weighted
spatial Lipschitz constant is exactly the proved translation constant,
for every velocity. Actual collision finiteness follows from that Gaussian
bound; it is not an added hypothesis.

This existence statement is at each fixed physical time, including the
endpoints and T = 0. It asserts phase almost-everywhere equality, not equality
of the original exceptional point values, time-joint selection, satisfaction
of a new classical equation, ordinary Bol-norm equality, or complete (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The original source inputs supply an actual finite nonnegative phase
representative at each admitted time. It is jointly measurable in phase,
Gaussian bounded everywhere, spatially Lipschitz in weighted real form at
every velocity, and in the physical collision domain everywhere. Equality
with the given solution remains exactly phase almost-everywhere equality. -/
theorem theoremOneClassical_exists_measurable_gaussian_spatialLipschitzRepresentative
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ g : NonnegativePhaseDensity d,
      Measurable g ∧ (∀ z : Boltzmann.PhasePoint d, g z ≠ ⊤) ∧
        g =ᵐ[volume] f t ∧ totalMass g = 1 ∧
          (∀ z : Boltzmann.PhasePoint d, g z ≤ ENNReal.ofReal A *
            ENNReal.ofReal (Real.exp (-theoremOneDecreasingWeight beta T t * ‖z.2‖ ^ 2))) ∧
          (∀ v : Boltzmann.Velocity d,
            LipschitzWith (Real.toNNReal (2 * max B₀ 0 *
              Real.exp ((1 + 2 *
                (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
                  Real.sqrt Real.pi) ^ 2 * t)))
              (fun x : Boltzmann.Position d ↦
                Real.exp (theoremOneDecreasingWeight beta T t * ‖v‖ ^ 2) *
                  (g (x, v)).toReal)) ∧
          ∀ x : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
            CollisionIntegralsFinite g x v := by
  let b : ℝ := theoremOneDecreasingWeight beta T t
  let K : ℝ≥0 := Real.toNNReal (2 * max B₀ 0 *
    Real.exp ((1 + 2 *
      (collisionIncrementGaussianCoefficient beta A (beta / (T + 1)) d).toReal *
        Real.sqrt Real.pi) ^ 2 * t))
  let F : Boltzmann.PhasePoint d → ℝ := fun z ↦ Real.exp (b * ‖z.2‖ ^ 2) * (f t z).toReal
  have hweight : Measurable (fun z : Boltzmann.PhasePoint d ↦ Real.exp (b * ‖z.2‖ ^ 2)) := by
    fun_prop
  have hF : Measurable F := hweight.mul (solution.measurable_toReal t ht)
  have hslices : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      ∃ G : Boltzmann.Position d → ℝ,
        LipschitzWith K G ∧ G =ᵐ[volume] (fun x : Boltzmann.Position d ↦ F (x, v)) :=
    (theoremOneClassical_ae_velocity_existsUnique_weighted_spatial_lipschitzRepresentative
      f₀ solution hcover hbeta hT bound regularity ht).mono fun _ hv ↦ hv.exists
  obtain ⟨G, hG, hGF, hLip, _⟩ := exists_measurable_spatialLipschitz_representative
    (volume : Measure (Boltzmann.Velocity d)) hF hslices
  have hGFphase : G =ᵐ[(volume : Measure (Boltzmann.PhasePoint d))] F := by
    simpa only [Boltzmann.phasePoint_volume_eq_prod] using hGF
  have hb : 0 < b := hbeta.trans_le
    ((theoremOneDecreasingWeight_properties hbeta hT).2.2.1 t ht).1
  have hsource : essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f t z)
      volume ≤ ENNReal.ofReal A := theoremOneDecreasingWeight_essSup hbeta hT bound ht
  have heq : clippedMaxwellianDensity b A G =ᵐ[volume] f t :=
    clippedMaxwellianDensity_ae_eq hGFphase hsource
  have hmass : totalMass (clippedMaxwellianDensity b A G) = 1 := by
    calc
      _ = totalMass (f t) := lintegral_congr_ae heq
      _ = 1 := theoremOneClassical_totalMass_eq_one f₀ solution hbeta bound ht
  refine ⟨clippedMaxwellianDensity b A G,
    measurable_clippedMaxwellianDensity b A hG,
    clippedMaxwellianDensity_ne_top b A G,
    heq, hmass,
    clippedMaxwellianDensity_le_gaussian b A G,
    lipschitzWith_weighted_clippedMaxwellianDensity b A hLip, ?_⟩
  exact collisionIntegralsFinite_clippedMaxwellianDensity hb A G

end

end Boltzmann.Main
