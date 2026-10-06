module

public import Boltzmann.Estimates.AllVelocityRepresentativeDuhamel
public import Boltzmann.Estimates.AllVelocityPointwiseDuhamel
public import Boltzmann.Statistical.TheoremOneInitialRegularity
public import Boltzmann.Main.ConcreteModel

/-!
# Actual-source every-point Duhamel and exact initial equality

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. A specified all-velocity spatial representative of the original
solution retains its actual physical collision certificates, restricted
joint measurability, Gaussian cap and weighted spatial Lipschitz fields.

The ORIGINAL phase-essential source bound gives actual fixed-velocity
time L1 and Duhamel, which transfer to this SAME representative before
integral rewriting. Spending half the representative's positive Gaussian
weight gives actual collision-integral spatial continuity without changing
the density-norm target or the representative. The ORIGINAL actual initial
spatial derivative supplies initial continuity. Therefore the actual
identity holds at EVERY admitted time, velocity and position.

At zero time the actual identity and genuine finite-point inverses prove
the representative's initial density is pointwise exactly the original
normalized datum. No representative equation, initial equality, target
time L1, or ordinary norm is a premise. Existence of the specified family
is separate and must be supplied by an actual source construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- Original source dynamics give the specified all-velocity
representative's EVERY-point Duhamel formula and genuine time L1.
The initial gradient input discharges initial continuity; no equation
or initial-value equality for the representative is assumed. -/
theorem theoremOneClassical_allVelocityRepresentative_pointwise_duhamel
    {d : ℕ} {beta T A B₀ C : ℝ} {f q : TimeDependentDensity d} {K : ℝ≥0}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hbeta : 0 < beta)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (finiteQ : IntervalCollisionIntegralsFinite T q)
    (hq : Measurable (fun p : {s : ℝ // s ∈ Icc 0 T} × Boltzmann.PhasePoint d ↦ q p.1.1 p.2))
    (hequal : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v))
    (source : ∀ s ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight beta z * q s z ≤ ENNReal.ofReal C)
    (spatial : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith K (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) * (q s (x, v)).toReal)) :
    ∀ t ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d, ∀ x : Boltzmann.Position d,
      IntervalIntegrable (intervalDuhamelIntegrand T q finiteQ t (x, v)) volume 0 t ∧
        (q t (x, v)).toReal = (transportDensity t f₀ (x, v)).toReal +
          ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T q finiteQ t (x, v) s := by
  have hinitial : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d ↦ (f₀ (x, v)).toReal) :=
    fun v ↦ continuous_iff_continuousAt.mpr fun x ↦
      (regularity.spatial_differentiable (x, v)).continuousAt
  intro t ht
  have hae := solution.forall_velocity_ae_position_duhamel_congr_density_of_essSup
    finiteQ hq hequal hd (by linarith : 0 < 2 * beta) bound t ht
  exact forall_velocity_forall_position_duhamel_of_ae_of_pointwise_spatial_lipschitz
    (η := fun _ ↦ beta) (b := beta / 2) (δ := beta / 2)
    finiteQ hq (by linarith) (by linarith) (fun _ _ ↦ by linarith)
    source spatial hinitial t ht (fun v ↦ (hae v).mono fun _ hx ↦ hx.2)

/-- The actual zero-time Duhamel identity yields exact INITIAL equality
at every phase point. Finiteness of both extended values is proved before
their real representations are inverted. -/
theorem theoremOneClassical_allVelocityRepresentative_initial_eq
    {d : ℕ} {beta T A B₀ C : ℝ} {f q : TimeDependentDensity d} {K : ℝ≥0}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (finiteQ : IntervalCollisionIntegralsFinite T q)
    (hq : Measurable (fun p : {s : ℝ // s ∈ Icc 0 T} × Boltzmann.PhasePoint d ↦ q p.1.1 p.2))
    (hequal : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x, v) = f s (x, v))
    (source : ∀ s ∈ Icc 0 T, ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight beta z * q s z ≤ ENNReal.ofReal C)
    (spatial : ∀ s ∈ Icc 0 T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith K (fun x : Boltzmann.Position d ↦ Real.exp (beta * ‖v‖ ^ 2) * (q s (x, v)).toReal)) :
    q 0 = (f₀ : NonnegativePhaseDensity d) := by
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hduhamel := theoremOneClassical_allVelocityRepresentative_pointwise_duhamel
    f₀ solution hd hbeta bound regularity finiteQ hq hequal source spatial 0 hzero
  funext z
  have hreal : (q 0 z).toReal = (f₀ z).toReal := by
    simpa only [transportDensity_apply, freeTransport_zero, neg_zero,
      intervalIntegral.integral_same, add_zero] using (hduhamel z.2 z.1).2
  have hGaussian := le_gaussian_of_maxwellian (source 0 hzero z)
  have hqfinite : q 0 z ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hGaussian
  calc
    q 0 z = ENNReal.ofReal (q 0 z).toReal := (ENNReal.ofReal_toReal hqfinite).symm
    _ = ENNReal.ofReal (f₀ z).toReal := congrArg ENNReal.ofReal hreal
    _ = f₀ z := ENNReal.ofReal_toReal (regularity.finite z)

end

end Boltzmann.Main
