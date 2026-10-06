module

public import Boltzmann.Kinetic.BolLocalizationGeometry
public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Kinetic.FreeTransport
public import Boltzmann.Kinetic.IntervalClassicalSolution
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Ordinary Bol-norm lower semicontinuity from spatial and characteristic regularity

Source context: the literal closed-cell norm (1.15) and complete locked
Appendix A, printed pages 188--189. Spatial lower semicontinuity is retained
as an explicit hypothesis at each fixed parameter and fixed velocity.
No velocity continuity or lower semicontinuity is required.

A closed-cell witness above a threshold is approximated by an interior
spatial witness at the same velocity. Following its genuine characteristic
keeps it in the open cell for nearby parameters and preserves the strict
threshold by characteristic lower semicontinuity. This proves lower
semicontinuity of the original closed-cell supremum, including its boundary
and every velocity. The actual lattice sum follows without any finite-norm
assumption. Separate continuity is never promoted to joint continuity.
These conditional regularity bridges do not prove evolved spatial regularity
or add a field to the solution predicate, and do not assert (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Set Metric
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} {ι : Type*} [TopologicalSpace ι]

/-- Fixed-velocity spatial lower semicontinuity and genuine characteristic
lower semicontinuity suffice for the original closed-cell local supremum.
The parameter may be the exact closed-time subtype. -/
theorem lowerSemicontinuous_bolLocalSup_of_spatial_of_characteristic
    (τ : ι → ℝ) (hτ : Continuous τ) (beta : ι → ℝ)
    (f : ι → NonnegativePhaseDensity d)
    (hspatial : ∀ t : ι, ∀ v : Boltzmann.Velocity d,
      LowerSemicontinuous (fun x : Boltzmann.Position d => bolIntegrand (beta t) (f t) (x, v)))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      LowerSemicontinuous (fun t : ι => bolIntegrand (beta t) (f t) (freeTransport (τ t) w)))
    (k : Fin d → ℤ) :
    LowerSemicontinuous (fun t : ι => bolLocalSup (beta t) (f t) k) := by
  intro t C hC
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hC
  have hclosure : z.1.1 ∈ closure (ball (latticePosition k) (bolLocalizationOpenRadius d)) := by
    rw [← bolLocalization_closedBall_eq_closure k]
    simpa only [mem_closedBall, dist_eq_norm] using z.2
  have hopen : IsOpen
      {x : Boltzmann.Position d | C < bolIntegrand (beta t) (f t) (x, z.1.2)} :=
    (hspatial t z.1.2).isOpen_preimage C
  obtain ⟨y, hyval, hyball⟩ := mem_closure_iff.mp hclosure _ hopen hz
  let w : Boltzmann.PhasePoint d := freeTransport (-(τ t)) (y, z.1.2)
  have hw : freeTransport (τ t) w = (y, z.1.2) := by
    simp only [w, ← freeTransport_add, add_neg_cancel, freeTransport_zero]
  have hvalue : C < bolIntegrand (beta t) (f t) (freeTransport (τ t) w) := by
    rw [hw]
    exact hyval
  have hmove : IsOpen
      {u : ι | ‖(freeTransport (τ u) w).1 - latticePosition k‖ < bolLocalizationOpenRadius d} := by
    apply isOpen_lt _ continuous_const
    unfold freeTransport
    fun_prop
  have hinside : ‖(freeTransport (τ t) w).1 - latticePosition k‖ < bolLocalizationOpenRadius d := by
    rw [hw]
    simpa only [mem_ball, dist_eq_norm] using hyball
  filter_upwards [(hchar w) t C hvalue, hmove.mem_nhds hinside] with u hu hcell
  exact hu.trans_le (le_iSup (fun q : {q : Boltzmann.PhasePoint d //
    ‖q.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} => bolIntegrand (beta u) (f u) q.1)
      ⟨freeTransport (τ u) w, bolLocalization_norm_lt_openRadius_le hcell⟩)

/-- The literal lattice sum inherits lower semicontinuity with no
finite-value or finite-norm premise and no velocity regularity. -/
theorem lowerSemicontinuous_bolNorm_of_spatial_of_characteristic
    (τ : ι → ℝ) (hτ : Continuous τ) (beta : ι → ℝ)
    (f : ι → NonnegativePhaseDensity d)
    (hspatial : ∀ t : ι, ∀ v : Boltzmann.Velocity d,
      LowerSemicontinuous (fun x : Boltzmann.Position d => bolIntegrand (beta t) (f t) (x, v)))
    (hchar : ∀ w : Boltzmann.PhasePoint d,
      LowerSemicontinuous (fun t : ι => bolIntegrand (beta t) (f t) (freeTransport (τ t) w))) :
    LowerSemicontinuous (fun t : ι => bolNorm (beta t) (f t)) :=
  lowerSemicontinuous_tsum fun k =>
    lowerSemicontinuous_bolLocalSup_of_spatial_of_characteristic τ hτ beta f hspatial hchar k

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

private theorem weighted_characteristic_continuous_on_timeSubtype
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T))
    (w : Boltzmann.PhasePoint d) :
    Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      bolIntegrand (beta s.1) (f s.1) (freeTransport s.1 w)) := by
  have hreal := (solution.equation.characteristic_continuousOn w).domRestrict
  have hc : Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      ENNReal.ofReal (Real.exp (beta s.1 * ‖w.2‖ ^ 2) *
        (f s.1 (freeTransport s.1 w)).toReal)) :=
    ENNReal.continuous_ofReal.comp
      (((hbeta.domRestrict.mul_const _).rexp).mul hreal)
  apply hc.congr
  intro s
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), solution.ofReal_toReal s.1 s.2]
  rfl

/-- For an actual finite interval solution, characteristic continuity is
derived from its equation. Only fixed-time, fixed-velocity spatial density
lower semicontinuity remains an explicit evolved-regularity premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lowerSemicontinuous_bolLocalSup_on_interval_of_spatial
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LowerSemicontinuous (fun x : Boltzmann.Position d => f s (x, v)))
    (k : Fin d → ℤ) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      bolLocalSup (beta s.1) (f s.1) k) := by
  apply Boltzmann.Estimates.lowerSemicontinuous_bolLocalSup_of_spatial_of_characteristic
    (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} => s.1)
    continuous_subtype_val (fun s => beta s.1) (fun s => f s.1)
  · intro s v
    exact (ENNReal.continuous_const_mul (a := ENNReal.ofReal (Real.exp (beta s.1 * ‖v‖ ^ 2)))
      ENNReal.ofReal_ne_top).comp_lowerSemicontinuous (hspatial s.1 s.2 v)
        (fun _ _ h => mul_le_mul' le_rfl h)
  · intro w
    exact (weighted_characteristic_continuous_on_timeSubtype solution beta hbeta w).lowerSemicontinuous

/-- The original ordinary Bol norm is lower semicontinuous on the exact
closed-time carrier under spatial regularity alone; no velocity regularity
or assumed time-norm finiteness is required. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lowerSemicontinuous_bolNorm_on_interval_of_spatial
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LowerSemicontinuous (fun x : Boltzmann.Position d => f s (x, v))) :
    LowerSemicontinuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      bolNorm (beta s.1) (f s.1)) :=
  lowerSemicontinuous_tsum fun k =>
    solution.lowerSemicontinuous_bolLocalSup_on_interval_of_spatial beta hbeta hspatial k

/-- A direct measurability consequence for the unchanged ordinary norm.
The spatial lower-semicontinuity premise is still explicit and unproved. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_bolNorm_on_interval_of_spatial
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : ℝ → ℝ) (hbeta : ContinuousOn beta (paperSolutionTimeInterval T))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LowerSemicontinuous (fun x : Boltzmann.Position d => f s (x, v))) :
    Measurable (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} =>
      bolNorm (beta s.1) (f s.1)) :=
  (solution.lowerSemicontinuous_bolNorm_on_interval_of_spatial beta hbeta hspatial).measurable

end

end Boltzmann.Kinetic
