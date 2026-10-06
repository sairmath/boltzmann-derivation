module

public import Boltzmann.Kinetic.IntervalClassicalSolution
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Joint measurability on the literal solution time interval

Source: locked paper 2408.07818v3, Definition 1.4 / Theorem 1, pages 5--7,
and the complete Proposition A.1 proof, pages 188--189. The time carrier is
exactly the subtype of `[0,T]`, including its endpoints, rather than an
ambient all-real-time extension of the solution.

Characteristic continuity is derived from the existing characteristic
derivative. Together with the existing measurable phase slices, the
Caratheodory measurability theorem gives joint measurability in time and
characteristic base point. The jointly measurable inverse free-transport
shear then gives joint measurability of the actual real density. Finally,
the finite-representative inverse identifies its nonnegative embedding with
the original density pointwise on the same restricted time carrier.

No joint-measurability premise, Maxwellian bound, spatial continuity, new
solution notion, or phase-space almost-everywhere-to-pointwise upgrade is
used. No time integrability is concluded, and no outside-interval values are
constrained. Empty and singleton time intervals are allowed.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

/-- The actual real characteristic density is jointly measurable on the
literal closed-time subtype and the unchanged phase-space carrier. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_characteristicRealDensity
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        Boltzmann.PhasePoint d ↦
      (f p.1.1 (freeTransport p.1.1 p.2)).toReal) := by
  let u : {s : ℝ // s ∈ paperSolutionTimeInterval T} →
      Boltzmann.PhasePoint d → ℝ :=
    fun s w ↦ (f s.1 (freeTransport s.1 w)).toReal
  have continuous : ∀ w : Boltzmann.PhasePoint d,
      Continuous (fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦ u s w) :=
    fun w ↦ (solution.equation.characteristic_continuousOn w).domRestrict
  have measurable : ∀ s : {s : ℝ // s ∈ paperSolutionTimeInterval T},
      Measurable (u s) := fun s ↦
    (solution.measurable_toReal s.1 s.2).comp (measurable_freeTransport s.1)
  exact measurable_uncurry_of_continuous_of_measurable continuous measurable

/-- Undoing the characteristic shear yields joint measurability of the
actual real density on `[0,T]` times phase space. The coordinate equality is
exact and does not invoke a different representative. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_jointRealDensity
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        Boltzmann.PhasePoint d ↦
      (f p.1.1 p.2).toReal) := by
  have inverse : Measurable
      (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d ↦
        (p.1, freeTransport (-p.1.1) p.2)) := by
    unfold freeTransport
    fun_prop
  have composition := solution.measurable_characteristicRealDensity.comp inverse
  simpa only [Function.comp_def, ← freeTransport_add, add_neg_cancel,
    freeTransport_zero] using composition

/-- Finiteness on the stated time interval makes the real representative
lossless, so the original nonnegative density itself is jointly measurable
on exactly the same carrier. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_jointDensity
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        Boltzmann.PhasePoint d ↦ f p.1.1 p.2) := by
  have measurable := ENNReal.measurable_ofReal.comp solution.measurable_jointRealDensity
  have identification :
      (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d ↦
        ENNReal.ofReal (f p.1.1 p.2).toReal) =
      (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d ↦
        f p.1.1 p.2) := by
    funext p
    exact solution.ofReal_toReal p.1.1 p.1.2 p.2
  change Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
    Boltzmann.PhasePoint d ↦ ENNReal.ofReal (f p.1.1 p.2).toReal) at measurable
  rwa [identification] at measurable

end

end Boltzmann.Kinetic
