module

public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Kinetic.IntervalSolutionJointMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Parameter measurability of the literal Bol norm under explicit local regularity

Source: locked arXiv:2408.07818v3, equation (1.15) on printed page 6 and
complete Appendix A, printed pages 188--189. The local supremum is over
the original closed Euclidean unit-ball cylinder and every velocity.
It is not replaced by an essential supremum or an open-cell supremum.

An explicit lower-semicontinuity hypothesis on each weighted-density
cylinder permits the standard separable-index supremum measurability
theorem. The actual lattice sum is then measurable, even when infinite.
No finite norm, covering premise, or norm-propagation estimate is needed.

For an admitted finite interval solution, joint measurability supplies
the per-phase time measurability on the literal closed-time subtype.
The local lower-semicontinuity assumption remains explicit: it is NOT
derived from the present solution predicate or added to the target as a
new field. No values outside the physical time interval are constrained.
This is an optional representation/regularity bridge, not a universal
source route: the initial spatial-gradient bound alone gives no velocity
lower semicontinuity, so the premise need not hold even initially.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The actual closed-cell local supremum is parameter measurable under
per-phase measurability and explicit weighted-density local lower semicontinuity. -/
theorem measurable_bolLocalSup_of_lowerSemicontinuousOn
    {ι : Type*} [MeasurableSpace ι]
    {beta : ι → ℝ} {f : ι → NonnegativePhaseDensity d}
    (hbeta : Measurable beta)
    (hf : ∀ z : Boltzmann.PhasePoint d, Measurable (fun t ↦ f t z))
    (k : Fin d → ℤ)
    (hreg : ∀ t : ι, LowerSemicontinuousOn (bolIntegrand (beta t) (f t))
      {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :
    Measurable (fun t : ι ↦ bolLocalSup (beta t) (f t) k) := by
  have hweighted : ∀ z : Boltzmann.PhasePoint d,
      Measurable (fun t : ι ↦ bolIntegrand (beta t) (f t) z) := by
    intro z
    have hweight : Measurable (fun t : ι ↦ maxwellianWeight (beta t) z) :=
      ENNReal.measurable_ofReal.comp (hbeta.mul_const (‖z.2‖ ^ 2)).exp
    exact hweight.mul (hf z)
  have hrestricted : ∀ t : ι, LowerSemicontinuous
      (fun z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
        bolIntegrand (beta t) (f t) z.1) :=
    fun t ↦ lowerSemicontinuous_restrict_iff.mpr (hreg t)
  have hsup := measurable_iSup_of_lowerSemicontinuous
    (fun z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
      hweighted z.1) hrestricted
  have identification :
      (⨆ z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
        fun t : ι ↦ bolIntegrand (beta t) (f t) z.1) =
      (fun t : ι ↦ bolLocalSup (beta t) (f t) k) := by
    funext t
    simp only [iSup_apply, bolLocalSup]
  rwa [identification] at hsup

/-- The unchanged ordinary Bol norm is parameter measurable by its actual
countable lattice sum. Its values may be infinite. -/
theorem measurable_bolNorm_of_lowerSemicontinuousOn
    {ι : Type*} [MeasurableSpace ι]
    {beta : ι → ℝ} {f : ι → NonnegativePhaseDensity d}
    (hbeta : Measurable beta)
    (hf : ∀ z : Boltzmann.PhasePoint d, Measurable (fun t ↦ f t z))
    (hreg : ∀ (t : ι) (k : Fin d → ℤ),
      LowerSemicontinuousOn (bolIntegrand (beta t) (f t))
        {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :
    Measurable (fun t : ι ↦ bolNorm (beta t) (f t)) :=
  Measurable.tsum (fun k ↦ measurable_bolLocalSup_of_lowerSemicontinuousOn
    hbeta hf k (fun t ↦ hreg t k))

variable {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}

/-- The solution discharges time-slice measurability on its literal interval;
local lower semicontinuity of the weighted density remains an explicit premise. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_bolLocalSup_on_interval_of_lowerSemicontinuousOn
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : {t : ℝ // t ∈ paperSolutionTimeInterval T} → ℝ)
    (hbeta : Measurable beta) (k : Fin d → ℤ)
    (hreg : ∀ t : {t : ℝ // t ∈ paperSolutionTimeInterval T},
      LowerSemicontinuousOn (bolIntegrand (beta t) (f t.1))
        {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :
    Measurable (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
      bolLocalSup (beta t) (f t.1) k) := by
  apply measurable_bolLocalSup_of_lowerSemicontinuousOn hbeta _ k hreg
  intro z
  exact solution.measurable_jointDensity.comp
    (show Measurable (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦ (t, z)) from
      measurable_id.prodMk measurable_const)

/-- Ordinary Bol-norm time measurability for the actual solution on exactly
the closed-time carrier, still conditional on the explicit local regularity. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_bolNorm_on_interval_of_lowerSemicontinuousOn
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (beta : {t : ℝ // t ∈ paperSolutionTimeInterval T} → ℝ)
    (hbeta : Measurable beta)
    (hreg : ∀ (t : {t : ℝ // t ∈ paperSolutionTimeInterval T}) (k : Fin d → ℤ),
      LowerSemicontinuousOn (bolIntegrand (beta t) (f t.1))
        {z : Boltzmann.PhasePoint d | ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :
    Measurable (fun t : {t : ℝ // t ∈ paperSolutionTimeInterval T} ↦
      bolNorm (beta t) (f t.1)) :=
  Measurable.tsum (fun k ↦
    solution.measurable_bolLocalSup_on_interval_of_lowerSemicontinuousOn beta hbeta k
      (fun t ↦ hreg t k))

end

end Boltzmann.Kinetic
