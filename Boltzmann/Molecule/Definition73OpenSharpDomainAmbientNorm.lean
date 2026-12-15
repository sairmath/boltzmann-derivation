module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Order.Group

/-!
# The literal open-domain cutoff is bounded by its own ambient norm



For a measure positive on every nonempty open set, a function continuous
on an open domain has its literal sharp indicator bounded POINTWISE by
that indicator's finite ambient L-infinity norm. The indicator need not
be continuous across the domain boundary: it is exactly zero outside the
open domain, including its frontier.

The proof first removes an open ambient null violation set. It never
restricts an ambient almost-everywhere assertion to a singular source,
changes the representative, or assumes any source measure. The compact
continuous corollary derives the finite ambient norm for the same test.
Neither finite ambient mass nor a nonempty domain is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpenSharpDomainAmbientNorm

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The exact sharp indicator on an open set is bounded at every point by
its own ambient L-infinity norm, using continuity only inside that set. -/
theorem indicator_abs_le_lpNorm
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure]
    (U : Set X) (hU : IsOpen U) (Q : X → ℝ) (hQ : ContinuousOn Q U)
    (hLp : MemLp (U.indicator Q) ∞ μ) :
    ∀ x, |U.indicator Q x| ≤ lpNorm (U.indicator Q) ∞ μ := by
  classical
  let B := lpNorm (U.indicator Q) ∞ μ
  have aeBound : ∀ᵐ x ∂μ, |U.indicator Q x| ≤ B := by
    simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hLp
  have badOpen : IsOpen (U ∩ {x | B < |Q x|}) :=
    hQ.abs.isOpen_inter_preimage hU isOpen_Ioi
  have badNull : μ (U ∩ {x | B < |Q x|}) = 0 := by
    apply measure_mono_null ?_ (ae_iff.mp aeBound)
    intro x hx
    change ¬ |U.indicator Q x| ≤ B
    rw [Set.indicator_of_mem hx.1]
    exact not_le.mpr hx.2
  have badEmpty : U ∩ {x | B < |Q x|} = ∅ :=
    badOpen.eq_empty_of_measure_zero badNull
  intro x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
    by_contra! hbad
    have member : x ∈ U ∩ {x | B < |Q x|} := ⟨hx, hbad⟩
    rw [badEmpty] at member
    exact Set.notMem_empty x member
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact lpNorm_nonneg

/-- Compact continuity derives finite ambient L-infinity norm and the
pointwise bound for the SAME sharp indicator; no norm bound is supplied. -/
theorem memLp_and_indicator_abs_le_lpNorm_of_compact
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure]
    (U : Set X) (hU : IsOpen U) (Q : X → ℝ)
    (hQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    MemLp (U.indicator Q) ∞ μ ∧
      ∀ x, |U.indicator Q x| ≤ lpNorm (U.indicator Q) ∞ μ := by
  have hLp : MemLp (U.indicator Q) ∞ μ :=
    MemLp.indicator hU.measurableSet.nullMeasurableSet (hQ.memLp_top_of_hasCompactSupport compactQ μ)
  exact ⟨hLp, indicator_abs_le_lpNorm μ U hU Q hQ.continuousOn hLp⟩

end

end Boltzmann.Molecule.OpenSharpDomainAmbientNorm
