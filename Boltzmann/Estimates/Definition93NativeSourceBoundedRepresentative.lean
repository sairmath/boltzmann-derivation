module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# A bounded representative intrinsic to the given source measure



A real measurable test bounded almost everywhere for its actual source
measure may be replaced by a globally bounded measurable test. The
replacement is zero wherever the original test is zero, so arbitrary
pointwise support implications are preserved. Both positive and negative
weighted source measures remain exactly equal to their originals.

The almost-everywhere hypothesis and equality use the SAME given measure.
In particular, this result does not restrict an ambient-volume exceptional
set to a singular source, impose finiteness on the source, or identify a
physical measure or a prescribed conditional fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeSourceBoundedRepresentative

open MeasureTheory
open scoped ENNReal

/-- Clip only exceptional values of the actual source-AE bound, preserving
pointwise zeros and the two signed weighted measures without any finiteness
assumption on the source measure. -/
theorem exists_measurable_bounded_representative
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Q : α → ℝ) (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ᵐ x ∂μ, |Q x| ≤ B) :
    ∃ Q' : α → ℝ,
      Measurable Q' ∧
      (∀ x, Q x = 0 → Q' x = 0) ∧
      (∀ x, |Q' x| ≤ B) ∧
      Q' =ᵐ[μ] Q ∧
      μ.withDensity (fun x => ENNReal.ofReal (Q' x)) =
        μ.withDensity (fun x => ENNReal.ofReal (Q x)) ∧
      μ.withDensity (fun x => ENNReal.ofReal (-Q' x)) =
        μ.withDensity (fun x => ENNReal.ofReal (-Q x)) := by
  classical
  let clipped : α → ℝ := fun x => if |Q x| ≤ B then Q x else 0
  have measurableClipped : Measurable clipped :=
    Measurable.ite (measurableSet_le hQ.abs measurable_const) hQ measurable_const
  have zeroClipped (x : α) (zero : Q x = 0) : clipped x = 0 := by
    simp only [clipped, zero, ite_self]
  have boundedClipped (x : α) : |clipped x| ≤ B := by
    by_cases good : |Q x| ≤ B
    · simpa only [clipped, ite_eq_left good] using good
    · simpa only [clipped, ite_eq_right good, abs_zero] using hB
  have same : clipped =ᵐ[μ] Q :=
    bound.mono fun _ good => ite_eq_left good
  have positive : μ.withDensity (fun x => ENNReal.ofReal (clipped x)) =
      μ.withDensity (fun x => ENNReal.ofReal (Q x)) :=
    withDensity_congr_ae (same.mono fun _ equal => congrArg ENNReal.ofReal equal)
  have negative : μ.withDensity (fun x => ENNReal.ofReal (-clipped x)) =
      μ.withDensity (fun x => ENNReal.ofReal (-Q x)) :=
    withDensity_congr_ae
      (same.mono fun _ equal => congrArg (fun value : ℝ => ENNReal.ofReal (-value)) equal)
  exact ⟨clipped, measurableClipped, zeroClipped, boundedClipped, same, positive, negative⟩

/-- An intrinsic finite source `L∞` norm supplies the bound in the preceding
construction. The same given source, not an ambient volume, defines the norm
and both preserved weighted measures. -/
theorem exists_measurable_lpNorm_bounded_representative
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Q : α → ℝ) (hQ : Measurable Q) (hMem : MemLp Q ∞ μ) :
    ∃ Q' : α → ℝ,
      Measurable Q' ∧
      (∀ x, Q x = 0 → Q' x = 0) ∧
      (∀ x, |Q' x| ≤ lpNorm Q ∞ μ) ∧
      Q' =ᵐ[μ] Q ∧
      μ.withDensity (fun x => ENNReal.ofReal (Q' x)) =
        μ.withDensity (fun x => ENNReal.ofReal (Q x)) ∧
      μ.withDensity (fun x => ENNReal.ofReal (-Q' x)) =
        μ.withDensity (fun x => ENNReal.ofReal (-Q x)) := by
  have bound : ∀ᵐ x ∂μ, |Q x| ≤ lpNorm Q ∞ μ := by
    simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hMem
  exact exists_measurable_bounded_representative μ Q hQ (lpNorm Q ∞ μ)
    lpNorm_nonneg bound

end Boltzmann.Molecule.NativeSourceBoundedRepresentative
