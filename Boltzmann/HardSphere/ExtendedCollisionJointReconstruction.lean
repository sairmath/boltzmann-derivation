module

public import Mathlib.Data.NNReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Joint measurable reconstruction from exact integer-horizon histories

Countably many fixed-integer AE measurable histories admit measurable
representatives agreeing outside one initial null set. A measurable
truncation operation and the strict upper integer `ceil q + 1` then give
one jointly measurable representative agreeing for every observation time
outside that same initial null set. No collision-word selection is used.
The dynamical application discharges the truncation identity from actual
sorted histories; the generic lemma adds no external dynamics assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-- Exact truncation from integer horizons upgrades fixed-integer AE
measurability to a joint measurable representative, with one initial AE
set before all observation times. This lemma is independent of dynamics. -/
theorem exists_measurable_joint_of_integer_reconstruction
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (mu : Measure A) (history : ℝ≥0 → A → B) (truncate : ℝ≥0 → B → B)
    (measurableTruncate : Measurable (fun p : ℝ≥0 × B => truncate p.1 p.2))
    (integerMeasurable : ∀ horizon : ℕ, AEMeasurable (history horizon) mu)
    (reconstruct : ∀ (query : ℝ≥0) (horizon : ℕ), query < (horizon : ℝ≥0) →
      ∀ initial, history query initial = truncate query (history horizon initial)) :
    ∃ reader : ℝ≥0 × A → B, Measurable reader ∧
      ∀ᵐ initial ∂mu, ∀ query : ℝ≥0, reader (query, initial) = history query initial := by
  let representative := fun horizon : ℕ =>
    (integerMeasurable horizon).mk (history horizon)
  have measurableRepresentative : Measurable
      (fun p : ℕ × A => representative p.1 p.2) :=
    measurable_from_prod_countable_right fun horizon =>
      (integerMeasurable horizon).measurable_mk
  let upper := fun query : ℝ≥0 => Nat.ceil query + 1
  have measurableUpper : Measurable upper :=
    (measurable_from_nat (f := fun index : ℕ => index + 1)).comp Nat.measurable_ceil
  have queryBelow (query : ℝ≥0) : query < (upper query : ℝ≥0) := by
    apply lt_of_le_of_lt (Nat.le_ceil query)
    exact Nat.cast_lt.mpr (Nat.lt_succ_self (Nat.ceil query))
  let reader := fun p : ℝ≥0 × A =>
    truncate p.1 (representative (upper p.1) p.2)
  have measurableReader : Measurable reader :=
    measurableTruncate.comp (measurable_fst.prodMk
      (measurableRepresentative.comp
        ((measurableUpper.comp measurable_fst).prodMk measurable_snd)))
  refine ⟨reader, measurableReader, ?_⟩
  have agrees : ∀ᵐ initial ∂mu, ∀ horizon : ℕ,
      history horizon initial = representative horizon initial :=
    ae_all_iff.mpr fun horizon => (integerMeasurable horizon).ae_eq_mk
  filter_upwards [agrees] with initial allInteger
  intro query
  change truncate query (representative (upper query) initial) = history query initial
  rw [← allInteger (upper query)]
  exact (reconstruct query (upper query) (queryBelow query) initial).symm

end

end Boltzmann.HardSphere
