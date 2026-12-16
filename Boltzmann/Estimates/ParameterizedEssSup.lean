module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of a parameterized extended essential supremum

This is a generic measure-theoretic implementation prerequisite for the
essential-bound route in locked arXiv:2408.07818v3 Appendix A, complete
printed pages 188--189. The parameter carrier is any measurable space,
so an exact closed-time subtype can be used without an ambient extension.
The integrated measure is any s-finite measure, including restricted ones.

Joint measurability makes the measure of each strict superlevel section
measurable in the parameter. Its zero set is exactly an Iic preimage
under the essential supremum. No topology, semicontinuity, boundedness,
finite essential supremum, or parameter measure is assumed.

This theorem concerns only the actual essential supremum. It does not
replace an ordinary local supremum, define a different Bol norm, or prove
an equivalence with the ordinary norm without an explicit separate bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A jointly measurable extended nonnegative function has a measurable
essential supremum in its parameter for every s-finite integrated measure. -/
theorem measurable_parameterized_essSup
    {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {G : ι × Ω → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun t : ι => essSup (fun z : Ω => G (t, z)) μ) := by
  apply measurable_of_Iic
  intro C
  change MeasurableSet {t : ι | essSup (fun z : Ω => G (t, z)) μ ≤ C}
  have htail : Measurable (fun t : ι => μ {z : Ω | C < G (t, z)}) :=
    measurable_measure_prodMk_left (ν := μ) (measurableSet_lt measurable_const hG)
  have hsublevel : {t : ι | essSup (fun z : Ω => G (t, z)) μ ≤ C} =
      {t : ι | μ {z : Ω | C < G (t, z)} = 0} := by
    ext t
    change essSup (fun z : Ω => G (t, z)) μ ≤ C ↔ μ {z : Ω | C < G (t, z)} = 0
    constructor
    · intro h
      have hae : ∀ᵐ z : Ω ∂μ, G (t, z) ≤ C :=
        (ENNReal.ae_le_essSup (μ := μ) (fun z : Ω => G (t, z))).mono
          (fun _ hz => hz.trans h)
      simpa only [ae_iff, not_le] using hae
    · intro h
      apply essSup_le_of_ae_le C
      change ∀ᵐ z : Ω ∂μ, G (t, z) ≤ C
      simpa only [ae_iff, not_le] using h
  rw [hsublevel]
  exact htail measurableSet_eq

end

end Boltzmann.Estimates
