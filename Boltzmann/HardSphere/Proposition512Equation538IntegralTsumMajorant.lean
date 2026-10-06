module

public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum

/-!
# A norm-majorant constructor for the equation-(5.38) analytic boundary

This module transfers `Definition538IntegralTsumBoundary` from a genuine
`L1` majorant family to an almost-everywhere norm-dominated family.  The
majorant boundary supplies termwise integrability and summability of the
integrated norms.  Almost-everywhere strong measurability and the
almost-everywhere norm bound then transfer those two properties to the
target family.

The proof does not exchange an infinite sum with an integral.  It constructs
the exact analytic boundary required by the existing interchange theorem;
the interchange may only be used afterwards through that boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

set_option autoImplicit false

noncomputable section

namespace Definition538IntegralTsumBoundary

variable {X I : Type*} [MeasurableSpace X] [Countable I]
  {mu : Measure X} [SigmaFinite mu]
  {term majorant : I → X → ℝ}

/-- A genuine `L1` majorant boundary, together with measurable target terms
and almost-everywhere norm domination, constructs the target family's exact
integral--`tsum` boundary. -/
theorem of_norm_le
    (majorantBoundary : Definition538IntegralTsumBoundary mu majorant)
    (term_aestronglyMeasurable : ∀ i,
      AEStronglyMeasurable (term i) mu)
    (term_norm_le_majorant_norm : ∀ i,
      ∀ᵐ x ∂mu, ‖term i x‖ ≤ ‖majorant i x‖) :
    Definition538IntegralTsumBoundary mu term := by
  have term_integrable : ∀ i, Integrable (term i) mu := by
    intro i
    exact (majorantBoundary.term_integrable i).mono
      (term_aestronglyMeasurable i)
      (term_norm_le_majorant_norm i)
  refine
    { term_integrable := term_integrable
      integral_norm_summable := ?_ }
  apply majorantBoundary.integral_norm_summable.of_norm_bounded
  intro i
  rw [Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact integral_mono_ae (term_integrable i).norm
    (majorantBoundary.term_integrable i).norm
    (term_norm_le_majorant_norm i)

end Definition538IntegralTsumBoundary

end

end Boltzmann.HardSphere
