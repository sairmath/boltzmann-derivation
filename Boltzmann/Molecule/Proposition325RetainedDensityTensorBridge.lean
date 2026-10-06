module

public import Boltzmann.Molecule.Proposition325InitialDensityBridge

/-!
# Retained initial-density tensor representation

Equation (5.79) on printed page 55 writes its retained factor as
`(f^A(0))^{tensor H}`, with an unsubscripted `H`; equation (5.82) on printed
page 56 later writes `H0`.  Proposition 3.25, equation (3.16) on printed page
34, identifies `f^A(0)` with the initial one-particle density.  This module
composes that initial-value identity with the existing `ENNReal.ofReal`
representation bridge and finite-product algebra on an arbitrary literal
`PaperLabelSubset` carrier.  It does not decide whether the `H` printed in
(5.79) is intended to be `H0`, `H1`, or another carrier.

The public theorem states an exact equality: the `ENNReal.ofReal` of the
absolute value of the retained real tensor is the product of the represented
initial one-particle densities.  When the supplied subset is empty, both
products are empty products and therefore equal to `1`; no separate
nonemptiness premise is needed.

This representation does not imply that either product is at most `1`.
A probability density need not be pointwise bounded by `1`, and no such
bound is assumed or proved here.  The theorem is conditional on the supplied
equation-(3.16) realization.  It does not construct that realization,
identify the other factors in equation (5.79), construct `H0` or a Penrose
output, prove an initial cumulant or Proposition 5.18, or derive a zero-time
correlation estimate.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Statistical
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

private theorem ofReal_abs_fA_zero_labelTensor_eq_initialDensityProduct
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (labels : Finset ℕ) (z : LabelConfiguration d labels) :
    ENNReal.ofReal
        |∏ label : {label : ℕ // label ∈ labels}, data.fA 0 (z label)| =
      ∏ label : {label : ℕ // label ∈ labels},
        data.initialOneParticleDensity (z label) := by
  classical
  rw [Finset.abs_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  apply Finset.prod_congr rfl
  intro label _
  rw [abs_of_nonneg]
  · exact (initialOneParticleDensity_eq_ofReal_fA_zero h316 (z label)).symm
  · rw [h316.1 (z label)]
    exact data.initialOneParticleDensityReal_nonnegative (z label)

/-- An arbitrary literal-subset tensor at time zero, transported through
equation (3.16) to the exact initial-density product.  The statement does not
identify this subset with the unsubscripted `H` printed in equation (5.79) or
the `H0` printed in equation (5.82). -/
theorem ofReal_abs_fA_zero_retainedTensor_eq_initialDensityProduct
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (z : PaperConfiguration d s) :
    ENNReal.ofReal
        |∏ label : {label : ℕ // label ∈ H.1},
          data.fA 0 (restrictPaperConfiguration H z label)| =
      ∏ label : {label : ℕ // label ∈ H.1},
        data.initialOneParticleDensity
          (restrictPaperConfiguration H z label) := by
  exact ofReal_abs_fA_zero_labelTensor_eq_initialDensityProduct
    h316 H.1 (restrictPaperConfiguration H z)

end

end Boltzmann.Molecule
