module

public import Boltzmann.Estimates.Proposition518Equation579FixedPenroseCoverage
public import Boltzmann.Molecule.Proposition325RetainedDensityTensorBridge

/-!
# Independent tensor carrier for one fixed Penrose output around equation (5.79)

Printed equation (5.79) on page 55 writes the tensor exponent as an
unsubscripted `H`, while its fixed Penrose summand is indexed by `H1` and
`L2` subject to `H1 union p(L2) = H0`.  Equation (5.82) on page 56 later
displays the tensor exponent `H0`.  This module does not silently decide
whether the `H` in (5.79) means `H0`, `H1`, or another carrier.  It instead
keeps an arbitrary tensor carrier `H` independent from the retained
fixed-Penrose carrier `H1`.

The public magnitude carrier multiplies the literal real `f^A(0)` tensor on
`H` by the fixed-output absolute coverage series on `H1`.  Both factors use
one `Proposition325Dependencies` record: the grand-canonical series uses the
same `parameters.epsilon` and `data.initialOneParticleDensity` represented by
that record.  Under the explicit equation-(3.16) premise, an exact equality
first transports the tensor to the initial-density product on `H`.  The sharp
majorant then retains both that product and the selected-edge product; it
does not bound either one by `1`.

This is a conditional two-carrier representation boundary, not the full
equation-(5.79) summand or cumulant.  It does not identify `H` with `H0` or
`H1`, construct `H0`, define the vertex support `p(L2)`, or prove
`H1 union p(L2) = H0`.  The abstract edge carrier has no supplied endpoint
map from which that support could be recovered.  The module also does not
construct the paper edge set, Penrose map, range output, forest properties,
or physical event; repair the non-strict contact overlap pointwise; reduce
the external full-configuration dependence to `H0`; sum over outputs; or
consume the equation-(5.80) candidate or any of its threshold theorems.  The
ambient coverage series remains explicitly on the right-hand side.

A probability density need not be pointwise at most `1`, and no such bound is
assumed.  The module does not construct the equation-(3.16) realization,
prove a forest or cumulant estimate, Proposition 5.18, a `B0` consequence, or
a zero-time correlation rate.  No nonemptiness premise is imposed on either
`H` or `H1`; the tensor on `H` retains the exact empty-product convention,
but no complete series is asserted to equal `1` in an empty-carrier case.
Any later interpretation of the printed tensor must supply an explicit
equality `H = H0` or `H = H1`; the former additionally requires a separate
support and union bridge.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The magnitude carrier obtained by adjoining the real tensor on an
independent literal subset `H` to the fixed-output absolute coverage series
whose retained subset is `H1`.  The parameter epsilon and initial density are
taken from the same dependency package. -/
noncomputable def
    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (E : Finset Edge) (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : PaperConfiguration d s → Edge → Prop) : ℝ≥0∞ :=
  ENNReal.ofReal
      |∏ label : {label : ℕ // label ∈ H.1},
        data.fA 0 (restrictPaperConfiguration H z label)| *
    grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries
      H1 z parameters.epsilon data.initialOneParticleDensity
        E specification F event

/-- Equation (3.16) gives the exact representation of the real tensor on
`H` by its initial-density product before applying the independent `H1`
fixed-Penrose majorant. -/
theorem
    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries_eq_initialDensityProduct_mul_absoluteCoverageSeries
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (E : Finset Edge) (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : PaperConfiguration d s → Edge → Prop) :
    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries
        data H H1 z E specification F event =
      (∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries
          H1 z parameters.epsilon data.initialOneParticleDensity
            E specification F event := by
  unfold
    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries
  rw [ofReal_abs_fA_zero_retainedTensor_eq_initialDensityProduct
    h316 H z]

/-- The sharp two-carrier majorant retains the density product on `H` and the
selected-edge product from the certified Penrose output, alongside the
ambient coverage series on `H1`; neither product is discarded. -/
theorem
    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries_le_initialDensityProduct_mul_selected_mul_ambient
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (E : Finset Edge) (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : PaperConfiguration d s → Edge → Prop) :
    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries
        data H H1 z E specification F event ≤
      (∏ label : {label : ℕ // label ∈ H.1},
          data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)) *
        (ENNReal.ofReal
            (∏ edge ∈ specification.selected F.1,
              penroseEventIndicator (event z edge)) *
          grandCanonicalWeightedEquation579PaperExternalCoverageSeries
            H1 z parameters.epsilon data.initialOneParticleDensity) := by
  rw [
    grandCanonicalWeightedEquation579FixedPenroseTensorCarrierMagnitudeSeries_eq_initialDensityProduct_mul_absoluteCoverageSeries
      h316 H H1 z E specification F event]
  apply mul_le_mul_right
  exact
    grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries_le_selected_mul_ambient
      H1 z parameters.epsilon data.initialOneParticleDensity
        E specification F event

end

end Boltzmann.Estimates
