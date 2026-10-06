module

public import Boltzmann.Estimates.Proposition518Equation579H0FilteredRealCoefficientSeries

/-!
# Equation-(5.79) `H0` factor-through obstruction boundary

## Source map

On printed page 55, equations (5.74)--(5.79) retain an unsubscripted tensor
carrier `H`, an external factor comparing `H1` with the full complement
`[s] \ H1`, and a regrouping by `H0 = H1 union p(L2)`.  This module isolates
one exact algebraic feature of the already formalized canonical-`H0` ambient
sum: for every explicit tensor carrier `H`, that sum factors as its
initial-density tensor times a residual finite signed sum.

The existing concrete full-tensor implementation is obtained by specializing
`H` to `[s]`; it is not a premise of the factorization theorem.  The retained
tensor and the ambient configuration `z` remain unchanged, and the residual
keeps the same paper external-coverage series, Penrose multiplier, canonical
`H0` filter, and `parameters.epsilon`.

## Conditional obstruction

The final theorem is deliberately conditional.  Two configurations obstruct
`Function.FactorsThrough` only when supplied witnesses have the same
restriction to `H0`, the same nonzero residual, and different tensor factors.
The theorem does not assert that such witnesses exist for an arbitrary input
density and does not claim that every instance fails to factor through `H0`.

## Nonclaims

This module does not replace the paper's `[s] \ H1` external factor by an
`H0 \ H1` factor, identify `H` with `H0`, infer a termwise statement from an
aggregate identity, or prove an individual cumulant, the full signed equation
(5.79), estimate (5.71), Proposition 5.18, the zero-time bound, or Theorem 1.
It introduces no cumulant representation and imports no Main module.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The retained initial-density tensor for the explicit paper label carrier
`H`, transported once from `ENNReal` to `Real`. -/
noncomputable def equation579TensorRealFactor
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H : PaperLabelSubset s)
    (z : PaperConfiguration d s) : ℝ :=
  (∏ label : {label : ℕ // label ∈ H.1},
      data.initialOneParticleDensity
        (restrictPaperConfiguration H z label)).toReal

/-- The finite signed canonical-`H0` residual after the tensor factor is
removed.  Its coefficient is the native paper external-coverage series. -/
noncomputable def equation579AmbientCoverageResidual
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (z : PaperConfiguration d s) : ℝ :=
  equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    H0 parameters.epsilon
      (fun H1 _F z' ↦
        (grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z' parameters.epsilon
            data.initialOneParticleDensity).toReal) z

/-- For arbitrary independent `H` and `H0`, the canonical-`H0` ambient sum
is exactly the retained tensor factor times its residual signed finite sum. -/
theorem equation579AmbientSeriesSum_eq_tensorFactor_mul_residual
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (z : PaperConfiguration d s) :
    equation579H0FilteredAmbientSeriesSum data H H0 z =
      equation579TensorRealFactor data H z *
        equation579AmbientCoverageResidual data H0 z := by
  classical
  unfold equation579TensorRealFactor
    equation579AmbientCoverageResidual
    equation579H0FilteredAmbientSeriesSum
    equation579UnorderedPenroseH0FilteredFixedMultiplierSum
    equation579AmbientSeriesRealCoefficient
  simp only [ENNReal.toReal_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H1 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    ring
  · simp only [hH0, ite_false, mul_zero]

/-- Supplied witnesses with equal `H0` restrictions and equal nonzero
residuals but unequal tensor factors rule out factor-through for this fixed
`H`, `H0`, and input data. -/
theorem not_factorsThrough_equation579AmbientSeriesSum_of_witnesses
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (z z' : PaperConfiguration d s)
    (hrestrict : restrictPaperConfiguration H0 z =
      restrictPaperConfiguration H0 z')
    (hresidual : equation579AmbientCoverageResidual data H0 z =
      equation579AmbientCoverageResidual data H0 z')
    (hresidual_ne :
      equation579AmbientCoverageResidual data H0 z' ≠ 0)
    (htensor : equation579TensorRealFactor data H z ≠
      equation579TensorRealFactor data H z') :
    ¬ Function.FactorsThrough
      (equation579H0FilteredAmbientSeriesSum data H H0)
      (restrictPaperConfiguration H0) := by
  intro hfactor
  have hsum := hfactor hrestrict
  rw [equation579AmbientSeriesSum_eq_tensorFactor_mul_residual,
    equation579AmbientSeriesSum_eq_tensorFactor_mul_residual,
    hresidual] at hsum
  exact htensor (mul_right_cancel₀ hresidual_ne hsum)

#print axioms equation579TensorRealFactor
#print axioms equation579AmbientCoverageResidual
#print axioms equation579AmbientSeriesSum_eq_tensorFactor_mul_residual
#print axioms not_factorsThrough_equation579AmbientSeriesSum_of_witnesses

end

end Boltzmann.Estimates
