module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalEquation536IntegralReindexing

/-!
# Integrated physical source terms at one retained tail subset

The fixed-ambient integration theorem for equation (5.36) produces one
genuinely summable series over the complete regular pair-tail carrier and one
over the retained actual-error carrier.  This file regroups those series by
their Definition-5.11 class and admissible physical tail subset.

For the regular branch, the value attached to a fixed subset still sums over
both the honest retained placement fiber and the genuine discarded-complement
fiber.  For the actual-error branch, it sums only over the honest retained
placement fiber, since the retained actual-error operator has already summed
the discarded complements.

All equalities follow from the summability supplied by
`Definition537PhysicalEquation536IntegralReindexingBoundary` and repeated
applications of `Summable.tsum_sigma`.  No subset covariance, constancy,
factorial collapse, Penrose factorization, epsilon scaling, orbit averaging,
or equation-(5.32) majorant is introduced here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Integrated values attached to one admissible subset -/

/-- The complete integrated regular source value attached to one
Definition-5.11 class and one admissible physical tail subset.

The two inner series retain, in order, the honest strict placement fiber and
the genuine discarded-complement fiber of that placement. -/
def definition537PhysicalRegularIntegratedSubsetSourceTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) : ℝ :=
  ∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
    ∑' complement :
        Definition510Equation517PhysicalRegularDiscardedComplementFiber
          placement.1.1,
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n
            ⟨definition511Class, subset, placement, complement⟩ tail
        ∂volume

/-- The complete integrated actual-error source value attached to one
Definition-5.11 error class and one admissible physical tail subset.

There is no discarded-complement coordinate here: it is already internal to
the genuine retained actual-error operator. -/
def definition537PhysicalActualErrorIntegratedSubsetSourceTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      n definition511Class) : ℝ :=
  ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
    ∫ tail,
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources z n
          ⟨definition511Class, subset, placement⟩ tail
      ∂volume

/-! ## Branches regrouped by class and subset -/

/-- The fixed-`n` regular integrated branch, grouped first by its
Definition-5.11 class and then by its admissible physical tail subset. -/
def definition537PhysicalRegularIntegratedSubsetBranch
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  ∑' definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalRegularIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset

/-- The fixed-`n` actual-error integrated branch, grouped first by its
Definition-5.11 error class and then by its admissible physical tail subset. -/
def definition537PhysicalActualErrorIntegratedSubsetBranch
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  ∑' definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset

namespace Definition537PhysicalEquation536IntegralReindexingBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s} {n : ℕ}

/-- The complete regular term-integral series regroups exactly by
Definition-5.11 class and admissible physical tail subset. -/
theorem regular_integralSeries_eq_integratedSubsetBranch
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    (∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i),
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume) =
      definition537PhysicalRegularIntegratedSubsetBranch
        data i family sources z n := by
  let term : Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i) → ℝ :=
    fun indexed ↦
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume
  have termSummable : Summable term := boundary.regular_integral_summable
  change (∑' indexed, term indexed) = _
  calc
    (∑' indexed, term indexed) =
        ∑' definition511Class, ∑' indexed,
          term ⟨definition511Class, indexed⟩ :=
      termSummable.tsum_sigma
    _ = ∑' definition511Class, ∑' subset,
          ∑' indexed, term ⟨definition511Class, subset, indexed⟩ := by
      apply tsum_congr
      intro definition511Class
      exact (termSummable.sigma_factor definition511Class).tsum_sigma
    _ = ∑' definition511Class, ∑' subset, ∑' placement,
          ∑' complement,
            term ⟨definition511Class, subset, placement, complement⟩ := by
      apply tsum_congr
      intro definition511Class
      apply tsum_congr
      intro subset
      exact ((termSummable.sigma_factor definition511Class).sigma_factor
        subset).tsum_sigma
    _ = definition537PhysicalRegularIntegratedSubsetBranch
        data i family sources z n := by
      rfl

/-- The complete actual-error term-integral series regroups exactly by
Definition-5.11 error class and admissible physical tail subset. -/
theorem actualError_integralSeries_eq_integratedSubsetBranch
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    (∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
        n (i.1 + 1) s (parameters.definition57ParametersAt i),
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume) =
      definition537PhysicalActualErrorIntegratedSubsetBranch
        data i family sources z n := by
  let term : Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i) → ℝ :=
    fun indexed ↦
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume
  have termSummable : Summable term := boundary.actualError_integral_summable
  change (∑' indexed, term indexed) = _
  calc
    (∑' indexed, term indexed) =
        ∑' definition511Class, ∑' indexed,
          term ⟨definition511Class, indexed⟩ :=
      termSummable.tsum_sigma
    _ = ∑' definition511Class, ∑' subset,
          ∑' placement, term ⟨definition511Class, subset, placement⟩ := by
      apply tsum_congr
      intro definition511Class
      exact (termSummable.sigma_factor definition511Class).tsum_sigma
    _ = definition537PhysicalActualErrorIntegratedSubsetBranch
        data i family sources z n := by
      rfl

/-! ## The unchanged inverse-factorial coefficient -/

/-- Multiplying the regular branch by the ambient inverse factorial commutes
with the exact class/subset regrouping. -/
theorem inverseFactorial_mul_regularIntegralSeries_eq_integratedSubsetBranch
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    definition48InverseFactorialReal n *
        (∑' indexed : Definition537PhysicalRegularPairTailFiberIndex
            n (i.1 + 1) s (parameters.definition57ParametersAt i),
          ∫ tail,
            definition537PhysicalRegularEquation517SourceTailTerm
              data i family sources z n indexed tail ∂volume) =
      definition48InverseFactorialReal n *
        definition537PhysicalRegularIntegratedSubsetBranch
          data i family sources z n := by
  rw [boundary.regular_integralSeries_eq_integratedSubsetBranch]

/-- Multiplying the actual-error branch by the ambient inverse factorial
commutes with the exact class/subset regrouping. -/
theorem inverseFactorial_mul_actualErrorIntegralSeries_eq_integratedSubsetBranch
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    definition48InverseFactorialReal n *
        (∑' indexed : Definition537PhysicalActualErrorRetainedTailIndex
            n (i.1 + 1) s (parameters.definition57ParametersAt i),
          ∫ tail,
            definition537PhysicalActualErrorEquation517SourceTailTerm
              data i family sources z n indexed tail ∂volume) =
      definition48InverseFactorialReal n *
        definition537PhysicalActualErrorIntegratedSubsetBranch
          data i family sources z n := by
  rw [boundary.actualError_integralSeries_eq_integratedSubsetBranch]

end Definition537PhysicalEquation536IntegralReindexingBoundary

/-! ## The weighted fixed-`n` source in subset coordinates -/

/-- The termwise-integrated physical equation-(5.17) source summand at one
ambient tail number after exact regrouping by class and admissible subset.
Its only coefficient remains the ambient inverse factorial `1 / n!`. -/
def definition537PhysicalEquation517IntegratedSubsetSourceCorrelationSummand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n *
    (definition537PhysicalRegularIntegratedSubsetBranch
        data i family sources z n +
      definition537PhysicalActualErrorIntegratedSubsetBranch
        data i family sources z n)

/-- Exact equality between the preceding complete-index integrated source
summand and its class/subset grouping.  The inverse factorial is unchanged. -/
theorem definition537PhysicalEquation517IntegratedSourceCorrelationSummand_eq_integratedSubsets
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    definition537PhysicalEquation517IntegratedSourceCorrelationSummand
        data i family sources z n =
      definition537PhysicalEquation517IntegratedSubsetSourceCorrelationSummand
        data i family sources z n := by
  unfold definition537PhysicalEquation517IntegratedSourceCorrelationSummand
  unfold
    definition537PhysicalEquation517IntegratedSubsetSourceCorrelationSummand
  rw [boundary.regular_integralSeries_eq_integratedSubsetBranch]
  rw [boundary.actualError_integralSeries_eq_integratedSubsetBranch]

/-- The original fixed-`n` physical source-correlation summand is exactly the
inverse-factorial-weighted class/subset grouping.  This theorem composes the
termwise integration result with the purely summable regrouping above. -/
theorem definition537PhysicalEquation517SourceCorrelationSummand_eq_integratedSubsets
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    definition537PhysicalEquation517SourceCorrelationSummand
        data i family sources z n =
      definition537PhysicalEquation517IntegratedSubsetSourceCorrelationSummand
        data i family sources z n := by
  rw [definition537PhysicalEquation517SourceCorrelationSummand_eq_integrated
    data i family sources z n boundary]
  exact
    definition537PhysicalEquation517IntegratedSourceCorrelationSummand_eq_integratedSubsets
      data i family sources z n boundary

end

end Boltzmann.HardSphere
