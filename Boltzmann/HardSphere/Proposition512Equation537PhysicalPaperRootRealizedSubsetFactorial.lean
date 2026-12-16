module

public import Boltzmann.HardSphere.Proposition512Equation537Factorial
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedPlacementOrbit
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootSupportedRegularSourceFactorization

/-!
# Realized subset and factorial normalization in equation (5.37)

For one Definition-5.11 class, this module asks only for equality of the
complete realized-placement aggregates at the admissible tail subsets.  A
representative admissible subset is supplied explicitly; its subtype proof
already implies `|M|_p-s ≤ n`, so no coverage or canonical-subset constructor
is added to the public boundary.

The finite subset count converts the ambient `1 / n!` coefficient into the
two factorials printed in equation (5.37).  If the representative placement
also carries the explicit full realized-orbit boundary, the
`1 / (|M|_p-s)!` factor is retained as the generally nonconstant normalized
permutation average required by Remark 5.13.

The final specialization uses only the support-restricted factorized term.
It does not identify that term with a full complementary flow or equation
(5.6), and it assumes no unrealized placement coverage.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Aggregate covariance across admissible subsets -/

/-- The minimal cross-subset input: equality of the complete
realized-placement aggregate at every admissible subset with the aggregate
at one explicitly supplied representative subset.

This does not supply a placement map, support transport, termwise covariance,
or any off-support analytic statement. -/
structure
    Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (representativeSubset :
      Definition537PhysicalRegularAdmissibleTailSubset n definition511Class)
    (term : ∀ subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset → ℝ) : Prop where
  subset_tsum_eq_representative :
    ∀ subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      (∑' placement, term subset placement) =
        ∑' placement, term representativeSubset placement

namespace
  Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {n : ℕ} {s_le_ambient : s ≤ s + n}
  {source : Definition536Equation517PhysicalAmbientSourceData
    data i family (s + n) s_le_ambient}
  {definition511Class : Definition511F
    (parameters.definition57ParametersAt i) (i.1 + 1) s}
  {representativeSubset :
    Definition537PhysicalRegularAdmissibleTailSubset n definition511Class}
  {term : ∀ subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class,
    Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
      source subset → ℝ}

private theorem rootIndex_le_particleCount :
    s ≤ definition537Definition511FParticleCount definition511Class := by
  refine Quotient.inductionOn definition511Class ?_
  intro representative
  exact rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
    representative.1 s representative.2.1.2.2.1

private theorem nonroot_le_of_admissibleSubset
    (representativeSubset :
      Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class) :
    definition537Definition511FParticleCount definition511Class - s ≤ n := by
  have card_eq : representativeSubset.1.card =
      definition537Definition511FParticleCount definition511Class - s := by
    simpa only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      and_true]
      using representativeSubset.2
  calc
    definition537Definition511FParticleCount definition511Class - s =
        representativeSubset.1.card := card_eq.symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ representativeSubset.1
    _ = n := Fintype.card_fin n

private theorem card_admissibleTailSubset :
    Fintype.card
        (Definition537PhysicalRegularAdmissibleTailSubset
          n definition511Class) =
      n.choose
        (definition537Definition511FParticleCount definition511Class - s) := by
  let subsetFamily := Finset.powersetCard
    (definition537Definition511FParticleCount definition511Class - s)
    (Finset.univ : Finset (Fin n))
  let reindex :
      Definition537PhysicalRegularAdmissibleTailSubset
          n definition511Class ≃ ↑subsetFamily := by
    dsimp only [subsetFamily]
    exact Equiv.refl _
  calc
    Fintype.card
        (Definition537PhysicalRegularAdmissibleTailSubset
          n definition511Class) =
        Fintype.card ↑subsetFamily := Fintype.card_congr reindex
    _ = subsetFamily.card := Fintype.card_coe subsetFamily
    _ = n.choose
        (definition537Definition511FParticleCount definition511Class - s) :=
      definition537_card_nonrootPowersetCard n
        (definition537Definition511FParticleCount definition511Class) s

private theorem subsetSeries_eq_choose_mul_representative
    (covariance :
      Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary
        source definition511Class representativeSubset term) :
    (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      ∑' placement, term subset placement) =
      (n.choose
          (definition537Definition511FParticleCount definition511Class - s) : ℝ) *
        ∑' placement, term representativeSubset placement := by
  rw [tsum_fintype]
  calc
    (∑ subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      ∑' placement, term subset placement) =
        ∑ _subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement, term representativeSubset placement := by
      apply Finset.sum_congr rfl
      intro subset _
      exact covariance.subset_tsum_eq_representative subset
    _ = (Fintype.card
          (Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class) : ℝ) *
        ∑' placement, term representativeSubset placement := by
      simp
    _ = (n.choose
          (definition537Definition511FParticleCount definition511Class - s) : ℝ) *
        ∑' placement, term representativeSubset placement := by
      rw [card_admissibleTailSubset]

/-- Exact `1 / n!` and subset-count collapse into the two factorials of
equation (5.37), at the supplied representative realized subset. -/
theorem inverseFactorial_mul_subsetSeries_eq_representative
    (covariance :
      Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary
        source definition511Class representativeSubset term) :
    definition48InverseFactorialReal n *
        (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement, term subset placement) =
      (definition48InverseFactorialReal
          (definition537Definition511FParticleCount definition511Class - s) *
        definition48InverseFactorialReal
          (n - (definition537Definition511FParticleCount
            definition511Class - s))) *
        ∑' placement, term representativeSubset placement := by
  rw [covariance.subsetSeries_eq_choose_mul_representative]
  rw [← mul_assoc,
    definition537_inverseFactorialReal_mul_choose_nonroot
      rootIndex_le_particleCount
      (nonroot_le_of_admissibleSubset representativeSubset)]

/-- Paper-faithful classwise endpoint: the subset factorial collapse followed
by a separately certified full realized permutation orbit.  The normalized
orbit average remains generally nonconstant. -/
theorem
    inverseFactorial_mul_subsetSeries_eq_complementFactorial_mul_normalizedOrbitAverage
    (covariance :
      Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary
        source definition511Class representativeSubset term)
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source representativeSubset)
    (orbit :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        source placement) :
    definition48InverseFactorialReal n *
        (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' realizedPlacement, term subset realizedPlacement) =
      definition48InverseFactorialReal
          (n - (definition537Definition511FParticleCount
            definition511Class - s)) *
        orbit.normalizedOrbitAverage (term representativeSubset) := by
  rw [covariance.inverseFactorial_mul_subsetSeries_eq_representative]
  rw [orbit.tsum_eq_permutationSum]
  unfold
    Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary.normalizedOrbitAverage
  ring

end
  Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary

/-! ## The support-only factorized integral specialization -/

/-- One class/subset/realized-placement term after support-only factorization
and tail integration. -/
def definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class)
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) subset) : ℝ :=
  ∫ tail,
    definition537PhysicalPaperRootSupportedFactorizedRetainedSourceTailTerm
      data i family sources z n penroseBlock factorization placement tail
    ∂volume

/-- Fixed-class equation-(5.37) specialization for the actual supported
factorized placement integrals.  The missing aggregate covariance and
realized-orbit closure/faithfulness remain explicit. -/
theorem
    definition537PhysicalPaperRoot_inverseFactorial_mul_supportedFactorizedSubsetSeries_eq_normalizedOrbitAverage
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (penroseBlock : Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization :
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n penroseBlock)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (representativeSubset :
      Definition537PhysicalRegularAdmissibleTailSubset n definition511Class)
    (covariance :
      Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary
        (sources (s + n) (by omega)) definition511Class representativeSubset
        (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z n penroseBlock factorization))
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        (sources (s + n) (by omega)) representativeSubset)
    (orbit :
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
        (sources (s + n) (by omega)) placement) :
    definition48InverseFactorialReal n *
        (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' realizedPlacement,
            definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
              data i family sources z n penroseBlock factorization subset
                realizedPlacement) =
      definition48InverseFactorialReal
          (n - (definition537Definition511FParticleCount
            definition511Class - s)) *
        orbit.normalizedOrbitAverage
          (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
            data i family sources z n penroseBlock factorization
              representativeSubset) := by
  exact
    covariance.inverseFactorial_mul_subsetSeries_eq_complementFactorial_mul_normalizedOrbitAverage
      placement orbit

end

end Boltzmann.HardSphere
