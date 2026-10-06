module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalIntegratedSubsetTerms
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailPermutation

/-!
# Conditional physical subset normalization in equation (5.37)

At fixed ambient tail number `n`, the preceding module groups the integrated
physical source by a Definition-5.11 class and an admissible retained
nonroot subset of `Fin n`.  This file performs the finite normalization and
the exact binomial/factorial calculation from equation (5.37).

For a class with particle count `m`, the normalized subset is available only
under the explicit range condition `m - s <= n`.  Unsupported classes are
assigned the explicit value zero, and their original subset carrier is proved
empty.  There is no choice of a representative outside this range.

The missing physical relabeling input is isolated separately for the regular
and actual-error branches.  Each boundary states covariance only for the
complete integrated value attached to one fixed subset.  In particular, it
does not assert constancy of individual signed Penrose terms or of unresolved
placement terms.

The resulting coefficient is exactly
`1 / ((m-s)! (n-(m-s))!)`.  The first inverse factorial remains present; no
placement-orbit multiplicity is introduced or canceled.  This file contains
no Penrose factorization, epsilon scaling, equation-(5.32) majorant, or orbit
average.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Intrinsic range and normalized admissible subsets -/

/-- Every regular Definition-5.11 class has at least its `s` root particle
lines.  This makes the paper expression `|M|_p - s` nontruncated. -/
theorem definition537_rootIndex_le_definition511FParticleCount
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511F parameters ell s) :
    s ≤ definition537Definition511FParticleCount definition511Class := by
  refine Quotient.inductionOn definition511Class ?_
  intro representative
  exact rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
    representative.1 s representative.2.1.2.2.1

/-- Every actual-error Definition-5.11 class has at least its `s` root
particle lines. -/
theorem definition537_rootIndex_le_definition511FErrorParticleCount
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s) :
    s ≤ definition537Definition511FErrorParticleCount
      definition511Class := by
  refine Quotient.inductionOn definition511Class ?_
  intro representative
  exact rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
    representative.1 s representative.2.1.2.2.1

/-- The first `|M|_p-s` tail coordinates, packaged in the exact admissible
subset carrier of one regular Definition-5.11 class.  The range proof is an
explicit argument. -/
def definition537PhysicalRegularNormalizedAdmissibleTailSubset
    {parameters : Definition57Parameters} {ell s : ℕ} (n : ℕ)
    (definition511Class : Definition511F parameters ell s)
    (nonroot_le :
      definition537Definition511FParticleCount definition511Class - s ≤ n) :
    Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class :=
  ⟨definition537NormalizedTailSubset n
      (definition537Definition511FParticleCount definition511Class) s
      nonroot_le,
    definition537NormalizedTailSubset_mem_powersetCard nonroot_le⟩

/-- The corresponding explicitly supported normalized subset for an
actual-error Definition-5.11 class. -/
def definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
    {parameters : Definition57Parameters} {ell s : ℕ} (n : ℕ)
    (definition511Class : Definition511FError parameters ell s)
    (nonroot_le :
      definition537Definition511FErrorParticleCount definition511Class - s ≤ n) :
    Definition537PhysicalErrorAdmissibleTailSubset
      n definition511Class :=
  ⟨definition537NormalizedTailSubset n
      (definition537Definition511FErrorParticleCount definition511Class) s
      nonroot_le,
    definition537NormalizedTailSubset_mem_powersetCard nonroot_le⟩

/-! ## Exact aggregate-level covariance boundaries -/

/-- The missing regular relabeling input for equation (5.37), stated only at
the level of the complete integrated fixed-subset aggregate.

The hypothesis neither identifies individual placement/complement terms nor
asserts covariance under an arbitrary tail permutation. -/
structure Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : Prop where
  /-- Every admissible fixed-subset aggregate equals the aggregate at the
  explicitly supported normalized subset of the same class. -/
  subset_eq_normalized :
    ∀ (definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (nonroot_le :
        definition537Definition511FParticleCount definition511Class - s ≤ n)
      (subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class),
      definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset =
        definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalRegularNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le)

/-- The analogous missing covariance input for the complete integrated
actual-error fixed-subset aggregate.  No discarded-complement coordinate is
added to the retained actual-error carrier. -/
structure Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : Prop where
  /-- Every admissible actual-error aggregate equals its explicitly
  supported normalized-subset aggregate. -/
  subset_eq_normalized :
    ∀ (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (nonroot_le :
        definition537Definition511FErrorParticleCount definition511Class - s ≤ n)
      (subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class),
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset =
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le)

/-! ## Cardinalities and classwise finite collapse -/

/-- The regular admissible-subset carrier has the exact binomial cardinality
from equation (5.37). -/
theorem definition537_card_physicalRegularAdmissibleTailSubset
    {parameters : Definition57Parameters} {ell s : ℕ} (n : ℕ)
    (definition511Class : Definition511F parameters ell s) :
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

/-- The actual-error admissible-subset carrier has the corresponding exact
binomial cardinality. -/
theorem definition537_card_physicalErrorAdmissibleTailSubset
    {parameters : Definition57Parameters} {ell s : ℕ} (n : ℕ)
    (definition511Class : Definition511FError parameters ell s) :
    Fintype.card
        (Definition537PhysicalErrorAdmissibleTailSubset
          n definition511Class) =
      n.choose
        (definition537Definition511FErrorParticleCount definition511Class - s) := by
  let subsetFamily := Finset.powersetCard
    (definition537Definition511FErrorParticleCount definition511Class - s)
    (Finset.univ : Finset (Fin n))
  let reindex :
      Definition537PhysicalErrorAdmissibleTailSubset
          n definition511Class ≃ ↑subsetFamily := by
    dsimp only [subsetFamily]
    exact Equiv.refl _
  calc
    Fintype.card
        (Definition537PhysicalErrorAdmissibleTailSubset
          n definition511Class) =
        Fintype.card ↑subsetFamily := Fintype.card_congr reindex
    _ = subsetFamily.card := Fintype.card_coe subsetFamily
    _ = n.choose
        (definition537Definition511FErrorParticleCount definition511Class - s) :=
      definition537_card_nonrootPowersetCard n
        (definition537Definition511FErrorParticleCount definition511Class) s

namespace Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s} {n : ℕ}

/-- For one explicitly supported regular class, the complete admissible
subset series is the binomial coefficient times its normalized aggregate. -/
theorem subsetSeries_eq_choose_mul_normalized
    (covariance :
      Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (nonroot_le :
      definition537Definition511FParticleCount definition511Class - s ≤ n) :
    (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalRegularIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset) =
      (n.choose
          (definition537Definition511FParticleCount definition511Class - s) : ℝ) *
        definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalRegularNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le) := by
  rw [tsum_fintype]
  calc
    (∑ subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalRegularIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset) =
        ∑ _subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          definition537PhysicalRegularIntegratedSubsetSourceTerm
            data i family sources z n definition511Class
              (definition537PhysicalRegularNormalizedAdmissibleTailSubset
                n definition511Class nonroot_le) := by
      apply Finset.sum_congr rfl
      intro subset _
      exact covariance.subset_eq_normalized
        definition511Class nonroot_le subset
    _ = (Fintype.card
          (Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class) : ℝ) *
        definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalRegularNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le) := by
      simp
    _ = (n.choose
          (definition537Definition511FParticleCount definition511Class - s) : ℝ) *
        definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalRegularNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le) := by
      rw [definition537_card_physicalRegularAdmissibleTailSubset]

/-- Multiplication by `1/n!` converts the regular binomial count into the
two inverse factorials printed in equation (5.37).  The residual
`1/(|M|_p-s)!` remains explicit. -/
theorem inverseFactorial_mul_subsetSeries_eq_normalized
    (covariance :
      Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
        data i family sources z n)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (nonroot_le :
      definition537Definition511FParticleCount definition511Class - s ≤ n) :
    definition48InverseFactorialReal n *
        (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          definition537PhysicalRegularIntegratedSubsetSourceTerm
            data i family sources z n definition511Class subset) =
      (definition48InverseFactorialReal
          (definition537Definition511FParticleCount definition511Class - s) *
        definition48InverseFactorialReal
          (n - (definition537Definition511FParticleCount
            definition511Class - s))) *
        definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalRegularNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le) := by
  rw [covariance.subsetSeries_eq_choose_mul_normalized
    definition511Class nonroot_le]
  rw [← mul_assoc,
    definition537_inverseFactorialReal_mul_choose_nonroot
      (definition537_rootIndex_le_definition511FParticleCount
        definition511Class) nonroot_le]

end Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary

namespace Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s} {n : ℕ}

/-- For one explicitly supported actual-error class, the complete
admissible-subset series is its binomial count times the normalized
aggregate. -/
theorem subsetSeries_eq_choose_mul_normalized
    (covariance :
      Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
        data i family sources z n)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (nonroot_le :
      definition537Definition511FErrorParticleCount definition511Class - s ≤ n) :
    (∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset) =
      (n.choose
          (definition537Definition511FErrorParticleCount definition511Class - s) : ℝ) *
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le) := by
  rw [tsum_fintype]
  calc
    (∑ subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset) =
        ∑ _subset : Definition537PhysicalErrorAdmissibleTailSubset
            n definition511Class,
          definition537PhysicalActualErrorIntegratedSubsetSourceTerm
            data i family sources z n definition511Class
              (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                n definition511Class nonroot_le) := by
      apply Finset.sum_congr rfl
      intro subset _
      exact covariance.subset_eq_normalized
        definition511Class nonroot_le subset
    _ = (Fintype.card
          (Definition537PhysicalErrorAdmissibleTailSubset
            n definition511Class) : ℝ) *
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le) := by
      simp
    _ = (n.choose
          (definition537Definition511FErrorParticleCount definition511Class - s) : ℝ) *
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le) := by
      rw [definition537_card_physicalErrorAdmissibleTailSubset]

/-- The actual-error class has the same exact equation-(5.37) factorial
coefficient, with its residual `1/(|M|_p-s)!` preserved. -/
theorem inverseFactorial_mul_subsetSeries_eq_normalized
    (covariance :
      Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
        data i family sources z n)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (nonroot_le :
      definition537Definition511FErrorParticleCount definition511Class - s ≤ n) :
    definition48InverseFactorialReal n *
        (∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
            n definition511Class,
          definition537PhysicalActualErrorIntegratedSubsetSourceTerm
            data i family sources z n definition511Class subset) =
      (definition48InverseFactorialReal
          (definition537Definition511FErrorParticleCount definition511Class - s) *
        definition48InverseFactorialReal
          (n - (definition537Definition511FErrorParticleCount
            definition511Class - s))) *
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class
            (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              n definition511Class nonroot_le) := by
  rw [covariance.subsetSeries_eq_choose_mul_normalized
    definition511Class nonroot_le]
  rw [← mul_assoc,
    definition537_inverseFactorialReal_mul_choose_nonroot
      (definition537_rootIndex_le_definition511FErrorParticleCount
        definition511Class) nonroot_le]

end Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary

/-! ## Genuine summability after grouping by class -/

namespace Definition537PhysicalEquation536IntegralReindexingBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s} {n : ℕ}

/-- The regular series of complete classwise subset aggregates is genuinely
summable, inherited from the complete integrated pair-tail series. -/
theorem regular_integratedSubsetClassSeries_summable
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    Summable fun definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
          n definition511Class,
        definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset := by
  let term : Definition537PhysicalRegularPairTailFiberIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i) → ℝ :=
    fun indexed ↦
      ∫ tail,
        definition537PhysicalRegularEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume
  have termSummable : Summable term := boundary.regular_integral_summable
  have classSummable : Summable fun definition511Class ↦
      ∑' indexed, term ⟨definition511Class, indexed⟩ :=
    termSummable.sigma
  apply classSummable.congr
  intro definition511Class
  calc
    (∑' indexed, term ⟨definition511Class, indexed⟩) =
        ∑' subset, ∑' indexed,
          term ⟨definition511Class, subset, indexed⟩ :=
      (termSummable.sigma_factor definition511Class).tsum_sigma
    _ = ∑' subset, ∑' placement, ∑' complement,
          term ⟨definition511Class, subset, placement, complement⟩ := by
      apply tsum_congr
      intro subset
      exact ((termSummable.sigma_factor definition511Class).sigma_factor
        subset).tsum_sigma
    _ = ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
          n definition511Class,
        definition537PhysicalRegularIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset := by
      rfl

/-- The corresponding actual-error classwise aggregate series is genuinely
summable. -/
theorem actualError_integratedSubsetClassSeries_summable
    (boundary : Definition537PhysicalEquation536IntegralReindexingBoundary
      data i family sources z n) :
    Summable fun definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
          n definition511Class,
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset := by
  let term : Definition537PhysicalActualErrorRetainedTailIndex
      n (i.1 + 1) s (parameters.definition57ParametersAt i) → ℝ :=
    fun indexed ↦
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume
  have termSummable : Summable term := boundary.actualError_integral_summable
  have classSummable : Summable fun definition511Class ↦
      ∑' indexed, term ⟨definition511Class, indexed⟩ :=
    termSummable.sigma
  apply classSummable.congr
  intro definition511Class
  calc
    (∑' indexed, term ⟨definition511Class, indexed⟩) =
        ∑' subset, ∑' placement,
          term ⟨definition511Class, subset, placement⟩ :=
      (termSummable.sigma_factor definition511Class).tsum_sigma
    _ = ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
          n definition511Class,
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm
          data i family sources z n definition511Class subset := by
      rfl

end Definition537PhysicalEquation536IntegralReindexingBoundary

/-! ## Explicitly supported normalized class terms -/

/-- The regular equation-(5.37) contribution of one class.  The `if` records
the required range `|M|_p-s <= n`; outside that range the contribution is
explicitly zero. -/
def definition537PhysicalRegularNormalizedIntegratedClassTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℝ :=
  if nonroot_le :
      definition537Definition511FParticleCount definition511Class - s ≤ n then
    (definition48InverseFactorialReal
        (definition537Definition511FParticleCount definition511Class - s) *
      definition48InverseFactorialReal
        (n - (definition537Definition511FParticleCount
          definition511Class - s))) *
      definition537PhysicalRegularIntegratedSubsetSourceTerm
        data i family sources z n definition511Class
          (definition537PhysicalRegularNormalizedAdmissibleTailSubset
            n definition511Class nonroot_le)
  else 0

/-- The actual-error equation-(5.37) contribution of one class, with the
same explicit support condition and uncanceled residual inverse factorial. -/
def definition537PhysicalActualErrorNormalizedIntegratedClassTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℝ :=
  if nonroot_le :
      definition537Definition511FErrorParticleCount definition511Class - s ≤ n then
    (definition48InverseFactorialReal
        (definition537Definition511FErrorParticleCount definition511Class - s) *
      definition48InverseFactorialReal
        (n - (definition537Definition511FErrorParticleCount
          definition511Class - s))) *
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm
        data i family sources z n definition511Class
          (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
            n definition511Class nonroot_le)
  else 0

/-! ## Branchwise and complete fixed-`n` equation-(5.37) -/

/-- The weighted regular integrated branch is exactly the series of
explicitly supported normalized class terms. -/
theorem definition537_inverseFactorial_mul_regularIntegratedSubsetBranch_eq_normalized
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (integrationBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (covariance :
      Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
        data i family sources z n) :
    definition48InverseFactorialReal n *
        definition537PhysicalRegularIntegratedSubsetBranch
          data i family sources z n =
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalRegularNormalizedIntegratedClassTerm
          data i family sources z n definition511Class := by
  let classTerm := fun definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
    ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalRegularIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset
  have classSummable : Summable classTerm :=
    integrationBoundary.regular_integratedSubsetClassSeries_summable
  unfold definition537PhysicalRegularIntegratedSubsetBranch
  change definition48InverseFactorialReal n *
      (∑' definition511Class, classTerm definition511Class) = _
  calc
    definition48InverseFactorialReal n *
        (∑' definition511Class, classTerm definition511Class) =
        ∑' definition511Class,
          definition48InverseFactorialReal n *
            classTerm definition511Class :=
      (classSummable.tsum_mul_left
        (definition48InverseFactorialReal n)).symm
    _ = ∑' definition511Class,
          definition537PhysicalRegularNormalizedIntegratedClassTerm
            data i family sources z n definition511Class := by
      apply tsum_congr
      intro definition511Class
      by_cases nonroot_le :
          definition537Definition511FParticleCount definition511Class - s ≤ n
      · simpa [classTerm,
          definition537PhysicalRegularNormalizedIntegratedClassTerm,
          nonroot_le] using
          covariance.inverseFactorial_mul_subsetSeries_eq_normalized
            definition511Class nonroot_le
      · have classTerm_zero : classTerm definition511Class = 0 := by
          dsimp only [classTerm]
          calc
            (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
                n definition511Class,
              definition537PhysicalRegularIntegratedSubsetSourceTerm
                data i family sources z n definition511Class subset) =
                ∑' _subset :
                    Definition537PhysicalRegularAdmissibleTailSubset
                      n definition511Class, (0 : ℝ) := by
              apply tsum_congr
              intro subset
              exact (nonroot_le
                (definition537_regularDefinition511_nonroot_le_ambientTail
                  subset)).elim
            _ = 0 := tsum_zero
        rw [classTerm_zero]
        simp [definition537PhysicalRegularNormalizedIntegratedClassTerm,
          nonroot_le]

/-- The weighted actual-error integrated branch has the analogous exact
normalized class series. -/
theorem definition537_inverseFactorial_mul_actualErrorIntegratedSubsetBranch_eq_normalized
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (integrationBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (covariance :
      Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
        data i family sources z n) :
    definition48InverseFactorialReal n *
        definition537PhysicalActualErrorIntegratedSubsetBranch
          data i family sources z n =
      ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition537PhysicalActualErrorNormalizedIntegratedClassTerm
          data i family sources z n definition511Class := by
  let classTerm := fun definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
    ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
        n definition511Class,
      definition537PhysicalActualErrorIntegratedSubsetSourceTerm
        data i family sources z n definition511Class subset
  have classSummable : Summable classTerm :=
    integrationBoundary.actualError_integratedSubsetClassSeries_summable
  unfold definition537PhysicalActualErrorIntegratedSubsetBranch
  change definition48InverseFactorialReal n *
      (∑' definition511Class, classTerm definition511Class) = _
  calc
    definition48InverseFactorialReal n *
        (∑' definition511Class, classTerm definition511Class) =
        ∑' definition511Class,
          definition48InverseFactorialReal n *
            classTerm definition511Class :=
      (classSummable.tsum_mul_left
        (definition48InverseFactorialReal n)).symm
    _ = ∑' definition511Class,
          definition537PhysicalActualErrorNormalizedIntegratedClassTerm
            data i family sources z n definition511Class := by
      apply tsum_congr
      intro definition511Class
      by_cases nonroot_le :
          definition537Definition511FErrorParticleCount definition511Class - s ≤ n
      · simpa [classTerm,
          definition537PhysicalActualErrorNormalizedIntegratedClassTerm,
          nonroot_le] using
          covariance.inverseFactorial_mul_subsetSeries_eq_normalized
            definition511Class nonroot_le
      · have classTerm_zero : classTerm definition511Class = 0 := by
          dsimp only [classTerm]
          calc
            (∑' subset : Definition537PhysicalErrorAdmissibleTailSubset
                n definition511Class,
              definition537PhysicalActualErrorIntegratedSubsetSourceTerm
                data i family sources z n definition511Class subset) =
                ∑' _subset : Definition537PhysicalErrorAdmissibleTailSubset
                    n definition511Class, (0 : ℝ) := by
              apply tsum_congr
              intro subset
              exact (nonroot_le
                (definition537_errorDefinition511_nonroot_le_ambientTail
                  subset)).elim
            _ = 0 := tsum_zero
        rw [classTerm_zero]
        simp [definition537PhysicalActualErrorNormalizedIntegratedClassTerm,
          nonroot_le]

/-- The fixed-`n` equation-(5.37) source value after conditional subset
normalization and exact factorial collapse. -/
def definition537PhysicalEquation517NormalizedIntegratedSourceCorrelationSummand
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  (∑' definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    definition537PhysicalRegularNormalizedIntegratedClassTerm
      data i family sources z n definition511Class) +
  ∑' definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    definition537PhysicalActualErrorNormalizedIntegratedClassTerm
      data i family sources z n definition511Class

/-- Exact conditional equation-(5.37) endpoint for the already integrated
fixed-`n` physical source. -/
theorem definition537PhysicalEquation517IntegratedSubsetSourceCorrelationSummand_eq_normalized
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (integrationBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (regularCovariance :
      Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
        data i family sources z n)
    (actualErrorCovariance :
      Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
        data i family sources z n) :
    definition537PhysicalEquation517IntegratedSubsetSourceCorrelationSummand
        data i family sources z n =
      definition537PhysicalEquation517NormalizedIntegratedSourceCorrelationSummand
        data i family sources z n := by
  unfold
    definition537PhysicalEquation517IntegratedSubsetSourceCorrelationSummand
  unfold
    definition537PhysicalEquation517NormalizedIntegratedSourceCorrelationSummand
  rw [mul_add]
  rw [definition537_inverseFactorial_mul_regularIntegratedSubsetBranch_eq_normalized
    data i family sources z n integrationBoundary regularCovariance]
  rw [definition537_inverseFactorial_mul_actualErrorIntegratedSubsetBranch_eq_normalized
    data i family sources z n integrationBoundary actualErrorCovariance]

/-- The genuine fixed-`n` physical source-correlation summand reaches the
conditional equation-(5.37) normal form by composing termwise integration,
exact class/subset regrouping, and the two explicit aggregate covariance
boundaries. -/
theorem definition537PhysicalEquation517SourceCorrelationSummand_eq_normalized
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (integrationBoundary :
      Definition537PhysicalEquation536IntegralReindexingBoundary
        data i family sources z n)
    (regularCovariance :
      Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary
        data i family sources z n)
    (actualErrorCovariance :
      Definition537PhysicalActualErrorIntegratedSubsetCovarianceBoundary
        data i family sources z n) :
    definition537PhysicalEquation517SourceCorrelationSummand
        data i family sources z n =
      definition537PhysicalEquation517NormalizedIntegratedSourceCorrelationSummand
        data i family sources z n := by
  rw [definition537PhysicalEquation517SourceCorrelationSummand_eq_integratedSubsets
    data i family sources z n integrationBoundary]
  exact
    definition537PhysicalEquation517IntegratedSubsetSourceCorrelationSummand_eq_normalized
      data i family sources z n integrationBoundary regularCovariance
        actualErrorCovariance

end

end Boltzmann.HardSphere
