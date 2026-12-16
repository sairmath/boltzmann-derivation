module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedSubsetFactorial
public import Boltzmann.HardSphere.Proposition512Equation538TailShift

/-!
# Support-aware class-first regular series for equation (5.38)

This module derives the class-first regular series from the
support-only realized equation-(5.37) endpoint.  The class carrier is honest:
local subset covariance and full realized-orbit data are requested only when
an admissible subset with a realized placement actually exists.  The shifted
term is zero off that source-dependent support.

The sole new global analytic hypothesis is absolute summability of this
zero-extended `(class, k)` family.  Fixed-ambient summability is derived from
the existing realized integral boundary, and ambient/class rearrangement is
transported from the shifted product family by an exact lower-bound
equivalence.

No broad integrated covariance boundary, unrealized-placement coverage,
full-flow bridge, or equation-(5.6) identification is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## The source-dependent realized class support -/

/-- The nonroot particle count `q = |M|ₚ - s` attached to a Definition-5.11
class. -/
def definition538PhysicalPaperRootRegularNonrootCount
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℕ :=
  definition537Definition511FParticleCount definition511Class - s

/-- A genuine support witness at complementary count `k`: an admissible
subset at ambient tail count `q+k`, together with a realized placement over
that subset. -/
abbrev Definition538PhysicalPaperRootRealizedRegularClassTailWitness
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) :=
  Σ subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition538PhysicalPaperRootRegularNonrootCount definition511Class + k)
      definition511Class,
    Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
      (sources
        (s + (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k)) (by omega)) subset

/-- Source-dependent support for a class/complementary-count pair.  This is
existence only; it does not assert that every static class is realized. -/
def Definition538PhysicalPaperRootRealizedRegularClassTailSupport
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) : Prop :=
  Nonempty
    (Definition538PhysicalPaperRootRealizedRegularClassTailWitness sources
      definition511Class k)

/-- The local, explicitly missing physical input at one *supported*
`(class,k)` pair.  Supplying this structure does not enlarge the realized
support: its representative is a witness in that support, aggregate
covariance compares only admissible subsets there, and the orbit boundary
explicitly certifies realized-orbit closure and faithfulness. -/
structure Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) where
  representative :
    Definition538PhysicalPaperRootRealizedRegularClassTailWitness sources
      definition511Class k
  aggregateCovariance :
    Definition537PhysicalPaperRootRealizedRegularSubsetAggregateCovarianceBoundary
      (sources
        (s + (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k)) (by omega))
      definition511Class representative.1
      (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
        data i family sources z
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)
          (penroseBlock
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k))
          (factorization
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k)))
  fullOrbit :
    Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary
      (sources
        (s + (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k)) (by omega)) representative.2

/-! ## Ambient and zero-extended shifted class terms -/

/-- The complete supported-factorized realized placement aggregate at fixed
ambient count and Definition-5.11 class, before multiplication by `1/n!`. -/
private def definition538PhysicalPaperRootRealizedRegularRawClassTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (n : ℕ)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℝ :=
  ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class,
    ∑' placement :
        Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
          (sources (s + n) (by omega)) subset,
      definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
        data i family sources z n (penroseBlock n) (factorization n)
          subset placement

/-- The fixed-ambient class term, including the grand-canonical coefficient
`1/n!`. -/
private def definition538PhysicalPaperRootRealizedRegularAmbientClassTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (n : ℕ)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℝ :=
  definition48InverseFactorialReal n *
    definition538PhysicalPaperRootRealizedRegularRawClassTerm data i family
      sources z penroseBlock factorization n definition511Class

/-- The honest class-first equation-(5.38) term.  On realized support it is
`1/k!` times the complete generally nonconstant normalized orbit average;
off support it is definitionally zero. -/
noncomputable def
    definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (orbitFamily : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
          data i family sources z penroseBlock factorization
          definition511Class k)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) : ℝ := by
  classical
  exact
    if supported :
        Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k then
      let boundary := orbitFamily definition511Class k supported
      definition48InverseFactorialReal k *
        boundary.fullOrbit.normalizedOrbitAverage
          (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
            data i family sources z
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k)
              (penroseBlock
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class + k))
              (factorization
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class + k))
              boundary.representative.1)
    else 0

/-! ## Fixed-ambient facts inherited from the realized equation-(5.37) chain -/

/-- The raw class family is summable at fixed ambient count.  This is
derived from the existing realized L1 boundary by two sigma decompositions
and the support-only factorization identity; it is not a new assumption. -/
private theorem definition538PhysicalPaperRootRealizedRegularRawClassTerm_summable
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (n : ℕ)
    (integration :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n) :
    Summable fun definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      definition538PhysicalPaperRootRealizedRegularRawClassTerm data i family
        sources z penroseBlock factorization n definition511Class := by
  let original := fun indexed :
      Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
        n (by omega) (sources (s + n) (by omega)) ↦
    ∫ tail,
      definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
        data i family sources z n indexed tail ∂volume
  have originalSummable : Summable original := integration.integral_summable
  have classSummable : Summable fun definition511Class ↦
      ∑' indexed, original ⟨definition511Class, indexed⟩ :=
    originalSummable.sigma
  apply classSummable.congr
  intro definition511Class
  have fixedClassSummable := originalSummable.sigma_factor definition511Class
  calc
    (∑' indexed, original ⟨definition511Class, indexed⟩) =
        ∑' subset, ∑' indexed,
          original ⟨definition511Class, subset, indexed⟩ :=
      fixedClassSummable.tsum_sigma
    _ = ∑' subset, ∑' placement, ∑' complement,
          original ⟨definition511Class, subset, placement, complement⟩ := by
      apply tsum_congr
      intro subset
      exact (fixedClassSummable.sigma_factor subset).tsum_sigma
    _ = definition538PhysicalPaperRootRealizedRegularRawClassTerm data i
          family sources z penroseBlock factorization n definition511Class := by
      unfold definition538PhysicalPaperRootRealizedRegularRawClassTerm
      apply tsum_congr
      intro subset
      apply tsum_congr
      intro placement
      exact
        integration.realizedComplementIntegralSeries_eq_supportedFactorizedRetainedIntegral
          definition511Class subset placement

/-- At each fixed ambient count, the broad regular source integral is the
sum of the supported-factorized ambient class terms. -/
private theorem
    definition538PhysicalPaperRoot_inverseFactorial_mul_regularSourceIntegral_eq_ambientClassSeries
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (n : ℕ)
    (integration :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n) :
    definition48InverseFactorialReal n *
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailValue
            data i family sources z n tail ∂volume =
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition538PhysicalPaperRootRealizedRegularAmbientClassTerm data i
          family sources z penroseBlock factorization n
          definition511Class := by
  rw [integration.integral_broadSourceTailValue_eq_supportedFactorizedTailFibers]
  have rawSummable :=
    definition538PhysicalPaperRootRealizedRegularRawClassTerm_summable data i
      family sources z penroseBlock factorization n integration
  change definition48InverseFactorialReal n *
      (∑' definition511Class,
        definition538PhysicalPaperRootRealizedRegularRawClassTerm data i family
          sources z penroseBlock factorization n definition511Class) = _
  exact (rawSummable.tsum_mul_left
    (definition48InverseFactorialReal n)).symm

/-! ## Support and the exact equation-(5.37) to equation-(5.38) shift -/

/-- A class term below its intrinsic lower bound `q` vanishes because the
admissible subset type is empty. -/
private theorem
    definition538PhysicalPaperRootRealizedRegularAmbientClassTerm_eq_zero_of_unsupportedPrefix
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (n : ℕ)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (unsupportedPrefix : ¬
      definition538PhysicalPaperRootRegularNonrootCount definition511Class ≤ n) :
    definition538PhysicalPaperRootRealizedRegularAmbientClassTerm data i family
      sources z penroseBlock factorization n definition511Class = 0 := by
  unfold definition538PhysicalPaperRootRealizedRegularAmbientClassTerm
    definition538PhysicalPaperRootRealizedRegularRawClassTerm
  apply mul_eq_zero_of_right
  calc
    (∑' subset, ∑' placement,
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z n (penroseBlock n) (factorization n)
            subset placement) = ∑' _subset, (0 : ℝ) := by
      apply tsum_congr
      intro subset
      exact (unsupportedPrefix
        (definition537_regularDefinition511_nonroot_le_ambientTail
          subset)).elim
    _ = 0 := tsum_zero

/-- Off the realized source support, the shifted term is exactly zero. -/
theorem
    definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm_eq_zero_of_not_support
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (orbitFamily : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
          data i family sources z penroseBlock factorization
          definition511Class k)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (notSupported :
      ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k) :
    definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
      data i family sources z penroseBlock factorization orbitFamily
      definition511Class k = 0 := by
  rw [definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm,
    dite_eq_right notSupported]

/-- On realized support, the shifted term displays exactly the two factorial
coefficients from equation (5.38), while retaining the complete generally
nonconstant full-orbit numerator required by Remark 5.13. -/
theorem
    definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm_eq_factorials_mul_permutationSum
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (orbitFamily : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
          data i family sources z penroseBlock factorization
          definition511Class k)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (supported :
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
        definition511Class k) :
    let boundary := orbitFamily definition511Class k supported
    definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
        data i family sources z penroseBlock factorization orbitFamily
        definition511Class k =
      (definition48InverseFactorialReal
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class) *
        definition48InverseFactorialReal k) *
        boundary.fullOrbit.permutationSum
          (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
            data i family sources z
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k)
              (penroseBlock
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class + k))
              (factorization
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class + k))
              boundary.representative.1) := by
  let boundary := orbitFamily definition511Class k supported
  rw [definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm,
    dite_eq_left supported]
  change definition48InverseFactorialReal k *
      boundary.fullOrbit.normalizedOrbitAverage
        (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources z
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k)
            (penroseBlock
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k))
            (factorization
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k))
            boundary.representative.1) = _
  unfold
    Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary.normalizedOrbitAverage
  dsimp [boundary]
  unfold definition538PhysicalPaperRootRegularNonrootCount
  ring

/-- The fixed-class equation-(5.37) term at `n=q+k` is exactly the honest
zero-extended equation-(5.38) term.  In the unsupported branch every
hypothetical realized placement itself creates the forbidden support
witness, so no coverage premise is used. -/
private theorem definition538PhysicalPaperRootRealizedRegularAmbientClassTerm_shifted
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (penroseBlock : ∀ n,
      Definition510Equation517PhysicalRegularRetainedClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
        Definition57LinearOperator (Definition51FullConfiguration d (s + n)))
    (factorization : ∀ n,
      Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
        data i family sources n (penroseBlock n))
    (orbitFamily : ∀ definition511Class k,
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k →
        Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
          data i family sources z penroseBlock factorization
          definition511Class k)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) :
    definition538PhysicalPaperRootRealizedRegularAmbientClassTerm data i family
        sources z penroseBlock factorization
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k)
        definition511Class =
      definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
        data i family sources z penroseBlock factorization orbitFamily
        definition511Class k := by
  by_cases supported :
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
        definition511Class k
  · let boundary := orbitFamily definition511Class k supported
    rw [definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm,
      dite_eq_left supported]
    change
      definition538PhysicalPaperRootRealizedRegularAmbientClassTerm data i family
          sources z penroseBlock factorization
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k) definition511Class =
        definition48InverseFactorialReal k *
          boundary.fullOrbit.normalizedOrbitAverage
            (definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
              data i family sources z
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class + k)
                (penroseBlock
                  (definition538PhysicalPaperRootRegularNonrootCount
                    definition511Class + k))
                (factorization
                  (definition538PhysicalPaperRootRegularNonrootCount
                    definition511Class + k))
                boundary.representative.1)
    unfold definition538PhysicalPaperRootRealizedRegularAmbientClassTerm
      definition538PhysicalPaperRootRealizedRegularRawClassTerm
    simpa only [definition538PhysicalPaperRootRegularNonrootCount,
      definition538_shifted_nonrootComplement] using
      definition537PhysicalPaperRoot_inverseFactorial_mul_supportedFactorizedSubsetSeries_eq_normalizedOrbitAverage
        data i family sources z
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k)
        (penroseBlock
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k))
        (factorization
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k))
        definition511Class boundary.representative.1
        boundary.aggregateCovariance boundary.representative.2
        boundary.fullOrbit
  · rw [
      definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm,
      dite_eq_right supported]
    unfold definition538PhysicalPaperRootRealizedRegularAmbientClassTerm
      definition538PhysicalPaperRootRealizedRegularRawClassTerm
    apply mul_eq_zero_of_right
    calc
      (∑' subset, ∑' placement,
          definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
            data i family sources z
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k)
              (penroseBlock
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class + k))
              (factorization
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class + k)) subset placement) =
          ∑' _subset, (0 : ℝ) := by
        apply tsum_congr
        intro subset
        calc
          (∑' placement,
              definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
                data i family sources z
                  (definition538PhysicalPaperRootRegularNonrootCount
                    definition511Class + k)
                  (penroseBlock
                    (definition538PhysicalPaperRootRegularNonrootCount
                      definition511Class + k))
                  (factorization
                    (definition538PhysicalPaperRootRegularNonrootCount
                      definition511Class + k)) subset placement) =
              ∑' _placement, (0 : ℝ) := by
            apply tsum_congr
            intro placement
            exact (supported ⟨⟨subset, placement⟩⟩).elim
          _ = 0 := tsum_zero
      _ = 0 := tsum_zero

/-! ## The one global class-first analytic boundary -/

/-- All physical data needed by the support-aware regular equation-(5.38)
endpoint.  The first four fields are existing support-only realized inputs;
the fifth and only new analytic field is absolute product summability of the
honest zero-extended shifted orbit term. -/
structure Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) where
  penroseBlock : ∀ n,
    Definition510Equation517PhysicalRegularRetainedClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i) →
      Definition57LinearOperator (Definition51FullConfiguration d (s + n))
  factorization : ∀ n,
    Definition537PhysicalPaperRootRealizedRegularSourceFactorizationFamilyBoundary
      data i family sources n (penroseBlock n)
  integration : ∀ n,
    Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
      data i family sources z n
  localOrbit : ∀ definition511Class k,
    Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
        definition511Class k →
      Definition538PhysicalPaperRootRealizedRegularLocalOrbitBoundary
        data i family sources z penroseBlock factorization
        definition511Class k
  shifted_product_norm_summable :
    Summable fun indexed :
        Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s × ℕ ↦
      ‖definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
        data i family sources z penroseBlock factorization localOrbit
        indexed.1 indexed.2‖

/-! ## Private summability transport -/

/-- Norm summability on a zero-extended class-first shifted family transports
to the ambient `(n,class)` family.  The proof works rowwise over the exact
lower-bounded subtype, then rebuilds the nonnegative product sum. -/
private theorem definition538PhysicalPaperRoot_ambient_norm_summable_of_shifted
    {Class : Type*}
    (lowerBound : Class → ℕ)
    (ambient : ℕ → Class → ℝ)
    (shifted : Class → ℕ → ℝ)
    (shiftedNormSummable : Summable fun indexed : Class × ℕ ↦
      ‖shifted indexed.1 indexed.2‖)
    (shifted_eq : ∀ definitionClass k,
      ambient (lowerBound definitionClass + k) definitionClass =
        shifted definitionClass k)
    (unsupported_zero : ∀ definitionClass n,
      ¬ lowerBound definitionClass ≤ n → ambient n definitionClass = 0) :
    Summable fun indexed : ℕ × Class ↦
      ‖ambient indexed.1 indexed.2‖ := by
  have shiftedRowSummable : ∀ definitionClass : Class,
      Summable fun k : ℕ ↦ ‖shifted definitionClass k‖ := fun definitionClass ↦
    shiftedNormSummable.prod_factor definitionClass
  have ambientRowSummable : ∀ definitionClass : Class,
      Summable fun n : ℕ ↦ ‖ambient n definitionClass‖ := by
    intro definitionClass
    have shiftedAmbient : Summable fun k : ℕ ↦
        ‖ambient (lowerBound definitionClass + k) definitionClass‖ :=
      (shiftedRowSummable definitionClass).congr fun k ↦ by
        rw [shifted_eq]
    have lowerBounded : Summable
        (fun n : {n : ℕ // lowerBound definitionClass ≤ n} ↦
          ‖ambient n.1 definitionClass‖) :=
      (definition538_summable_tailIndex_iff
        (lowerBound definitionClass)
        (fun n ↦ ‖ambient n definitionClass‖)).2 shiftedAmbient
    have indicatorSummable : Summable
        ({n : ℕ | lowerBound definitionClass ≤ n}.indicator
          (fun n ↦ ‖ambient n definitionClass‖)) :=
      summable_subtype_iff_indicator.mp lowerBounded
    apply indicatorSummable.congr
    intro n
    by_cases supported : lowerBound definitionClass ≤ n
    · simp [Set.indicator, supported]
    · rw [unsupported_zero definitionClass n supported]
      simp [Set.indicator, supported]
  have outerShifted : Summable fun definitionClass : Class ↦
      ∑' k : ℕ, ‖shifted definitionClass k‖ :=
    shiftedNormSummable.prod
  have outerAmbient : Summable fun definitionClass : Class ↦
      ∑' n : ℕ, ‖ambient n definitionClass‖ := by
    apply outerShifted.congr
    intro definitionClass
    have supportSubset : Function.support
        (fun n : ℕ ↦ ‖ambient n definitionClass‖) ⊆
        {n : ℕ | lowerBound definitionClass ≤ n} := by
      intro n nonzero
      by_contra unsupported
      apply nonzero
      change ‖ambient n definitionClass‖ = 0
      rw [unsupported_zero definitionClass n unsupported, norm_zero]
    symm
    calc
      (∑' n : ℕ, ‖ambient n definitionClass‖) =
          ∑' n : {n : ℕ // lowerBound definitionClass ≤ n},
            ‖ambient n.1 definitionClass‖ :=
        (tsum_subtype_eq_of_support_subset supportSubset).symm
      _ = ∑' k : ℕ,
          ‖ambient (lowerBound definitionClass + k) definitionClass‖ :=
        definition538_tsum_tailIndex (lowerBound definitionClass)
          (fun n ↦ ‖ambient n definitionClass‖)
      _ = ∑' k : ℕ, ‖shifted definitionClass k‖ := by
        apply tsum_congr
        intro k
        rw [shifted_eq]
  have classAmbient : Summable fun indexed : Class × ℕ ↦
      ‖ambient indexed.2 indexed.1‖ :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
      ⟨ambientRowSummable, outerAmbient⟩
  exact classAmbient.prod_symm

/-- The corresponding ambient-first/class-first identity. -/
private theorem
    definition538PhysicalPaperRoot_ambientFirst_eq_classFirstShifted_of_shiftedNorm
    {Class : Type*}
    (lowerBound : Class → ℕ)
    (ambient : ℕ → Class → ℝ)
    (shifted : Class → ℕ → ℝ)
    (shiftedNormSummable : Summable fun indexed : Class × ℕ ↦
      ‖shifted indexed.1 indexed.2‖)
    (shifted_eq : ∀ definitionClass k,
      ambient (lowerBound definitionClass + k) definitionClass =
        shifted definitionClass k)
    (unsupported_zero : ∀ definitionClass n,
      ¬ lowerBound definitionClass ≤ n → ambient n definitionClass = 0) :
    (∑' n : ℕ, ∑' definitionClass : Class,
        ambient n definitionClass) =
      ∑' definitionClass : Class, ∑' k : ℕ,
        shifted definitionClass k := by
  have ambientNormSummable :=
    definition538PhysicalPaperRoot_ambient_norm_summable_of_shifted
      lowerBound ambient shifted shiftedNormSummable shifted_eq
      unsupported_zero
  have ambientSummable : Summable fun indexed : ℕ × Class ↦
      ambient indexed.1 indexed.2 := ambientNormSummable.of_norm
  calc
    (∑' n : ℕ, ∑' definitionClass : Class,
        ambient n definitionClass) =
        ∑' definitionClass : Class, ∑' n : ℕ,
          ambient n definitionClass := ambientSummable.tsum_comm.symm
    _ = ∑' definitionClass : Class, ∑' k : ℕ,
        shifted definitionClass k := by
      apply tsum_congr
      intro definitionClass
      have supportSubset : Function.support
          (fun n : ℕ ↦ ambient n definitionClass) ⊆
          {n : ℕ | lowerBound definitionClass ≤ n} := by
        intro n nonzero
        by_contra unsupported
        exact nonzero (unsupported_zero definitionClass n unsupported)
      calc
        (∑' n : ℕ, ambient n definitionClass) =
            ∑' n : {n : ℕ // lowerBound definitionClass ≤ n},
              ambient n.1 definitionClass :=
          (tsum_subtype_eq_of_support_subset supportSubset).symm
        _ = ∑' k : ℕ,
            ambient (lowerBound definitionClass + k) definitionClass :=
          definition538_tsum_tailIndex (lowerBound definitionClass)
            (fun n ↦ ambient n definitionClass)
        _ = ∑' k : ℕ, shifted definitionClass k := by
          apply tsum_congr
          intro k
          exact shifted_eq definitionClass k

namespace Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s}

private theorem ambient_product_norm_summable
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    Summable fun indexed :
        ℕ × Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ‖definition538PhysicalPaperRootRealizedRegularAmbientClassTerm data i
        family sources z boundary.penroseBlock boundary.factorization
        indexed.1 indexed.2‖ := by
  apply definition538PhysicalPaperRoot_ambient_norm_summable_of_shifted
    (fun definition511Class ↦
      definition538PhysicalPaperRootRegularNonrootCount definition511Class)
    (definition538PhysicalPaperRootRealizedRegularAmbientClassTerm data i
      family sources z boundary.penroseBlock boundary.factorization)
    (definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
      data i family sources z boundary.penroseBlock boundary.factorization
      boundary.localOrbit)
    boundary.shifted_product_norm_summable
  · intro definition511Class k
    exact
      definition538PhysicalPaperRootRealizedRegularAmbientClassTerm_shifted
        data i family sources z boundary.penroseBlock boundary.factorization
        boundary.localOrbit definition511Class k
  · intro definition511Class n unsupported
    exact
      definition538PhysicalPaperRootRealizedRegularAmbientClassTerm_eq_zero_of_unsupportedPrefix
        data i family sources z boundary.penroseBlock boundary.factorization n
        definition511Class unsupported

private theorem fixedClass_shiftedOrbit_summable
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    Summable fun k : ℕ ↦
      definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
        data i family sources z boundary.penroseBlock boundary.factorization
        boundary.localOrbit definition511Class k :=
  (boundary.shifted_product_norm_summable.prod_factor
    definition511Class).of_norm

private theorem classFirst_shiftedOrbit_summable
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    Summable fun definition511Class : Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
      ∑' k : ℕ,
        definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
          data i family sources z boundary.penroseBlock boundary.factorization
          boundary.localOrbit definition511Class k :=
  boundary.shifted_product_norm_summable.of_norm.prod

/-! ## Final support-aware regular equation-(5.38) endpoints -/

/-- The full grand-canonical regular source series is summable.  This is
derived from the sole shifted product-norm field and the fixed-ambient
realized L1/factorization identities. -/
theorem fixedSourceSeries_summable
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    Summable fun n : ℕ ↦
      definition48InverseFactorialReal n *
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailValue
            data i family sources z n tail ∂volume := by
  have ambientProductSummable : Summable fun indexed :
      ℕ × Definition511F
        (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
    definition538PhysicalPaperRootRealizedRegularAmbientClassTerm data i
      family sources z boundary.penroseBlock boundary.factorization
      indexed.1 indexed.2 :=
    boundary.ambient_product_norm_summable.of_norm
  have ambientFirstSummable := ambientProductSummable.prod
  apply ambientFirstSummable.congr
  intro n
  exact
    (definition538PhysicalPaperRoot_inverseFactorial_mul_regularSourceIntegral_eq_ambientClassSeries
      data i family sources z boundary.penroseBlock boundary.factorization n
      (boundary.integration n)).symm

/-- Support-aware class-first equation (5.38), regular branch.  The left is
the integrated broad regular source series.  The right ranges over every
static Definition-5.11 class but is zero off the source-dependent realized
support; on support each summand is `1/k!` times the complete `1/q!`
nonconstant realized permutation-orbit average. -/
theorem eq_classFirstShiftedOrbit
    (boundary :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources z) :
    (∑' n : ℕ,
      definition48InverseFactorialReal n *
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailValue
            data i family sources z n tail ∂volume) =
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' k : ℕ,
          definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
            data i family sources z boundary.penroseBlock boundary.factorization
            boundary.localOrbit definition511Class k := by
  calc
    (∑' n : ℕ,
      definition48InverseFactorialReal n *
        ∫ tail,
          definition537PhysicalRegularEquation517SourceTailValue
            data i family sources z n tail ∂volume) =
        ∑' n : ℕ,
          ∑' definition511Class : Definition511F
              (parameters.definition57ParametersAt i) (i.1 + 1) s,
            definition538PhysicalPaperRootRealizedRegularAmbientClassTerm
              data i family sources z boundary.penroseBlock
              boundary.factorization n definition511Class := by
      apply tsum_congr
      intro n
      exact
        definition538PhysicalPaperRoot_inverseFactorial_mul_regularSourceIntegral_eq_ambientClassSeries
          data i family sources z boundary.penroseBlock boundary.factorization
          n (boundary.integration n)
    _ = ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' k : ℕ,
          definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
            data i family sources z boundary.penroseBlock boundary.factorization
            boundary.localOrbit definition511Class k := by
      apply
        definition538PhysicalPaperRoot_ambientFirst_eq_classFirstShifted_of_shiftedNorm
          (fun definition511Class ↦
            definition538PhysicalPaperRootRegularNonrootCount
              definition511Class)
          (definition538PhysicalPaperRootRealizedRegularAmbientClassTerm data i
            family sources z boundary.penroseBlock boundary.factorization)
          (definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
            data i family sources z boundary.penroseBlock boundary.factorization
            boundary.localOrbit)
          boundary.shifted_product_norm_summable
      · intro definition511Class k
        exact
          definition538PhysicalPaperRootRealizedRegularAmbientClassTerm_shifted
            data i family sources z boundary.penroseBlock
            boundary.factorization boundary.localOrbit definition511Class k
      · intro definition511Class n unsupported
        exact
          definition538PhysicalPaperRootRealizedRegularAmbientClassTerm_eq_zero_of_unsupportedPrefix
            data i family sources z boundary.penroseBlock
            boundary.factorization n definition511Class unsupported

end Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary

end

end Boltzmann.HardSphere
