module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootRealizedRegularClassFirst
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalTailOrbitPostL1Bridge

/-!
# Support-aware paper-root regular bridge to equation (5.39)

This module continues the realized paper-root equation-(5.38)
endpoint without converting it back to the older broad placement boundary.
On realized support it asks for an explicit physically aligned equivalence
between the complete realized placement orbit and the complete
nonroot-permutation orbit of the chosen normalized Definition-5.11
representative.  Their exact common factorial cardinality also supplies a
generic equivalence, but that arbitrary choice does not replace the aligned
choice because the Remark-5.13 orbit need not be constant.  The corresponding
full-tail/nonroot physical equality is stated permutation by permutation.
Off realized support the target `k`-term is explicitly zero.

The post-`L1` step retains the permutationwise integral--`tsum` and Penrose
`tsum` compatibilities.  Its sole outer target hypothesis is summability of
the flattened Remark-5.13 orbit.  In particular, no orbit constancy,
unrealized-placement coverage, full-flow identification, or equation-(5.6)
bridge is introduced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Exact permutation-carrier transport -/

namespace Definition537PhysicalRegularTailPlacementAnchor

/-- A regular placement anchor and the chosen normalized representative of
its Definition-5.11 class have equivalent nonroot-permutation carriers.

Both finite carriers have the paper cardinality
`(|M|_p-s)!`.  This chosen finite equivalence is only an orbit reindexing;
the separate termwise physical equality below remains responsible for
aligning its permutation images with the corresponding integrals. -/
noncomputable def permutationEquivChosenNormalizedRepresentative
    {s : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {n : ℕ}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    NonrootLinePermutation anchor.representative.1 ≃
      NonrootLinePermutation
        (definition511FRemark513ChosenNormalizedRepresentative
          parameters ell s definition511Class).1 := by
  apply Fintype.equivOfCardEq
  rw [anchor.permutation_card_eq_definition511Factorial,
    NonrootLinePermutation.card,
    nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
      (definition511FRemark513ChosenNormalizedRepresentative
        parameters ell s definition511Class).1 s
      (definition57ExactF_rootLabelSet_eq_Icc parameters ell s
        (definition511FRemark513ChosenNormalizedRepresentative
          parameters ell s definition511Class))]
  congr 1
  rw [← definition537Definition511FParticleCount_mk
    (definition511FRemark513ChosenNormalizedRepresentative
      parameters ell s definition511Class)]
  simp

end Definition537PhysicalRegularTailPlacementAnchor

/-! ## The zero-based target `k`-term -/

/-- The complete target contribution at one Definition-5.11 class and one
complementary count `k`.  Every nonroot permutation occurs separately.  The
outer `1/q!`, root rescaling, and the factorial already contained in the
post-`L1` tail summand are kept in the paper order. -/
noncomputable def
    definition539PhysicalPaperRootRealizedRegularTargetKTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (z : PaperConfiguration d s)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) : ℝ :=
  ∑ permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1,
    definition48InverseFactorialReal
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class) *
      (parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class,
          definition539RegularPostL1OrbitTailSummand data i penrose
            definition511Class z permutation k nonroot ∂volume)

/-! ## Exact physical boundary -/

/-- The precise remaining data between the realized paper-root equation
(5.38) endpoint and the regular post-`L1` orbit in equation (5.39).

The first two fields exist only on genuine realized support.  The target
zero field handles the complementary case without asserting static-class
coverage.  The final three fields are the exact post-`L1` analytic inputs.
-/
structure Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)) where
  classFirst :
    Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z)
  /-- On realized support, choose the source-to-target permutation
  equivalence aligned with the termwise physical equality below.

  The cardinality helper above proves that this equivalence type is
  inhabited, but does not determine the physically aligned choice because
  the target orbit may be nonconstant. -/
  realizedOrbitEquivChosenNormalizedPermutation :
    ∀ definition511Class k
      (supported :
        Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k),
      NonrootLinePermutation
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            ((classFirst.localOrbit definition511Class k supported)
              |>.representative.2)).representative.1 ≃
        NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1
  /-- For every supported orbit member, its factorized full-tail integral is
  the unweighted nonroot physical integral on the corresponding chosen
  normalized permutation representative. -/
  supportedPlacementFullTail_eq_nonrootPhysical :
    ∀ definition511Class k
      (supported :
        Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
          definition511Class k)
      (sourcePermutation : NonrootLinePermutation
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)).representative.1),
      definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
          data i family sources (paperConfigurationToConfiguration z)
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k)
          (classFirst.penroseBlock
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k))
          (classFirst.factorization
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k))
          (classFirst.localOrbit definition511Class k supported
            |>.representative.1)
          ((classFirst.localOrbit definition511Class k supported
            |>.fullOrbit).permutationToRealizedPlacement sourcePermutation) =
        ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class,
          definition539RegularPostL1OrbitUnweightedTailValue data i penrose
            definition511Class z
            (realizedOrbitEquivChosenNormalizedPermutation
              definition511Class k supported sourcePermutation)
            k nonroot ∂volume
  /-- The target `k`-term vanishes whenever this source family has no
  realized placement witness.  This direction is explicit and is never
  inferred from cancellation of a source or target sum. -/
  targetK_eq_zero_of_not_realizedSupport :
    ∀ definition511Class k,
      ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport
          sources definition511Class k →
        definition539PhysicalPaperRootRealizedRegularTargetKTerm data
          i penrose z definition511Class k = 0
  /-- The factorial tail series equals the post-`L1` Penrose integrand,
  separately for every target permutation. -/
  penrose_tsum : ∀ definition511Class,
    Definition539RegularPostL1OrbitPenroseTsumCompatibility data realBoundary
      i penrose definition511Class z
  /-- Every target permutation series may be interchanged with its nonroot
  integral. -/
  integralTsumBoundary : ∀ definition511Class permutation,
    Definition538IntegralTsumBoundary volume
      (fun k
        (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class) ↦
        definition539RegularPostL1OrbitTailSummand data i penrose
          definition511Class z permutation k nonroot)
  /-- Genuine summability of the single flattened target orbit. -/
  flattenedTargetOrbit_summable : Summable
    (definition539RegularPostL1OrbitTerm data realBoundary i penrose z)

namespace
  Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : PaperConfiguration d s}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}

/-! ## Elementary finite-orbit and integral identities -/

private theorem integral_tailSummand_eq_inverseFactorial_mul_unweighted
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) :
    (∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
        (d := d) i definition511Class,
      definition539RegularPostL1OrbitTailSummand data i penrose
        definition511Class z permutation k nonroot ∂volume) =
      definition48InverseFactorialReal k *
        ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class,
          definition539RegularPostL1OrbitUnweightedTailValue data i penrose
            definition511Class z permutation k nonroot ∂volume := by
  calc
    _ = ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class,
        definition48InverseFactorialReal k *
          definition539RegularPostL1OrbitUnweightedTailValue data i penrose
            definition511Class z permutation k nonroot ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun nonroot ↦
        definition539RegularPostL1OrbitTailSummand_eq_inverseFactorial_mul
          data i penrose definition511Class z permutation k nonroot
    _ = _ := integral_const_mul _ _

private theorem summable_finset_sum
    {I K : Type*}
    (term : I → K → ℝ)
    (summable : ∀ index, Summable (term index))
    (indices : Finset I) :
    Summable (fun k ↦ ∑ index ∈ indices, term index k) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert index indices not_mem inductionHypothesis =>
      simpa [Finset.sum_insert not_mem] using
        (summable index).add inductionHypothesis

private theorem tsum_fintype_sum_eq_sum_tsum
    {I K : Type*} [Fintype I]
    (term : I → K → ℝ)
    (summable : ∀ index, Summable (term index)) :
    (∑' k, ∑ index, term index k) =
      ∑ index, ∑' k, term index k := by
  classical
  have exchange : ∀ indices : Finset I,
      (∑' k, ∑ index ∈ indices, term index k) =
        ∑ index ∈ indices, ∑' k, term index k := by
    intro indices
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert index indices not_mem inductionHypothesis =>
        calc
          (∑' k, ∑ item ∈ insert index indices, term item k) =
              ∑' k, (term index k +
                ∑ item ∈ indices, term item k) := by
            apply tsum_congr
            intro k
            rw [Finset.sum_insert not_mem]
          _ = (∑' k, term index k) +
              ∑' k, ∑ item ∈ indices, term item k :=
            (summable index).tsum_add
              (summable_finset_sum term summable indices)
          _ = ∑ item ∈ insert index indices, ∑' k, term item k := by
            rw [inductionHypothesis, Finset.sum_insert not_mem]
  simpa using exchange Finset.univ

/-! ## Fixed support-aware `k` identity -/

/-- The zero-extended source orbit term and the zero-extended target
permutation term agree at every `(class,k)`.  The proof uses the physically
aligned orbit equivalence on support and the explicit target-zero field off
support.
-/
theorem rootRescaling_mul_shiftedOrbitTerm_eq_targetKTerm
    (boundary :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) :
    parameters.epsilon ^ (s * (d - 1)) *
        definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
          data i family sources (paperConfigurationToConfiguration z)
          boundary.classFirst.penroseBlock
          boundary.classFirst.factorization boundary.classFirst.localOrbit
          definition511Class k =
      definition539PhysicalPaperRootRealizedRegularTargetKTerm data
        i penrose z definition511Class k := by
  classical
  by_cases supported :
      Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
        definition511Class k
  · let localBoundary :=
      boundary.classFirst.localOrbit definition511Class k supported
    let orbitEquiv :=
      boundary.realizedOrbitEquivChosenNormalizedPermutation
        definition511Class k supported
    let sourceTerm := fun placement ↦
      definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
        data i family sources (paperConfigurationToConfiguration z)
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class + k)
        (boundary.classFirst.penroseBlock
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k))
        (boundary.classFirst.factorization
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class + k))
        localBoundary.representative.1 placement
    let targetIntegral := fun permutation ↦
      ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
          (d := d) i definition511Class,
        definition539RegularPostL1OrbitUnweightedTailValue data i penrose
          definition511Class z permutation k nonroot ∂volume
    have orbitSum_eq_targetIntegralSum :
        localBoundary.fullOrbit.permutationSum sourceTerm =
          ∑ permutation, targetIntegral permutation := by
      unfold Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary.permutationSum
      calc
        (∑ sourcePermutation,
            sourceTerm
              (localBoundary.fullOrbit.permutationToRealizedPlacement
                sourcePermutation)) =
            ∑ sourcePermutation,
              targetIntegral (orbitEquiv sourcePermutation) := by
          apply Finset.sum_congr rfl
          intro sourcePermutation _
          exact boundary.supportedPlacementFullTail_eq_nonrootPhysical
            definition511Class k supported sourcePermutation
        _ = ∑ permutation, targetIntegral permutation := by
          exact Equiv.sum_comp orbitEquiv targetIntegral
    rw [
      definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm,
      dite_eq_left supported]
    dsimp only
    unfold
      Definition537PhysicalPaperRootRealizedRegularPlacementOrbitBoundary.normalizedOrbitAverage
    rw [orbitSum_eq_targetIntegralSum]
    unfold definition539PhysicalPaperRootRealizedRegularTargetKTerm
    calc
      parameters.epsilon ^ (s * (d - 1)) *
          (definition48InverseFactorialReal k *
            (definition48InverseFactorialReal
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class) *
              ∑ permutation, targetIntegral permutation)) =
          (parameters.epsilon ^ (s * (d - 1)) *
            definition48InverseFactorialReal k *
            definition48InverseFactorialReal
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class)) *
              ∑ permutation, targetIntegral permutation := by
        ring
      _ = ∑ permutation,
          (parameters.epsilon ^ (s * (d - 1)) *
            definition48InverseFactorialReal k *
            definition48InverseFactorialReal
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class)) * targetIntegral permutation := by
        rw [Finset.mul_sum]
      _ =
          ∑ permutation,
            definition48InverseFactorialReal
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class) *
              (parameters.epsilon ^ (s * (d - 1)) *
                (definition48InverseFactorialReal k *
                  targetIntegral permutation)) := by
        apply Finset.sum_congr rfl
        intro permutation _
        ring
      _ = ∑ permutation,
            definition48InverseFactorialReal
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class) *
              (parameters.epsilon ^ (s * (d - 1)) *
                ∫ nonroot :
                    Definition539RegularPostL1OrbitNonrootConfiguration
                      (d := d) i definition511Class,
                  definition539RegularPostL1OrbitTailSummand data i penrose
                    definition511Class z permutation k nonroot ∂volume) := by
        apply Finset.sum_congr rfl
        intro permutation _
        rw [integral_tailSummand_eq_inverseFactorial_mul_unweighted]
  · rw [
      definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm,
      dite_eq_right supported,
      boundary.targetK_eq_zero_of_not_realizedSupport definition511Class k
        supported,
      mul_zero]

/-! ## Pure target post-`L1` endpoint -/

private theorem particleCount_eq_quotientOutParticleCount
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    definition538PhysicalPaperRootRegularNonrootCount definition511Class =
      (Quotient.out definition511Class).1.data.incidence.particleLineNumber -
        s := by
  unfold definition538PhysicalPaperRootRegularNonrootCount
  congr 1
  rw [← definition537Definition511FParticleCount_mk
    (Quotient.out definition511Class)]
  exact congrArg definition537Definition511FParticleCount
    (Quotient.out_eq definition511Class).symm

/-- One target permutation tail series is precisely its equation-(5.39)
post-`L1` orbit term. -/
theorem targetPermutationSeries_eq_postL1OrbitTerm
    (boundary :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    (∑' k : ℕ,
      definition48InverseFactorialReal
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            definition539RegularPostL1OrbitTailSummand data i penrose
              definition511Class z permutation k nonroot ∂volume)) =
      definition539RegularPostL1OrbitTerm data realBoundary i penrose z
        ⟨definition511Class, permutation⟩ := by
  let integralTerm := fun k : ℕ ↦
    ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
        (d := d) i definition511Class,
      definition539RegularPostL1OrbitTailSummand data i penrose
        definition511Class z permutation k nonroot ∂volume
  have integralSummable : Summable integralTerm :=
    (boundary.integralTsumBoundary
      definition511Class permutation).summable_integral
  calc
    (∑' k : ℕ,
        definition48InverseFactorialReal
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class) *
          (parameters.epsilon ^ (s * (d - 1)) * integralTerm k)) =
        definition48InverseFactorialReal
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class) *
          (parameters.epsilon ^ (s * (d - 1)) * ∑' k, integralTerm k) := by
      calc
        _ = ∑' k,
            (definition48InverseFactorialReal
                (definition538PhysicalPaperRootRegularNonrootCount
                  definition511Class) *
              parameters.epsilon ^ (s * (d - 1))) * integralTerm k := by
          apply tsum_congr
          intro k
          ring
        _ = (definition48InverseFactorialReal
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class) *
            parameters.epsilon ^ (s * (d - 1))) *
              ∑' k, integralTerm k :=
          integralSummable.tsum_mul_left _
        _ = _ := by ring
    _ = definition48InverseFactorialReal
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            ∑' k,
              definition539RegularPostL1OrbitTailSummand data i penrose
                definition511Class z permutation k nonroot ∂volume) := by
      rw [← (boundary.integralTsumBoundary definition511Class permutation
        |>.integral_tsum_eq_tsum_integral)]
    _ = definition48InverseFactorialReal
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            definition539RegularPostL1OrbitIntegrand data realBoundary i
              penrose definition511Class z permutation nonroot ∂volume) := by
      congr 2
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun nonroot ↦
        boundary.penrose_tsum definition511Class permutation nonroot
    _ = _ := by
      unfold definition539RegularPostL1OrbitTerm
      unfold definition539RegularPostL1OrbitIntegrand
      rw [particleCount_eq_quotientOutParticleCount]
      rfl

/-! ## Classwise and flattened endpoints -/

/-- At one class, the support-aware source `k`-series is exactly the complete
finite Remark-5.13 permutation fiber. -/
theorem classwiseShiftedOrbitSeries_eq_postL1OrbitFiber
    (boundary :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k : ℕ,
          definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
            data i family sources (paperConfigurationToConfiguration z)
            boundary.classFirst.penroseBlock
            boundary.classFirst.factorization boundary.classFirst.localOrbit
            definition511Class k =
      ∑ permutation : NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          ⟨definition511Class, permutation⟩ := by
  let sourceTerm := fun k : ℕ ↦
    definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
      data i family sources (paperConfigurationToConfiguration z)
      boundary.classFirst.penroseBlock boundary.classFirst.factorization
      boundary.classFirst.localOrbit definition511Class k
  let targetPermutationTerm := fun
      (permutation : NonrootLinePermutation
        (definition511FRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1)
      (k : ℕ) ↦
    definition48InverseFactorialReal
        (definition538PhysicalPaperRootRegularNonrootCount
          definition511Class) *
      (parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class,
          definition539RegularPostL1OrbitTailSummand data i penrose
            definition511Class z permutation k nonroot ∂volume)
  have sourceSummable : Summable sourceTerm :=
    (boundary.classFirst.shifted_product_norm_summable.prod_factor
      definition511Class).of_norm
  have targetPermutationSummable : ∀ permutation,
      Summable (targetPermutationTerm permutation) := by
    intro permutation
    have integralSummable :=
      (boundary.integralTsumBoundary definition511Class permutation
        |>.summable_integral)
    exact (integralSummable.mul_left
      (parameters.epsilon ^ (s * (d - 1)))).mul_left
        (definition48InverseFactorialReal
          (definition538PhysicalPaperRootRegularNonrootCount
            definition511Class))
  calc
    parameters.epsilon ^ (s * (d - 1)) * ∑' k, sourceTerm k =
        ∑' k, parameters.epsilon ^ (s * (d - 1)) * sourceTerm k :=
      (sourceSummable.tsum_mul_left
        (parameters.epsilon ^ (s * (d - 1)))).symm
    _ = ∑' k,
          definition539PhysicalPaperRootRealizedRegularTargetKTerm data
            i penrose z definition511Class k := by
      apply tsum_congr
      intro k
      exact boundary.rootRescaling_mul_shiftedOrbitTerm_eq_targetKTerm
        definition511Class k
    _ = ∑' k, ∑ permutation, targetPermutationTerm permutation k := by
      rfl
    _ = ∑ permutation, ∑' k, targetPermutationTerm permutation k :=
      tsum_fintype_sum_eq_sum_tsum targetPermutationTerm
        targetPermutationSummable
    _ = _ := by
      apply Finset.sum_congr rfl
      intro permutation _
      exact boundary.targetPermutationSeries_eq_postL1OrbitTerm
        definition511Class permutation

/-- The paper-root class-first regular source is exactly the flattened
regular post-`L1` orbit of equation (5.39). -/
theorem classFirstShifted_eq_flattenedPostL1Orbit
    (boundary :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose) :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' definition511Class : Definition511F
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
              data i family sources (paperConfigurationToConfiguration z)
              boundary.classFirst.penroseBlock
              boundary.classFirst.factorization boundary.classFirst.localOrbit
              definition511Class k) =
      ∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          index := by
  let classTerm := fun definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
    ∑' k : ℕ,
      definition538PhysicalPaperRootRealizedRegularZeroExtendedShiftedOrbitTerm
        data i family sources (paperConfigurationToConfiguration z)
        boundary.classFirst.penroseBlock boundary.classFirst.factorization
        boundary.classFirst.localOrbit definition511Class k
  have classTermSummable : Summable classTerm :=
    boundary.classFirst.shifted_product_norm_summable.of_norm.prod
  calc
    parameters.epsilon ^ (s * (d - 1)) *
          ∑' definition511Class, classTerm definition511Class =
        ∑' definition511Class,
          parameters.epsilon ^ (s * (d - 1)) *
            classTerm definition511Class :=
      (classTermSummable.tsum_mul_left
        (parameters.epsilon ^ (s * (d - 1)))).symm
    _ = ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑ permutation : NonrootLinePermutation
            (definition511FRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1,
          definition539RegularPostL1OrbitTerm data realBoundary i penrose z
            ⟨definition511Class, permutation⟩ := by
      apply tsum_congr
      intro definition511Class
      exact boundary.classwiseShiftedOrbitSeries_eq_postL1OrbitFiber
        definition511Class
    _ = ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' permutation : NonrootLinePermutation
            (definition511FRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1,
          definition539RegularPostL1OrbitTerm data realBoundary i penrose z
            ⟨definition511Class, permutation⟩ := by
      apply tsum_congr
      intro definition511Class
      rw [tsum_fintype]
    _ = _ := boundary.flattenedTargetOrbit_summable.tsum_sigma.symm

/-- Strongest regular paper-root equation-(5.39) source endpoint: the
original ambient grand-canonical regular source series, with its unique root
rescaling factor, equals the flattened post-`L1` Remark-5.13 orbit. -/
theorem regularSourceSeries_eq_flattenedPostL1Orbit
    (boundary :
      Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
        realBoundary i family sources z penrose) :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' n : ℕ,
          definition48InverseFactorialReal n *
            ∫ tail,
              definition537PhysicalRegularEquation517SourceTailValue data i
                family sources (paperConfigurationToConfiguration z) n tail
              ∂volume) =
      ∑' index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition539RegularPostL1OrbitTerm data realBoundary i penrose z
          index := by
  rw [boundary.classFirst.eq_classFirstShiftedOrbit]
  exact boundary.classFirstShifted_eq_flattenedPostL1Orbit

end
  Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

end

end Boltzmann.HardSphere
