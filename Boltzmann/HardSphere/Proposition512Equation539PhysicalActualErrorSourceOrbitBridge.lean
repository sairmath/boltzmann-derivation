module

public import Boltzmann.HardSphere.Proposition512Equation533PhysicalActualErrorOrbitAssembly
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalBridge

/-!
# Actual equation-(5.17) source endpoint on one equation-(5.39) orbit fiber

For a physically supported Definition-5.11 error class, the preceding
fixed-`k` bridge identifies the normalized concrete source term with the
complete nonroot-permutation orbit of integrated actual tail marginals.  The
existing source-derived post-`L1` boundary supplies genuine summability of
each permutationwise `k`-series and identifies its root-rescaled sum with the
actual associated-integral raw term.

This file combines those statements.  Unsupported error classes are handled
separately: their strict physical source placement fibers are empty, while
the post-`L1` output is zero by its explicit support extension.  Consequently
no placement anchor or covariance data are required outside physical support.

The result concerns the actual equation-(5.17) `O1` error.  It neither uses
nor identifies that error with the signed exact-error Penrose auxiliary or
the unsigned equation-(5.32) upper term.  The upper term remains only the
separate domination mechanism used to prove summability.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Source data over one fixed actual-error class -/

/-- The source-specific physical data needed for one Definition-5.11 error
class.  A placement bridge is required only when the quotient class has the
representative-independent no-link support of the actual equation-(5.17)
branch. -/
structure Definition539PhysicalActualErrorSourceOrbitBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth)
    (assembly :
      Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : Type where
  /-- The global equation-(5.37)--(5.38) source normalization and
  reindexing boundary. -/
  reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
    data i family sources (paperConfigurationToConfiguration z)
  /-- Placement covariance and full-tail-to-tail-marginal transport at every
  supported shifted index. -/
  placementBridge : ∀
      (support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class)
      (k : ℕ),
    Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
      data i family sources
        (definition512Equation533PhysicalActualErrorSectorFamily assembly)
        z definition511Class support k

namespace Definition539PhysicalActualErrorSourceOrbitBridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
  {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
  {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
  {realBoundary : Definition48Equation535RealCorrelationBoundary data}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}
  {assembly :
    Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations}
  {z : PaperConfiguration d s}
  {definition511Class : Definition511FError
    (parameters.definition57ParametersAt i) (i.1 + 1) s}

/-! ## One supported physical orbit term -/

/-- On a supported class, one source-derived physical actual-error orbit
term is exactly the surviving inverse factorial times the root-rescaled
series of integrated actual factorial tail marginals. -/
theorem physicalActualErrorOrbit_eq_rootRescaledTailMarginalSeries
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    definition512Equation533PhysicalActualErrorOrbit decomposition analytic
        compatibility realBoundary i family sources unsignedBlocks
          realizations assembly z ⟨definition511Class, permutation⟩ =
      definition48InverseFactorialReal
          (definition537Definition511FErrorParticleCount
            definition511Class - s) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∑' k : ℕ,
            ∫ nonroot : MoleculeNonrootConfiguration d
                (definition538Equation517ActualErrorOrbitExactRepresentative
                  ⟨definition511Class, permutation⟩).1.data,
              definition538Equation517ActualErrorFactorialTailNonrootTerm
                (definition512Equation533PhysicalActualErrorSectorFamily
                  assembly)
                (definition538Equation517ActualErrorOrbitExactRepresentative
                  ⟨definition511Class, permutation⟩)
                (definition538PhysicalActualErrorOrbitRepresentativeSupport
                  definition511Class support permutation)
                (definition538PhysicalActualErrorOrbitRootConfiguration z
                  definition511Class permutation)
                k nonroot ∂volume) := by
  let sectors :=
    definition512Equation533PhysicalActualErrorSectorFamily assembly
  let postL1 := definition512Equation533PhysicalActualErrorPostL1Boundary
    decomposition analytic compatibility realBoundary i family sources
      unsignedBlocks realizations assembly
  let index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative index
  let representativeSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class support permutation
  have rawTerm :=
    postL1.postL1ActualRawTerm_eq_rootRescaling_mul_tsum_integral
      representative representativeSupport.1 representativeSupport.2 z
  have quotientOutParticleCount :
      (Quotient.out definition511Class).1.data.incidence.particleLineNumber =
        definition537Definition511FErrorParticleCount definition511Class := by
    calc
      (Quotient.out definition511Class).1.data.incidence.particleLineNumber =
          definition537Definition511FErrorParticleCount
            (definition511FErrorClass
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              (Quotient.out definition511Class)) := by
        rw [definition537Definition511FErrorParticleCount_mk]
      _ = definition537Definition511FErrorParticleCount
          definition511Class := by
        exact congrArg
          (fun definition511Class : Definition511FError
              (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
            definition537Definition511FErrorParticleCount definition511Class)
          (Quotient.out_eq definition511Class)
  unfold definition512Equation533PhysicalActualErrorOrbit
  unfold definition512Equation533PostL1ActualErrorOrbit
  unfold definition511FErrorRemark513OrbitTerm
  change
    definition57ExactFErrorRemark513ExtendedPointwiseTerm
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        (definition57ExactFErrorEquation533PostL1ActualRawTerm
          (parameters.definition57ParametersAt i) s realizations
          (definition538Equation517PostL1ActualOutput sectors)
          postL1.postL1ActualOutput_integrableFamily)
        representative.1 z /
        (Nat.factorial
          ((Quotient.out definition511Class).1.data.incidence.particleLineNumber - s) :
          ℝ) = _
  rw [definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe]
  rw [rawTerm, quotientOutParticleCount,
    definition48InverseFactorialReal_eq]
  dsimp only [representative, index, sectors,
    definition538PhysicalActualErrorOrbitRootConfiguration]
  ring

/-! ## Exact fixed-class endpoint -/

/-- The complete shifted actual source series of one Definition-5.11 error
class is exactly its finite physical actual-error orbit fiber.

For supported classes the proof exchanges the finite permutation sum with
the genuinely summable `k`-series.  For unsupported classes both sides are
proved zero from their separate source and output support theorems. -/
theorem shiftedSourceSeries_eq_physicalActualErrorOrbitFiber
    (bridge : Definition539PhysicalActualErrorSourceOrbitBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z definition511Class) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k : ℕ,
          definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources (paperConfigurationToConfiguration z)
              definition511Class k =
      ∑ permutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition512Equation533PhysicalActualErrorOrbit decomposition analytic
          compatibility realBoundary i family sources unsignedBlocks
            realizations assembly z ⟨definition511Class, permutation⟩ := by
  classical
  by_cases support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class
  · let sectors :=
      definition512Equation533PhysicalActualErrorSectorFamily assembly
    let postL1 := definition512Equation533PhysicalActualErrorPostL1Boundary
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly
    let qFactor := definition48InverseFactorialReal
      (definition537Definition511FErrorParticleCount definition511Class - s)
    let rootFactor := parameters.epsilon ^ (s * (d - 1))
    let tailIntegral := fun
        (permutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1)
        (k : ℕ) ↦
      ∫ nonroot : MoleculeNonrootConfiguration d
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩).1.data,
        definition538Equation517ActualErrorFactorialTailNonrootTerm sectors
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support permutation)
          (definition538PhysicalActualErrorOrbitRootConfiguration z
            definition511Class permutation)
          k nonroot ∂volume
    have tailIntegral_summable : ∀ permutation,
        Summable (tailIntegral permutation) := by
      intro permutation
      exact
        (postL1.nonroot_integral_tsum
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support permutation)
          (definition538PhysicalActualErrorOrbitRootConfiguration z
            definition511Class permutation)).summable_integral
    have weightedTailIntegral_summable : ∀ permutation,
        Summable (fun k ↦ qFactor * tailIntegral permutation k) :=
      fun permutation ↦ (tailIntegral_summable permutation).mul_left qFactor
    calc
      parameters.epsilon ^ (s * (d - 1)) *
            ∑' k : ℕ,
              definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k =
          rootFactor *
            ∑' k : ℕ, ∑ permutation,
              qFactor * tailIntegral permutation k := by
        dsimp only [rootFactor, qFactor, tailIntegral]
        congr 1
        apply tsum_congr
        intro k
        exact (bridge.placementBridge support k).shiftedSourceTerm_eq_actualTailMarginalOrbit
      _ = rootFactor *
            ∑ permutation, ∑' k : ℕ,
              qFactor * tailIntegral permutation k := by
        rw [Summable.tsum_finsetSum
          (s := Finset.univ)
          (fun permutation _ ↦ weightedTailIntegral_summable permutation)]
      _ = ∑ permutation,
            qFactor * (rootFactor * ∑' k : ℕ,
              tailIntegral permutation k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro permutation _
        rw [(tailIntegral_summable permutation).tsum_mul_left qFactor]
        ring
      _ = ∑ permutation,
          definition512Equation533PhysicalActualErrorOrbit decomposition
            analytic compatibility realBoundary i family sources
              unsignedBlocks realizations assembly z
                ⟨definition511Class, permutation⟩ := by
        apply Finset.sum_congr rfl
        intro permutation _
        dsimp only [qFactor, rootFactor, tailIntegral]
        exact
          (physicalActualErrorOrbit_eq_rootRescaledTailMarginalSeries
            (data := data) (decomposition := decomposition)
            (analytic := analytic) (compatibility := compatibility)
            (realBoundary := realBoundary) (i := i) (family := family)
            (sources := sources) (unsignedBlocks := unsignedBlocks)
            (realizations := realizations) (assembly := assembly) (z := z)
            (definition511Class := definition511Class) support
            permutation).symm
  · have sourceFunction_zero :
        (fun k : ℕ ↦
          definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources (paperConfigurationToConfiguration z)
              definition511Class k) = 0 := by
      funext k
      exact
        definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm_eq_zero_of_unsupported
          data i family sources (paperConfigurationToConfiguration z)
            definition511Class support k
    have sourceTsum_zero :
        tsum (0 : ℕ → ℝ) = 0 := tsum_zero
    calc
      parameters.epsilon ^ (s * (d - 1)) *
            ∑' k : ℕ,
              definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
                data i family sources (paperConfigurationToConfiguration z)
                  definition511Class k = 0 := by
        rw [sourceFunction_zero, sourceTsum_zero, mul_zero]
      _ = ∑ permutation : NonrootLinePermutation
            (definition511FErrorRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1,
          definition512Equation533PhysicalActualErrorOrbit decomposition
            analytic compatibility realBoundary i family sources
              unsignedBlocks realizations assembly z
                ⟨definition511Class, permutation⟩ := by
        symm
        apply Finset.sum_eq_zero
        intro permutation _
        exact
          definition512Equation533PhysicalActualErrorOrbit_eq_zero_of_unsupportedClass
            decomposition analytic compatibility realBoundary i family sources
              unsignedBlocks realizations assembly
              ⟨definition511Class, permutation⟩ support z

end Definition539PhysicalActualErrorSourceOrbitBridgeBoundary

end

end Boltzmann.HardSphere
