module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalPaperRootActualErrorClassFirst
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorPaperRootConsumer
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPaperRootOrbitSupport
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalPaperRootSourceSplit

/-!
# Support-aware paper-root actual source-to-orbit bridge

This module derives the actual source-to-orbit equality needed by the
paper-root equation-(5.39) closure.  Retained-tail support means existence of
an honest actual-error placement at the exact shifted ambient count.  It is a
carrier condition, so it has no phantom source-family parameter.  The target
is extended by zero outside this support, and the off-support equality stays
explicit.

The target is the actual equation-(5.17) orbit.  It is neither the signed
Penrose error nor the unsigned equation-(5.32) upper orbit.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Retained-tail carrier support -/

/-- Existence of a genuine retained actual-error placement at the exact
shifted ambient tail count.  This is carrier support, independent of the
chosen ambient source family. -/
def Definition539PhysicalPaperRootActualRetainedTailSupport
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) : Prop :=
  Nonempty
    (Σ subset : Definition537PhysicalErrorAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        definition511Class,
      Definition537PhysicalErrorTailPlacementFiber subset)

/-! ## Local supported orbit data -/

structure Definition539PhysicalPaperRootActualLocalOrbitBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) where
  /-- One genuine placement over an admissible subset at the shifted ambient
  tail count. -/
  representative :
    Σ subset : Definition537PhysicalErrorAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        definition511Class,
      Definition537PhysicalErrorTailPlacementFiber subset
  /-- Distinct fixed-carrier nonroot permutations remain distinct in the
  strict retained physical quotient. -/
  faithful :
    (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
      representative.2).Faithful
  /-- Reindex the representative's nonroot permutations by the exact orbit
  carrier of Remark 5.13. -/
  permutationTransport :
    NonrootLinePermutation
        (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
          representative.2).representative.1 ≃
      NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1
  weightedSourceIntegral_eq_paperRootActualNonrootIntegral :
    ∀ sourcePermutation : NonrootLinePermutation
        (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
          representative.2).representative.1,
      let orbitPermutation := permutationTransport sourcePermutation
      let actualRepresentative :=
        definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, orbitPermutation⟩
      let classSupport :=
        definition538PhysicalActualErrorPlacement_implies_classSupport
          representative.2
      let actualSupport :=
        definition538PhysicalActualErrorOrbitRepresentativeSupport
          definition511Class classSupport orbitPermutation
      definition48InverseFactorialReal k *
          ∫ tail,
            definition537PhysicalActualErrorEquation517SourceTailTerm
              data i family sources (paperConfigurationToConfiguration z)
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              ⟨definition511Class, representative.1,
                (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
                  representative.2).permutationToFiber sourcePermutation⟩ tail
              ∂volume =
        ∫ nonroot : MoleculeNonrootConfiguration d actualRepresentative.1.data,
          definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
            sources actualRepresentative actualSupport
            (definition538PhysicalActualErrorOrbitRootConfiguration z
              definition511Class orbitPermutation)
            k nonroot ∂volume

/-! ## Zero-extended target term -/

noncomputable def definition539PhysicalPaperRootActualTargetKTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ) : ℝ := by
  classical
  exact if classSupport : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class then
    ∑ permutation : NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1,
      let actualRepresentative :=
        definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, permutation⟩
      let actualSupport :=
        definition538PhysicalActualErrorOrbitRepresentativeSupport
          definition511Class classSupport permutation
      definition48InverseFactorialReal
          (definition537Definition511FErrorParticleCount definition511Class - s) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : MoleculeNonrootConfiguration d actualRepresentative.1.data,
            definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
              sources actualRepresentative actualSupport
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class permutation)
              k nonroot ∂volume)
  else 0

/-! ## Global exact boundary -/

structure Definition539PhysicalPaperRootActualAmbientBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (decomposition : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data decomposition)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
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
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s) where
  /-- The already established actual-only ambient-to-class-first equation-
  (5.38) boundary. -/
  classFirst : Definition538PhysicalPaperRootActualErrorClassFirstBoundary
    data i family sources (paperConfigurationToConfiguration z)
  /-- The residual source-to-orbit data, only when the retained placement
  carrier is genuinely inhabited. -/
  localOrbit : ∀ definition511Class k,
    Definition539PhysicalPaperRootActualRetainedTailSupport
        definition511Class k →
      Definition539PhysicalPaperRootActualLocalOrbitBoundary data i family
        sources z definition511Class k
  /-- The complete finite-permutation target aggregate vanishes when the
  source placement carrier is empty.  This is not a termwise orbit-coverage
  premise and is kept explicit rather than inferred from unrelated support. -/
  targetK_eq_zero_of_not_sourceSupport : ∀ definition511Class k,
    ¬ Definition539PhysicalPaperRootActualRetainedTailSupport
        definition511Class k →
      definition539PhysicalPaperRootActualTargetKTerm data i family sources z
        definition511Class k = 0
  /-- Absolute summability of the exact flattened actual paper-root orbit. -/
  flattenedTargetOrbit_summable : Summable
    (definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
      analytic compatibility realBoundary i family sources unsignedBlocks
        realizations assembly z)

namespace Definition539PhysicalPaperRootActualAmbientBridgeBoundary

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
    Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
      data i family sources unsignedBlocks realizations}
  {z : PaperConfiguration d s}

private abbrev definition539PhysicalPaperRootActualNonrootCount
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) : ℕ :=
  definition537Definition511FErrorParticleCount definition511Class - s

/-! ## Fixed support-aware source-to-target identity -/

theorem rootRescaling_mul_shiftedSourceTerm_eq_targetKTerm
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
  (k : ℕ) :
    parameters.epsilon ^ (s * (d - 1)) *
        definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
          data i family sources (paperConfigurationToConfiguration z)
            definition511Class k =
      definition539PhysicalPaperRootActualTargetKTerm data i family sources z
        definition511Class k := by
  classical
  let q :=
    definition537Definition511FErrorParticleCount definition511Class - s
  let n := q + k
  by_cases supported : Definition539PhysicalPaperRootActualRetainedTailSupport
      definition511Class k
  · let localBoundary := boundary.localOrbit definition511Class k supported
    let anchor := Definition537PhysicalErrorTailPlacementAnchor.ofFiber
      localBoundary.representative.2
    let classSupport : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class :=
      definition538PhysicalActualErrorPlacement_implies_classSupport
        localBoundary.representative.2
    let sourceIntegral := fun placement :
        Definition537PhysicalErrorTailPlacementFiber
          localBoundary.representative.1 ↦
      ∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm data i family
          sources (paperConfigurationToConfiguration z) n
          ⟨definition511Class, localBoundary.representative.1, placement⟩ tail
          ∂volume
    let targetIntegral := fun permutation : NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1 ↦
      let actualRepresentative :=
        definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, permutation⟩
      let actualSupport :=
        definition538PhysicalActualErrorOrbitRepresentativeSupport
          definition511Class classSupport permutation
      ∫ nonroot : MoleculeNonrootConfiguration d actualRepresentative.1.data,
        definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
          sources actualRepresentative actualSupport
          (definition538PhysicalActualErrorOrbitRootConfiguration z
            definition511Class permutation)
          k nonroot ∂volume
    have orbitSum_eq_targetIntegralSum :
        anchor.permutationSum (fun placement ↦
          definition48InverseFactorialReal k * sourceIntegral placement) =
          ∑ permutation, targetIntegral permutation := by
      unfold Definition537PhysicalErrorTailPlacementAnchor.permutationSum
      calc
        (∑ sourcePermutation,
            definition48InverseFactorialReal k *
              sourceIntegral
                (anchor.permutationToFiber sourcePermutation)) =
            ∑ sourcePermutation,
              targetIntegral
                (localBoundary.permutationTransport sourcePermutation) := by
          apply Finset.sum_congr rfl
          intro sourcePermutation _
          exact
            localBoundary.weightedSourceIntegral_eq_paperRootActualNonrootIntegral
              sourcePermutation
        _ = ∑ permutation, targetIntegral permutation :=
          Equiv.sum_comp localBoundary.permutationTransport targetIntegral
    let normalizedSubset :=
      definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        n definition511Class (by dsimp only [n, q]; omega)
    have representativeAggregate_eq_normalized :
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm data i family
            sources (paperConfigurationToConfiguration z) n definition511Class
              localBoundary.representative.1 =
          definition537PhysicalActualErrorIntegratedSubsetSourceTerm data i family
            sources (paperConfigurationToConfiguration z) n definition511Class
              normalizedSubset := by
      exact (boundary.classFirst.covariance n).subset_eq_normalized
        definition511Class classSupport (by dsimp only [n, q]; omega)
          localBoundary.representative.1
    have placementSeries :
        definition537PhysicalActualErrorIntegratedSubsetSourceTerm data i family
            sources (paperConfigurationToConfiguration z) n definition511Class
              localBoundary.representative.1 =
          anchor.permutationSum sourceIntegral := by
      unfold definition537PhysicalActualErrorIntegratedSubsetSourceTerm
      exact anchor.tsum_eq_permutationSum localBoundary.faithful sourceIntegral
    have shiftedSource_eq_orbitSum :
        definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources (paperConfigurationToConfiguration z)
              definition511Class k =
          (definition48InverseFactorialReal q *
              definition48InverseFactorialReal k) *
            anchor.permutationSum sourceIntegral := by
      change
        (definition48InverseFactorialReal q *
            definition48InverseFactorialReal k) *
          definition537PhysicalActualErrorIntegratedSubsetSourceTerm data i
            family sources (paperConfigurationToConfiguration z) n
              definition511Class normalizedSubset = _
      rw [← representativeAggregate_eq_normalized, placementSeries]
    rw [shiftedSource_eq_orbitSum,
      definition539PhysicalPaperRootActualTargetKTerm, dite_eq_left classSupport]
    change
      parameters.epsilon ^ (s * (d - 1)) *
          ((definition48InverseFactorialReal
              q *
            definition48InverseFactorialReal k) *
              anchor.permutationSum sourceIntegral) =
        ∑ permutation,
          definition48InverseFactorialReal
              q *
            (parameters.epsilon ^ (s * (d - 1)) *
              targetIntegral permutation)
    calc
      parameters.epsilon ^ (s * (d - 1)) *
          ((definition48InverseFactorialReal
              q *
            definition48InverseFactorialReal k) *
              anchor.permutationSum sourceIntegral) =
          definition48InverseFactorialReal
              q *
            parameters.epsilon ^ (s * (d - 1)) *
              anchor.permutationSum (fun placement ↦
                definition48InverseFactorialReal k * sourceIntegral placement) := by
        unfold Definition537PhysicalErrorTailPlacementAnchor.permutationSum
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro sourcePermutation _
        ring
      _ = definition48InverseFactorialReal
              q *
            parameters.epsilon ^ (s * (d - 1)) *
              ∑ permutation, targetIntegral permutation := by
        rw [orbitSum_eq_targetIntegralSum]
      _ = ∑ permutation,
          definition48InverseFactorialReal
              q *
              (parameters.epsilon ^ (s * (d - 1)) *
              targetIntegral permutation) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro permutation _
        ring
  · have shiftedSource_zero :
        definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources (paperConfigurationToConfiguration z)
              definition511Class k = 0 := by
      let normalizedSubset :=
        definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
          n definition511Class (by dsimp only [n, q]; omega)
      change
        (definition48InverseFactorialReal q *
            definition48InverseFactorialReal k) *
          ∑' placement : Definition537PhysicalErrorTailPlacementFiber
              normalizedSubset,
            ∫ tail,
              definition537PhysicalActualErrorEquation517SourceTailTerm data i
                family sources (paperConfigurationToConfiguration z) n
                ⟨definition511Class, normalizedSubset, placement⟩ tail
                ∂volume = 0
      have placementSeries_zero :
          (∑' placement : Definition537PhysicalErrorTailPlacementFiber
              normalizedSubset,
            ∫ tail,
              definition537PhysicalActualErrorEquation517SourceTailTerm data i
                family sources (paperConfigurationToConfiguration z) n
                ⟨definition511Class, normalizedSubset, placement⟩ tail
                ∂volume) = 0 := by
        calc
          _ = ∑' _placement : Definition537PhysicalErrorTailPlacementFiber
              normalizedSubset, (0 : ℝ) := by
            apply tsum_congr
            intro placement
            exact (supported ⟨⟨normalizedSubset, placement⟩⟩).elim
          _ = 0 := tsum_zero
      rw [placementSeries_zero, mul_zero]
    rw [shiftedSource_zero,
      boundary.targetK_eq_zero_of_not_sourceSupport definition511Class k
        supported,
      mul_zero]

/-! ## Exact paper-root post-`L1` target -/

private abbrev paperRootActualSectorFamily
    (_boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z) :
    Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family :=
  definition536Equation517PhysicalActualErrorPaperRootSectorFamily sources
    unsignedBlocks assembly.realizedSupport assembly.paperRootMajorants
      assembly.fullFlow

private theorem paperRootActualFactorialNonrootTerm_eq_sector
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ) :
    definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root k =
      definition538Equation517ActualErrorFactorialTailNonrootTerm
        boundary.paperRootActualSectorFamily M support root k := by
  rfl

private theorem paperRootActualOrbit_eq_rootRescaledTailSeries
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (classSupport : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
        analytic compatibility realBoundary i family sources unsignedBlocks
          realizations assembly z ⟨definition511Class, permutation⟩ =
      definition48InverseFactorialReal
          (definition539PhysicalPaperRootActualNonrootCount definition511Class) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∑' k : ℕ,
            ∫ nonroot : MoleculeNonrootConfiguration d
                (definition538Equation517ActualErrorOrbitExactRepresentative
                  ⟨definition511Class, permutation⟩).1.data,
              definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
                sources
                (definition538Equation517ActualErrorOrbitExactRepresentative
                  ⟨definition511Class, permutation⟩)
                (definition538PhysicalActualErrorOrbitRepresentativeSupport
                  definition511Class classSupport permutation)
                (definition538PhysicalActualErrorOrbitRootConfiguration z
                  definition511Class permutation)
                k nonroot ∂volume) := by
  let sectors := boundary.paperRootActualSectorFamily
  let postL1 := assembly.toActualErrorPostL1Boundary decomposition analytic
    compatibility realBoundary
  let index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative index
  let representativeSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class classSupport permutation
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
  unfold definition512Equation533PhysicalActualErrorPaperRootOrbit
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
  let tailSeries : ℝ :=
    ∑' k : ℕ,
      ∫ nonroot : MoleculeNonrootConfiguration d
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩).1.data,
        definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
          sources
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class classSupport permutation)
          (definition538PhysicalActualErrorOrbitRootConfiguration z
            definition511Class permutation)
          k nonroot ∂volume
  change
    parameters.epsilon ^ (s * (d - 1)) * tailSeries /
        (Nat.factorial
          (definition537Definition511FErrorParticleCount definition511Class - s) :
          ℝ) =
      (Nat.factorial
        (definition539PhysicalPaperRootActualNonrootCount
          definition511Class) : ℝ)⁻¹ *
        (parameters.epsilon ^ (s * (d - 1)) * tailSeries)
  unfold definition539PhysicalPaperRootActualNonrootCount
  ring

private theorem paperRootActualFactorialIntegral_summable
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (classSupport : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    Summable fun k : ℕ ↦
      ∫ nonroot : MoleculeNonrootConfiguration d
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩).1.data,
        definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
          sources
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, permutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class classSupport permutation)
          (definition538PhysicalActualErrorOrbitRootConfiguration z
            definition511Class permutation)
          k nonroot ∂volume := by
  let sectors := boundary.paperRootActualSectorFamily
  let postL1 := assembly.toActualErrorPostL1Boundary decomposition analytic
    compatibility realBoundary
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, permutation⟩
  let representativeSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class classSupport permutation
  let root := definition538PhysicalActualErrorOrbitRootConfiguration z
    definition511Class permutation
  have sectorSummable :=
    (postL1.nonroot_integral_tsum representative representativeSupport root
      |>.summable_integral)
  apply sectorSummable.congr
  intro k
  apply integral_congr_ae
  filter_upwards with nonroot
  exact congrFun
    (boundary.paperRootActualFactorialNonrootTerm_eq_sector representative
      representativeSupport root k).symm nonroot

private theorem targetPermutationSeries_eq_paperRootActualOrbitTerm
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (classSupport : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    (∑' k : ℕ,
      definition48InverseFactorialReal
          (definition539PhysicalPaperRootActualNonrootCount definition511Class) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : MoleculeNonrootConfiguration d
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class, permutation⟩).1.data,
            definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
              sources
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class, permutation⟩)
              (definition538PhysicalActualErrorOrbitRepresentativeSupport
                definition511Class classSupport permutation)
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class permutation)
              k nonroot ∂volume)) =
      definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
        analytic compatibility realBoundary i family sources unsignedBlocks
          realizations assembly z ⟨definition511Class, permutation⟩ := by
  let integralTerm := fun k : ℕ ↦
    ∫ nonroot : MoleculeNonrootConfiguration d
        (definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, permutation⟩).1.data,
      definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources
        (definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, permutation⟩)
        (definition538PhysicalActualErrorOrbitRepresentativeSupport
          definition511Class classSupport permutation)
        (definition538PhysicalActualErrorOrbitRootConfiguration z
          definition511Class permutation)
        k nonroot ∂volume
  have integralSummable : Summable integralTerm :=
    boundary.paperRootActualFactorialIntegral_summable definition511Class
      classSupport permutation
  calc
    (∑' k : ℕ,
      definition48InverseFactorialReal
          (definition539PhysicalPaperRootActualNonrootCount definition511Class) *
        (parameters.epsilon ^ (s * (d - 1)) * integralTerm k)) =
        definition48InverseFactorialReal
            (definition539PhysicalPaperRootActualNonrootCount definition511Class) *
          (parameters.epsilon ^ (s * (d - 1)) * ∑' k, integralTerm k) := by
      calc
        _ = ∑' k,
            (definition48InverseFactorialReal
                (definition539PhysicalPaperRootActualNonrootCount
                  definition511Class) *
              parameters.epsilon ^ (s * (d - 1))) * integralTerm k := by
          apply tsum_congr
          intro k
          ring
        _ = (definition48InverseFactorialReal
              (definition539PhysicalPaperRootActualNonrootCount
                definition511Class) *
            parameters.epsilon ^ (s * (d - 1))) * ∑' k, integralTerm k :=
          integralSummable.tsum_mul_left _
        _ = _ := by ring
    _ = _ :=
      (boundary.paperRootActualOrbit_eq_rootRescaledTailSeries
        definition511Class classSupport permutation).symm

private theorem paperRootActualOrbit_eq_zero_of_unsupportedClass
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z)
    (index : Definition511FErrorRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (unsupported : ¬ Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s index.1) :
    definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
        analytic compatibility realBoundary i family sources unsignedBlocks
          realizations assembly z index = 0 := by
  let sectors := boundary.paperRootActualSectorFamily
  let postL1 := assembly.toActualErrorPostL1Boundary decomposition analytic
    compatibility realBoundary
  unfold definition512Equation533PhysicalActualErrorPaperRootOrbit
  simpa only [sectors] using
    definition512Equation533PostL1ActualErrorOrbit_eq_zero_of_unsupportedClass
      postL1 index unsupported z

private theorem targetKSeries_eq_paperRootActualOrbitFiber
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    (∑' k : ℕ,
      definition539PhysicalPaperRootActualTargetKTerm data i family sources z
        definition511Class k) =
      ∑ permutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
          analytic compatibility realBoundary i family sources unsignedBlocks
            realizations assembly z ⟨definition511Class, permutation⟩ := by
  classical
  by_cases classSupport : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class
  · let targetPermutationTerm := fun
        (permutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1)
        (k : ℕ) ↦
      let actualRepresentative :=
        definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, permutation⟩
      let actualSupport :=
        definition538PhysicalActualErrorOrbitRepresentativeSupport
          definition511Class classSupport permutation
      definition48InverseFactorialReal
          (definition539PhysicalPaperRootActualNonrootCount definition511Class) *
        (parameters.epsilon ^ (s * (d - 1)) *
          ∫ nonroot : MoleculeNonrootConfiguration d actualRepresentative.1.data,
            definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
              sources actualRepresentative actualSupport
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class permutation)
              k nonroot ∂volume)
    have targetPermutationSummable : ∀ permutation,
        Summable (targetPermutationTerm permutation) := by
      intro permutation
      have integralSummable :=
        boundary.paperRootActualFactorialIntegral_summable definition511Class
          classSupport permutation
      exact (integralSummable.mul_left
        (parameters.epsilon ^ (s * (d - 1)))).mul_left
          (definition48InverseFactorialReal
            (definition539PhysicalPaperRootActualNonrootCount
              definition511Class))
    calc
      (∑' k : ℕ,
          definition539PhysicalPaperRootActualTargetKTerm data i family sources
            z definition511Class k) =
          ∑' k : ℕ, ∑ permutation,
            targetPermutationTerm permutation k := by
        apply tsum_congr
        intro k
        rw [definition539PhysicalPaperRootActualTargetKTerm,
          dite_eq_left classSupport]
      _ = ∑ permutation, ∑' k : ℕ,
          targetPermutationTerm permutation k := by
        rw [Summable.tsum_finsetSum (s := Finset.univ)
          (fun permutation _ ↦ targetPermutationSummable permutation)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro permutation _
        exact boundary.targetPermutationSeries_eq_paperRootActualOrbitTerm
          definition511Class classSupport permutation
  · have targetFunction_zero :
        (fun k : ℕ ↦
          definition539PhysicalPaperRootActualTargetKTerm data i family sources
            z definition511Class k) = (0 : ℕ → ℝ) := by
      funext k
      rw [definition539PhysicalPaperRootActualTargetKTerm,
        dite_eq_right classSupport]
      rfl
    calc
      (∑' k : ℕ,
          definition539PhysicalPaperRootActualTargetKTerm data i family sources
            z definition511Class k) = ∑' _k : ℕ, (0 : ℝ) := by
        rw [targetFunction_zero]
        rfl
      _ = 0 := tsum_zero
      _ = ∑ permutation : NonrootLinePermutation
            (definition511FErrorRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1,
          definition512Equation533PhysicalActualErrorPaperRootOrbit
            decomposition analytic compatibility realBoundary i family sources
              unsignedBlocks realizations assembly z
                ⟨definition511Class, permutation⟩ := by
        symm
        apply Finset.sum_eq_zero
        intro permutation _
        exact boundary.paperRootActualOrbit_eq_zero_of_unsupportedClass
          ⟨definition511Class, permutation⟩ classSupport

theorem classwiseShiftedSourceSeries_eq_paperRootActualOrbitFiber
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∑' k : ℕ,
          definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
            data i family sources (paperConfigurationToConfiguration z)
              definition511Class k =
      ∑ permutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
          analytic compatibility realBoundary i family sources unsignedBlocks
            realizations assembly z ⟨definition511Class, permutation⟩ := by
  let sourceTerm := fun k : ℕ ↦
    definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm data i
      family sources (paperConfigurationToConfiguration z) definition511Class k
  have sourceSummable : Summable sourceTerm :=
    (boundary.classFirst.shifted_product_norm_summable.prod_factor
      definition511Class).of_norm
  calc
    parameters.epsilon ^ (s * (d - 1)) * ∑' k, sourceTerm k =
        ∑' k, parameters.epsilon ^ (s * (d - 1)) * sourceTerm k :=
      (sourceSummable.tsum_mul_left
        (parameters.epsilon ^ (s * (d - 1)))).symm
    _ = ∑' k,
        definition539PhysicalPaperRootActualTargetKTerm data i family sources z
          definition511Class k := by
      apply tsum_congr
      intro k
      exact boundary.rootRescaling_mul_shiftedSourceTerm_eq_targetKTerm
        definition511Class k
    _ = _ := boundary.targetKSeries_eq_paperRootActualOrbitFiber
      definition511Class

/-! ## Global source and orbit endpoints -/

theorem classFirstShifted_eq_flattenedPaperRootActualOrbit
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z) :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' definition511Class : Definition511FError
            (parameters.definition57ParametersAt i) (i.1 + 1) s,
          ∑' k : ℕ,
            definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
              data i family sources (paperConfigurationToConfiguration z)
                definition511Class k) =
      ∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
          analytic compatibility realBoundary i family sources unsignedBlocks
            realizations assembly z index := by
  let classTerm := fun definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s ↦
    ∑' k : ℕ,
      definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm data i
        family sources (paperConfigurationToConfiguration z) definition511Class k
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
    _ = ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑ permutation : NonrootLinePermutation
            (definition511FErrorRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1,
          definition512Equation533PhysicalActualErrorPaperRootOrbit
            decomposition analytic compatibility realBoundary i family sources
              unsignedBlocks realizations assembly z
                ⟨definition511Class, permutation⟩ := by
      apply tsum_congr
      intro definition511Class
      exact boundary.classwiseShiftedSourceSeries_eq_paperRootActualOrbitFiber
        definition511Class
    _ = ∑' definition511Class : Definition511FError
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' permutation : NonrootLinePermutation
            (definition511FErrorRemark513ChosenNormalizedRepresentative
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              definition511Class).1,
          definition512Equation533PhysicalActualErrorPaperRootOrbit
            decomposition analytic compatibility realBoundary i family sources
              unsignedBlocks realizations assembly z
                ⟨definition511Class, permutation⟩ := by
      apply tsum_congr
      intro definition511Class
      rw [tsum_fintype]
    _ = _ := boundary.flattenedTargetOrbit_summable.tsum_sigma.symm

theorem actualAmbientSource_eq_flattenedPaperRootActualOrbit
    (boundary : Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z) :
    parameters.epsilon ^ (s * (d - 1)) *
        (∑' n : ℕ,
          definition539PhysicalPaperRootActualAmbientSourceSummand data i family
            sources (paperConfigurationToConfiguration z) n) =
      ∑' index : Definition511FErrorRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
          definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
          analytic compatibility realBoundary i family sources unsignedBlocks
            realizations assembly z index := by
  unfold definition539PhysicalPaperRootActualAmbientSourceSummand
  rw [boundary.classFirst.eq_classFirstShifted]
  exact boundary.classFirstShifted_eq_flattenedPaperRootActualOrbit

end Definition539PhysicalPaperRootActualAmbientBridgeBoundary

end

end Boltzmann.HardSphere
