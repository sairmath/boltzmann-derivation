module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization
public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorOrbitSupport
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalIntegratedNormalizedTailReindexing

/-!
# Actual equation-(5.17) source bridge to the post-L1 tail marginal

The actual-error branch in equation (5.17) is the genuine retained `O1`
operator.  It is neither the signed exact-error Penrose auxiliary nor the
unsigned equation-(5.32) upper term.  After the equation-(5.37) normalization,
one fixed error class and tail count `k` still carry the coefficient

`1 / (|M|_p-s)! * 1 / k!`

and an honest residual placement fiber.

This file isolates the remaining physical covariance and coordinate change.
An anchored faithful presentation identifies the residual placement fiber
with the nonroot-permutation orbit of the chosen normalized representative.
For every anchored permutation, one explicit boundary equality identifies
the full `(|M|_p-s)+k` source integral with the iterated integral of the
source-derived actual tail marginal: first the `k` discarded particles and
then the retained nonroot particles.

The endpoint retains the complete nonconstant permutation orbit.  It makes
no signed-error or upper-error identification, assumes no placement
constancy, and performs no infinite integral--series interchange.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Supported orbit representatives -/

/-- Physical support of a concrete actual-error orbit representative,
derived from the representative-independent support of its Definition-5.11
class. -/
theorem definition538PhysicalActualErrorOrbitRepresentativeSupport
    {parameters : Definition57Parameters} {ell s : ℕ}
    (definition511Class : Definition511FError parameters ell s)
    (support : Definition511FErrorPhysicalSupport parameters ell s
      definition511Class)
    (permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        parameters ell s definition511Class).1) :
    Definition538Equation517ActualErrorPhysicalSupport
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, permutation⟩) :=
  (definition538Equation517ActualErrorOrbitExactRepresentative_support_iff
    ⟨definition511Class, permutation⟩).2 support

/-- The exact root configuration used by the actual post-`L1` orbit at one
paper root point. -/
def definition538PhysicalActualErrorOrbitRootConfiguration
    {d : ℕ} {parameters : Definition57Parameters} {ell s : ℕ}
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError parameters ell s)
    (permutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        parameters ell s definition511Class).1) :
    MoleculeRootConfiguration d
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, permutation⟩).1.data :=
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, permutation⟩
  remark513PaperConfigurationToMoleculeRoot representative.1 s
    (definition57ExactFError_rootLabelSet_eq_Icc parameters ell s
      representative) z

/-! ## Unsupported source fibers -/

/-- Every actual-error residual placement witnesses physical support of its
Definition-5.11 class.  The witness comes from the literal no-link proof in
the strict physical retained branch. -/
theorem definition538PhysicalActualErrorPlacement_implies_classSupport
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (placement : Definition537PhysicalErrorTailPlacementFiber subset) :
    Definition511FErrorPhysicalSupport parameters ell s
      definition511Class := by
  let anchor := Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
  let representative : Definition57ExactFError parameters ell s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  have class_eq :
      definition511FErrorClass parameters ell s representative =
        definition511Class := by
    simpa only
      [definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using anchor.definition511_eq
  exact
    (definition511FErrorPhysicalSupport_iff_representative_noLinks
      parameters ell s definition511Class representative class_eq).2
      anchor.error.2

/-- An unsupported error class has no honest residual placement at any
admissible subset. -/
theorem definition538PhysicalActualErrorPlacement_isEmpty_of_unsupported
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (unsupported : ¬ Definition511FErrorPhysicalSupport parameters ell s
      definition511Class) :
    IsEmpty (Definition537PhysicalErrorTailPlacementFiber subset) :=
  ⟨fun placement ↦
    unsupported
      (definition538PhysicalActualErrorPlacement_implies_classSupport
        placement)⟩

/-- Consequently every normalized shifted source term of an unsupported
actual-error class is zero.  This is a source-carrier theorem, not a claim
that an independently supplied operator vanishes. -/
theorem
    definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm_eq_zero_of_unsupported
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (unsupported : ¬ Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources z definition511Class k = 0 := by
  let q := definition537Definition511FErrorParticleCount definition511Class - s
  let normalizedSubset :=
    definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (q + k) definition511Class (by omega)
  change
    (definition48InverseFactorialReal q *
        definition48InverseFactorialReal k) *
      ∑' placement : Definition537PhysicalErrorTailPlacementFiber
          normalizedSubset,
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources z (q + k)
            ⟨definition511Class, normalizedSubset, placement⟩ tail ∂volume = 0
  have term_zero : ∀ placement : Definition537PhysicalErrorTailPlacementFiber
      normalizedSubset,
      (∫ tail,
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources z (q + k)
          ⟨definition511Class, normalizedSubset, placement⟩ tail ∂volume) = 0 := by
    intro placement
    exact (unsupported
      (definition538PhysicalActualErrorPlacement_implies_classSupport
        placement)).elim
  have function_zero :
      (fun placement : Definition537PhysicalErrorTailPlacementFiber
          normalizedSubset ↦
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources z (q + k)
            ⟨definition511Class, normalizedSubset, placement⟩ tail ∂volume) =
        0 := by
    funext placement
    exact term_zero placement
  have zero_tsum :
      tsum (0 : Definition537PhysicalErrorTailPlacementFiber
        normalizedSubset → ℝ) = 0 :=
    tsum_zero
  rw [function_zero]
  rw [zero_tsum, mul_zero]

/-! ## Placementwise source-to-marginal boundary -/

/-- The exact remaining physical data for one supported actual-error class
and one shifted tail count.

The last field includes representative covariance, the split between the
retained nonroot and discarded coordinates, the measure-preserving
normalization transport, and Fubini for that single placement.  It is stated
before the finite placement sum and before the infinite `k`-series. -/
structure Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) : Type where
  /-- One concrete representative of the normalized-subset placement
  fiber. -/
  anchor : Definition537PhysicalErrorTailPlacementAnchor definition511Class
    (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class (by omega))
  /-- Distinct fixed-carrier nonroot permutations remain distinct in the
  strict physical quotient. -/
  faithful : anchor.Faithful
  /-- Reindex the anchor's nonroot permutations by the exact permutation
  carrier of the chosen normalized representative. -/
  permutationTransport :
    NonrootLinePermutation anchor.representative.1 ≃
      NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1
  /-- Each genuine full-tail source integral equals the retained-nonroot
  integral of the source-derived actual tail marginal on the corresponding
  normalized orbit representative. -/
  source_integral_eq_actualTailMarginal_integral :
    ∀ permutation : NonrootLinePermutation anchor.representative.1,
    let orbitPermutation := permutationTransport permutation
    let representative :=
      definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩
    let representativeSupport :=
      definition538PhysicalActualErrorOrbitRepresentativeSupport
        definition511Class support orbitPermutation
    (∫ tail,
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        ⟨definition511Class,
          definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            definition511Class (by omega),
          anchor.permutationToFiber permutation⟩ tail ∂volume) =
      ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
        definition538Equation517ActualErrorTailMarginal
          (sectors representative representativeSupport k)
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling representative.1
              representativeSupport.1)
            (definition538PhysicalActualErrorOrbitRootConfiguration z
              definition511Class orbitPermutation,
              nonroot)) ∂volume

namespace Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
    (s := s) data i family}
  {z : PaperConfiguration d s}
  {definition511Class : Definition511FError
    (parameters.definition57ParametersAt i) (i.1 + 1) s}
  {support : Definition511FErrorPhysicalSupport
    (parameters.definition57ParametersAt i) (i.1 + 1) s
    definition511Class}
  {k : ℕ}

/-! ## Exact fixed-k orbit formula -/

/-- The normalized shifted source term is the complete finite orbit of
integrated source-derived actual factorial tail marginals.

The first inverse factorial remains outside each orbit integral.  The
existing factorial tail term contributes exactly the second inverse
factorial. -/
theorem shiftedSourceTerm_eq_actualTailMarginalOrbit
    (bridge : Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
      data i family sources sectors z definition511Class support k) :
    definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources (paperConfigurationToConfiguration z)
          definition511Class k =
      ∑ orbitPermutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            definition511Class).1,
        definition48InverseFactorialReal
            (definition537Definition511FErrorParticleCount
              definition511Class - s) *
          ∫ nonroot : MoleculeNonrootConfiguration d
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩).1.data,
            definition538Equation517ActualErrorFactorialTailNonrootTerm
              sectors
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩)
              (definition538PhysicalActualErrorOrbitRepresentativeSupport
                definition511Class support orbitPermutation)
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class orbitPermutation)
              k nonroot ∂volume := by
  let normalizedSubset :=
    definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class (by omega)
  let qFactor := definition48InverseFactorialReal
    (definition537Definition511FErrorParticleCount definition511Class - s)
  let kFactor := definition48InverseFactorialReal k
  let sourceIntegral := fun placement :
      Definition537PhysicalErrorTailPlacementFiber normalizedSubset ↦
    ∫ tail,
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        ⟨definition511Class, normalizedSubset, placement⟩ tail ∂volume
  let actualIntegral := fun orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1 ↦
    ∫ nonroot : MoleculeNonrootConfiguration d
        (definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, orbitPermutation⟩).1.data,
      definition538Equation517ActualErrorTailMarginal
        (sectors
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, orbitPermutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support orbitPermutation) k)
        (assembleMoleculeConfiguration
          (remark513PhysicalNormalizedLineLabeling
            (definition538Equation517ActualErrorOrbitExactRepresentative
              ⟨definition511Class, orbitPermutation⟩).1
            (definition538PhysicalActualErrorOrbitRepresentativeSupport
              definition511Class support orbitPermutation).1)
          (definition538PhysicalActualErrorOrbitRootConfiguration z
            definition511Class orbitPermutation,
            nonroot)) ∂volume
  have placementSeries :
      (∑' placement : Definition537PhysicalErrorTailPlacementFiber
          normalizedSubset, sourceIntegral placement) =
        ∑ orbitPermutation, actualIntegral orbitPermutation := by
    rw [bridge.anchor.tsum_eq_permutationSum bridge.faithful sourceIntegral]
    unfold Definition537PhysicalErrorTailPlacementAnchor.permutationSum
    calc
      (∑ permutation : NonrootLinePermutation bridge.anchor.representative.1,
          sourceIntegral (bridge.anchor.permutationToFiber permutation)) =
          ∑ permutation : NonrootLinePermutation bridge.anchor.representative.1,
            actualIntegral (bridge.permutationTransport permutation) := by
        apply Finset.sum_congr rfl
        intro permutation _
        exact bridge.source_integral_eq_actualTailMarginal_integral permutation
      _ = ∑ orbitPermutation, actualIntegral orbitPermutation :=
        Equiv.sum_comp bridge.permutationTransport actualIntegral
  calc
    definition538PhysicalActualErrorShiftedNormalizedIntegratedClassTerm
        data i family sources (paperConfigurationToConfiguration z)
          definition511Class k =
        (qFactor * kFactor) *
          ∑' placement : Definition537PhysicalErrorTailPlacementFiber
              normalizedSubset,
            sourceIntegral placement := by
      rfl
    _ = (qFactor * kFactor) *
          ∑ orbitPermutation, actualIntegral orbitPermutation := by
      rw [placementSeries]
    _ = ∑ orbitPermutation, qFactor *
          (kFactor * actualIntegral orbitPermutation) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro orbitPermutation _
      ring
    _ = ∑ orbitPermutation,
        qFactor *
          ∫ nonroot : MoleculeNonrootConfiguration d
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩).1.data,
            definition538Equation517ActualErrorFactorialTailNonrootTerm
              sectors
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩)
              (definition538PhysicalActualErrorOrbitRepresentativeSupport
                definition511Class support orbitPermutation)
              (definition538PhysicalActualErrorOrbitRootConfiguration z
                definition511Class orbitPermutation)
              k nonroot ∂volume := by
      apply Finset.sum_congr rfl
      intro orbitPermutation _
      unfold definition538Equation517ActualErrorFactorialTailNonrootTerm
      unfold definition538Equation517ActualErrorFactorialTailTerm
      rw [integral_const_mul]
      change qFactor * (definition48InverseFactorialReal k *
          actualIntegral orbitPermutation) =
        qFactor * (((k.factorial : ℝ)⁻¹) *
          actualIntegral orbitPermutation)
      rw [definition48InverseFactorialReal_eq]

end Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary

end

end Boltzmann.HardSphere
