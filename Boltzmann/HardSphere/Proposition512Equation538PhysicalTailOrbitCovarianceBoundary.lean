module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalTailOrbitPostL1

/-!
# Covariance boundary for the physical tail permutation orbit

The orbit-average factorial collapse retains one complete non-root
permutation numerator.  This file isolates a precise sufficient boundary for
identifying that numerator across all admissible tail subsets.

For each subset, the data consist of an anchored residual representative, a
`Faithful` proof, an explicit equivalence from the anchor's fixed-carrier
permutations to the permutations of the chosen normalized Definition-5.11
representative, and termwise covariance along the anchor placement map.  The
transport equivalence and covariance are hypotheses: this file does not
construct them from physical relabelings.  Reindexing the finite sum then
identifies every complete placement-orbit numerator with the same chosen
orbit sum and supplies `Definition538Physical*TailOrbitFactorialCollapseData`.

No individual placement value is assumed constant.  The error branch is the
signed exact-error auxiliary branch only; no assertion about the actual or
upper error is made.  This file also does not prove physical transport,
configuration coherence, integrability, or an infinite-series interchange.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Regular covariance boundary -/

/-- Explicit cross-subset covariance data for the regular physical tail
orbit.  The common function is indexed by the exact permutation carrier of
the chosen normalized Definition-5.11 representative. -/
structure Definition538PhysicalRegularTailOrbitCovarianceBoundaryData
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511F
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalRegularRetainedConfigurationFamily
      (d := d) i definition511Class)
    (k : ℕ) where
  /-- The paper range `s <= |M|_p`. -/
  s_le_particleCount :
    s ≤ definition537Definition511FParticleCount definition511Class
  /-- One value for every non-root permutation of the chosen normalized
  Definition-5.11 representative.  The function need not be constant. -/
  orbitValue : NonrootLinePermutation
    (definition511FRemark513ChosenNormalizedRepresentative
      (parameters48.definition57ParametersAt i) (i.1 + 1) s
      definition511Class).1 → ℝ
  /-- A reference element required by the finite powerset collapse. -/
  referenceSubset : Finset
    (Fin (definition537Definition511FParticleCount definition511Class - s + k))
  referenceSubset_mem :
    referenceSubset ∈ Finset.powersetCard
      (definition537Definition511FParticleCount definition511Class - s)
      (Finset.univ : Finset (Fin
        (definition537Definition511FParticleCount definition511Class - s + k)))
  /-- A concrete representative in every honest residual placement fiber. -/
  anchor : ∀ subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class,
    Definition537PhysicalRegularTailPlacementAnchor definition511Class subset
  /-- Distinct anchored permutations remain distinct in the strict residual
  quotient. -/
  faithful : ∀ subset, (anchor subset).Faithful
  /-- Explicit reindexing from each anchor's permutation carrier to the
  chosen normalized representative's permutation carrier.  Existence of
  this equivalence is not asserted by the present module. -/
  permutationTransport : ∀ subset,
    NonrootLinePermutation (anchor subset).representative.1 ≃
      NonrootLinePermutation
        (definition511FRemark513ChosenNormalizedRepresentative
          (parameters48.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1
  /-- Termwise covariance after applying the anchored placement map and the
  supplied permutation reindexing. -/
  termwise_covariance : ∀ subset permutation,
    definition538PhysicalRegularCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FParticleCount definition511Class - s + k,
          subset⟩
        ((anchor subset).permutationToFiber permutation) =
      orbitValue (permutationTransport subset permutation)

namespace Definition538PhysicalRegularTailOrbitCovarianceBoundaryData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511F
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalRegularRetainedConfigurationFamily
    (d := d) i definition511Class}
  {k : ℕ}

/-- Every anchor's complete permutation numerator is the common chosen-orbit
sum.  This is a finite reindexing theorem, not placement constancy. -/
theorem permutationSum_eq_orbitValue_sum
    (boundary : Definition538PhysicalRegularTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class) :
    (boundary.anchor subset).permutationSum
        (definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            subset⟩) =
      ∑ permutation, boundary.orbitValue permutation := by
  rw [Definition537PhysicalRegularTailPlacementAnchor.permutationSum]
  calc
    (∑ permutation : NonrootLinePermutation
          (boundary.anchor subset).representative.1,
        definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            subset⟩
          ((boundary.anchor subset).permutationToFiber permutation)) =
        ∑ permutation : NonrootLinePermutation
            (boundary.anchor subset).representative.1,
          boundary.orbitValue
            (boundary.permutationTransport subset permutation) := by
      apply Finset.sum_congr rfl
      intro permutation _
      exact boundary.termwise_covariance subset permutation
    _ = ∑ permutation, boundary.orbitValue permutation :=
      Equiv.sum_comp (boundary.permutationTransport subset) boundary.orbitValue

/-- Package the explicit covariance boundary as the orbit-average factorial
collapse data.  Its numerator is definitionally the chosen finite orbit sum. -/
def toOrbitFactorialCollapseData
    (boundary : Definition538PhysicalRegularTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k) :
    Definition538PhysicalRegularTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k where
  s_le_particleCount := boundary.s_le_particleCount
  orbitNumerator := ∑ permutation, boundary.orbitValue permutation
  referenceSubset := boundary.referenceSubset
  referenceSubset_mem := boundary.referenceSubset_mem
  anchor := boundary.anchor
  faithful := boundary.faithful
  permutationSum_eq_orbitNumerator := boundary.permutationSum_eq_orbitValue_sum

/-- The numerator expansion required by the post-`L1` permutation-average
theorems. -/
@[simp] theorem toOrbitFactorialCollapseData_orbitNumerator
    (boundary : Definition538PhysicalRegularTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k) :
    boundary.toOrbitFactorialCollapseData.orbitNumerator =
      ∑ permutation, boundary.orbitValue permutation :=
  rfl

/-- Faithfulness and the covariance boundary identify the honest residual
`tsum` with the chosen complete permutation-orbit numerator. -/
theorem residual_tsum_eq_orbitValue_sum
    (boundary : Definition538PhysicalRegularTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class) :
    (∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
      definition538PhysicalRegularCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FParticleCount definition511Class - s + k,
          subset⟩ placement) =
      ∑ permutation, boundary.orbitValue permutation := by
  exact boundary.toOrbitFactorialCollapseData.residual_tsum_eq_orbitNumerator
    subset

/-- The fixed-ambient regular term in the exact permutation-average form
used after the orbit-factorial collapse. -/
theorem fixedAmbient_eq_permutationAverage
    (boundary : Definition538PhysicalRegularTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k) :
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FParticleCount definition511Class - s + k) =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FParticleCount definition511Class - s) *
          (definition48InverseFactorialReal k *
            boundary.orbitValue permutation) := by
  exact boundary.toOrbitFactorialCollapseData.fixedAmbient_eq_permutationAverage
    boundary.orbitValue boundary.toOrbitFactorialCollapseData_orbitNumerator

end Definition538PhysicalRegularTailOrbitCovarianceBoundaryData

/-! ## Signed exact-error covariance boundary -/

/-- Signed exact-error analogue of the explicit cross-subset covariance
boundary.  It concerns the signed auxiliary term, not the upper or actual
error. -/
structure Definition538PhysicalErrorTailOrbitCovarianceBoundaryData
    {d s : ℕ} {parameters48 : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters48)
    (i : Fin parameters48.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (definition511Class : Definition511FError
      (parameters48.definition57ParametersAt i) (i.1 + 1) s)
    (configurations : Definition538PhysicalErrorRetainedConfigurationFamily
      (d := d) i definition511Class)
    (k : ℕ) where
  s_le_particleCount :
    s ≤ definition537Definition511FErrorParticleCount definition511Class
  /-- The common, generally nonconstant, signed exact-error orbit function. -/
  orbitValue : NonrootLinePermutation
    (definition511FErrorRemark513ChosenNormalizedRepresentative
      (parameters48.definition57ParametersAt i) (i.1 + 1) s
      definition511Class).1 → ℝ
  referenceSubset : Finset (Fin
    (definition537Definition511FErrorParticleCount definition511Class - s + k))
  referenceSubset_mem :
    referenceSubset ∈ Finset.powersetCard
      (definition537Definition511FErrorParticleCount definition511Class - s)
      (Finset.univ : Finset (Fin
        (definition537Definition511FErrorParticleCount definition511Class - s + k)))
  anchor : ∀ subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class,
    Definition537PhysicalErrorTailPlacementAnchor definition511Class subset
  faithful : ∀ subset, (anchor subset).Faithful
  /-- Explicit carrier reindexing; no physical construction is claimed. -/
  permutationTransport : ∀ subset,
    NonrootLinePermutation (anchor subset).representative.1 ≃
      NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters48.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1
  /-- Signed exact-error covariance along each anchored placement map. -/
  termwise_covariance : ∀ subset permutation,
    definition538PhysicalErrorCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
          subset⟩
        ((anchor subset).permutationToFiber permutation) =
      orbitValue (permutationTransport subset permutation)

namespace Definition538PhysicalErrorTailOrbitCovarianceBoundaryData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511FError
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalErrorRetainedConfigurationFamily
    (d := d) i definition511Class}
  {k : ℕ}

/-- Every signed exact-error anchor has the same complete chosen-orbit
numerator after the supplied finite reindexing. -/
theorem permutationSum_eq_orbitValue_sum
    (boundary : Definition538PhysicalErrorTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class) :
    (boundary.anchor subset).permutationSum
        (definition538PhysicalErrorCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
            subset⟩) =
      ∑ permutation, boundary.orbitValue permutation := by
  rw [Definition537PhysicalErrorTailPlacementAnchor.permutationSum]
  calc
    (∑ permutation : NonrootLinePermutation
          (boundary.anchor subset).representative.1,
        definition538PhysicalErrorCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
            subset⟩
          ((boundary.anchor subset).permutationToFiber permutation)) =
        ∑ permutation : NonrootLinePermutation
            (boundary.anchor subset).representative.1,
          boundary.orbitValue
            (boundary.permutationTransport subset permutation) := by
      apply Finset.sum_congr rfl
      intro permutation _
      exact boundary.termwise_covariance subset permutation
    _ = ∑ permutation, boundary.orbitValue permutation :=
      Equiv.sum_comp (boundary.permutationTransport subset) boundary.orbitValue

/-- Package the signed exact-error covariance boundary as orbit-factorial
collapse data. -/
def toOrbitFactorialCollapseData
    (boundary : Definition538PhysicalErrorTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k) :
    Definition538PhysicalErrorTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k where
  s_le_particleCount := boundary.s_le_particleCount
  orbitNumerator := ∑ permutation, boundary.orbitValue permutation
  referenceSubset := boundary.referenceSubset
  referenceSubset_mem := boundary.referenceSubset_mem
  anchor := boundary.anchor
  faithful := boundary.faithful
  permutationSum_eq_orbitNumerator := boundary.permutationSum_eq_orbitValue_sum

/-- Exact numerator expansion for the signed post-`L1` orbit theorem. -/
@[simp] theorem toOrbitFactorialCollapseData_orbitNumerator
    (boundary : Definition538PhysicalErrorTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k) :
    boundary.toOrbitFactorialCollapseData.orbitNumerator =
      ∑ permutation, boundary.orbitValue permutation :=
  rfl

/-- The honest signed exact-error residual `tsum` equals the common complete
chosen-orbit numerator. -/
theorem residual_tsum_eq_orbitValue_sum
    (boundary : Definition538PhysicalErrorTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class) :
    (∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
      definition538PhysicalErrorCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
          subset⟩ placement) =
      ∑ permutation, boundary.orbitValue permutation := by
  exact boundary.toOrbitFactorialCollapseData.residual_tsum_eq_orbitNumerator
    subset

/-- Signed exact-error fixed-ambient term in the finite permutation-average
form.  No upper-error or actual-error conclusion is included. -/
theorem fixedAmbient_eq_permutationAverage
    (boundary : Definition538PhysicalErrorTailOrbitCovarianceBoundaryData
      data i penrose definition511Class configurations k) :
    definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FErrorParticleCount definition511Class - s + k) =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FErrorParticleCount definition511Class - s) *
          (definition48InverseFactorialReal k *
            boundary.orbitValue permutation) := by
  exact boundary.toOrbitFactorialCollapseData.fixedAmbient_eq_permutationAverage
    boundary.orbitValue boundary.toOrbitFactorialCollapseData_orbitNumerator

end Definition538PhysicalErrorTailOrbitCovarianceBoundaryData

end

end Boltzmann.HardSphere
