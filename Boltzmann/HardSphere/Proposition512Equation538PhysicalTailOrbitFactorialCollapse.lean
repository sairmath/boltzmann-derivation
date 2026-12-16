module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalTailFactorialCollapse

/-!
# Orbit-average physical tail factorial collapse in equation (5.38)

Remark 5.13 states that the raw signed Penrose term is generally not constant
under permutations of the non-root particle labels.  Consequently the
factor `1 / (|M|_p-s)!` in equations (5.37)--(5.39) must remain as the
normalization of a finite permutation-orbit numerator; it cannot in general
be canceled against a constant residual term.

This file gives the corresponding finite combinatorial collapse for the
concrete coupled regular and signed exact-error placement values.  For every
admissible tail subset, an anchor and `Faithful` proof identify the honest
residual `tsum` with its fixed-carrier permutation sum.  The only covariance
hypothesis then identifies those complete permutation sums across tail
subsets with one common orbit numerator.  No individual placement term is
assumed constant.

Writing `q = |M|_p-s` and `n = q+k`, the ambient coefficient and the tail-
subset count give

`(1 / n!) * choose(n,q) * orbitNumerator
  = (1 / k!) * ((1 / q!) * orbitNumerator)`.

The parenthesized expression is the normalized orbit average that remains in
equation (5.38) and is interpreted by equation (5.34).  This module does not
identify it with a Definition-5.11 class term, prove the required physical
covariance or faithfulness, perform an integral--series interchange, or
construct the global equation-(5.39) boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped BigOperators

set_option maxHeartbeats 1000000

noncomputable section

/-! ## Regular orbit-average collapse -/

/-- Exact data needed to collapse the finite tail-subset family while
retaining the complete non-root permutation numerator.  In contrast with
`Definition538PhysicalRegularTailFactorialCollapseData`, no placement-term
constancy field appears. -/
structure Definition538PhysicalRegularTailOrbitFactorialCollapseData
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
  /-- The common numerator of the finite non-root permutation orbit. -/
  orbitNumerator : ℝ
  /-- A reference element of the fixed-cardinality tail-subset family. -/
  referenceSubset : Finset
    (Fin (definition537Definition511FParticleCount definition511Class - s + k))
  referenceSubset_mem :
    referenceSubset ∈ Finset.powersetCard
      (definition537Definition511FParticleCount definition511Class - s)
      (Finset.univ : Finset
        (Fin (definition537Definition511FParticleCount definition511Class - s + k)))
  /-- A concrete raw representative in every honest residual fiber. -/
  anchor : ∀ subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class,
    Definition537PhysicalRegularTailPlacementAnchor definition511Class subset
  /-- The strict residual quotient retains the full placement multiplicity. -/
  faithful : ∀ subset, (anchor subset).Faithful
  /-- Complete permutation numerators, rather than individual raw terms, are
  covariant across admissible tail subsets. -/
  permutationSum_eq_orbitNumerator : ∀ subset,
    (anchor subset).permutationSum
        (definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            subset⟩) =
      orbitNumerator

namespace Definition538PhysicalRegularTailOrbitFactorialCollapseData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511F
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalRegularRetainedConfigurationFamily
    (d := d) i definition511Class}
  {k : ℕ}

/-- The equation-(5.34) normalization of the retained permutation numerator. -/
def normalizedOrbitAverage
    (collapse : Definition538PhysicalRegularTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k) : ℝ :=
  definition48InverseFactorialReal
      (definition537Definition511FParticleCount definition511Class - s) *
    collapse.orbitNumerator

/-- Faithfulness converts the honest residual `tsum` to the full permutation
numerator, without a raw-term constancy assumption. -/
theorem residual_tsum_eq_orbitNumerator
    (collapse : Definition538PhysicalRegularTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      (definition537Definition511FParticleCount definition511Class - s + k)
      definition511Class) :
    (∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
      definition538PhysicalRegularCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FParticleCount definition511Class - s + k,
          subset⟩ placement) =
      collapse.orbitNumerator := by
  calc
    (∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
        definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            subset⟩ placement) =
        (collapse.anchor subset).permutationSum
          (definition538PhysicalRegularCoupledPlacementValue data i penrose
            definition511Class configurations
            ⟨definition537Definition511FParticleCount definition511Class - s + k,
              subset⟩) :=
      (collapse.anchor subset).tsum_eq_permutationSum
        (collapse.faithful subset)
        (definition538PhysicalRegularCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FParticleCount definition511Class - s + k,
            subset⟩)
    _ = collapse.orbitNumerator :=
      collapse.permutationSum_eq_orbitNumerator subset

/-- Exact equation-(5.37) coefficient collapse with the Remark-5.13 orbit
average retained. -/
theorem fixedAmbient_eq_inverseFactorial_mul_normalizedOrbitAverage
    (collapse : Definition538PhysicalRegularTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k) :
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FParticleCount definition511Class - s + k) =
      definition48InverseFactorialReal k * collapse.normalizedOrbitAverage := by
  let m := definition537Definition511FParticleCount definition511Class
  let n := m - s + k
  let q := m - s
  have q_le_n : q ≤ n := by
    dsimp [q, n]
    omega
  have constant : Definition537SubsetTermConstant
      (n := n) (m := m) (s := s)
      (fun _subset ↦ collapse.orbitNumerator) := by
    intro first _first_mem second _second_mem
    rfl
  calc
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n =
        ∑ subset : Definition537PhysicalRegularAdmissibleTailSubset n
            definition511Class,
          definition48InverseFactorialReal n *
            ∑' placement :
                Definition537PhysicalRegularTailPlacementFiber subset,
              definition538PhysicalRegularCoupledPlacementValue data i penrose
                definition511Class configurations ⟨n, subset⟩ placement := by
      rw [definition538PhysicalRegularCollapsedFixedAmbientTerm, tsum_fintype]
      apply Finset.sum_congr rfl
      intro subset _
      exact definition538PhysicalRegularCollapsedAmbientSubsetTerm_eq
        data i penrose definition511Class configurations ⟨n, subset⟩
    _ = ∑ subset : Definition537PhysicalRegularAdmissibleTailSubset n
            definition511Class,
          definition48InverseFactorialReal n * collapse.orbitNumerator := by
      apply Finset.sum_congr rfl
      intro subset _
      rw [collapse.residual_tsum_eq_orbitNumerator subset]
    _ = ∑ subset ∈ Finset.powersetCard q
            (Finset.univ : Finset (Fin n)),
          definition48InverseFactorialReal n * collapse.orbitNumerator := by
      rw [← Finset.sum_subtype
        (Finset.powersetCard q (Finset.univ : Finset (Fin n)))
        (fun _subset ↦ Iff.rfl)
        (fun _subset ↦
          definition48InverseFactorialReal n * collapse.orbitNumerator)]
    _ = (definition48InverseFactorialReal q *
            definition48InverseFactorialReal (n - q)) *
          collapse.orbitNumerator := by
      exact definition537_sum_inverseFactorialReal_mul_nonrootSubsetTerm
        (n := n) (m := m) (s := s)
        (fun _subset ↦ collapse.orbitNumerator)
        collapse.referenceSubset
        (by simpa [m, n, q] using collapse.referenceSubset_mem)
        constant collapse.s_le_particleCount q_le_n
    _ = definition48InverseFactorialReal k *
          collapse.normalizedOrbitAverage := by
      have complement_eq : n - q = k := by
        dsimp [n, q]
        omega
      rw [complement_eq]
      unfold normalizedOrbitAverage
      ring

end Definition538PhysicalRegularTailOrbitFactorialCollapseData

/-! ## Signed exact-error orbit-average collapse -/

/-- Signed exact-error analogue retaining the complete non-root permutation
numerator and its factorial average. -/
structure Definition538PhysicalErrorTailOrbitFactorialCollapseData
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
  orbitNumerator : ℝ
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
  permutationSum_eq_orbitNumerator : ∀ subset,
    (anchor subset).permutationSum
        (definition538PhysicalErrorCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
            subset⟩) =
      orbitNumerator

namespace Definition538PhysicalErrorTailOrbitFactorialCollapseData

variable {d s : ℕ} {parameters48 : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters48}
  {i : Fin parameters48.L}
  {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
  {definition511Class : Definition511FError
    (parameters48.definition57ParametersAt i) (i.1 + 1) s}
  {configurations : Definition538PhysicalErrorRetainedConfigurationFamily
    (d := d) i definition511Class}
  {k : ℕ}

/-- The signed exact-error permutation numerator with the printed
`1 / (|M|_p-s)!` normalization. -/
def normalizedOrbitAverage
    (collapse : Definition538PhysicalErrorTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k) : ℝ :=
  definition48InverseFactorialReal
      (definition537Definition511FErrorParticleCount definition511Class - s) *
    collapse.orbitNumerator

/-- The honest signed exact-error residual `tsum` is the retained permutation
numerator under explicit faithfulness. -/
theorem residual_tsum_eq_orbitNumerator
    (collapse : Definition538PhysicalErrorTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class) :
    (∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
      definition538PhysicalErrorCoupledPlacementValue data i penrose
        definition511Class configurations
        ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
          subset⟩ placement) =
      collapse.orbitNumerator := by
  calc
    (∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
        definition538PhysicalErrorCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
            subset⟩ placement) =
        (collapse.anchor subset).permutationSum
          (definition538PhysicalErrorCoupledPlacementValue data i penrose
            definition511Class configurations
            ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
              subset⟩) :=
      (collapse.anchor subset).tsum_eq_permutationSum
        (collapse.faithful subset)
        (definition538PhysicalErrorCoupledPlacementValue data i penrose
          definition511Class configurations
          ⟨definition537Definition511FErrorParticleCount definition511Class - s + k,
            subset⟩)
    _ = collapse.orbitNumerator :=
      collapse.permutationSum_eq_orbitNumerator subset

/-- Exact signed-error equation-(5.37) collapse with the orbit-average
factorial retained. -/
theorem fixedAmbient_eq_inverseFactorial_mul_normalizedOrbitAverage
    (collapse : Definition538PhysicalErrorTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k) :
    definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FErrorParticleCount definition511Class - s + k) =
      definition48InverseFactorialReal k * collapse.normalizedOrbitAverage := by
  let m := definition537Definition511FErrorParticleCount definition511Class
  let n := m - s + k
  let q := m - s
  have q_le_n : q ≤ n := by
    dsimp [q, n]
    omega
  have constant : Definition537SubsetTermConstant
      (n := n) (m := m) (s := s)
      (fun _subset ↦ collapse.orbitNumerator) := by
    intro first _first_mem second _second_mem
    rfl
  calc
    definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations n =
        ∑ subset : Definition537PhysicalErrorAdmissibleTailSubset n
            definition511Class,
          definition48InverseFactorialReal n *
            ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
              definition538PhysicalErrorCoupledPlacementValue data i penrose
                definition511Class configurations ⟨n, subset⟩ placement := by
      rw [definition538PhysicalErrorCollapsedFixedAmbientTerm, tsum_fintype]
      apply Finset.sum_congr rfl
      intro subset _
      exact definition538PhysicalErrorCollapsedAmbientSubsetTerm_eq
        data i penrose definition511Class configurations ⟨n, subset⟩
    _ = ∑ subset : Definition537PhysicalErrorAdmissibleTailSubset n
            definition511Class,
          definition48InverseFactorialReal n * collapse.orbitNumerator := by
      apply Finset.sum_congr rfl
      intro subset _
      rw [collapse.residual_tsum_eq_orbitNumerator subset]
    _ = ∑ subset ∈ Finset.powersetCard q
            (Finset.univ : Finset (Fin n)),
          definition48InverseFactorialReal n * collapse.orbitNumerator := by
      rw [← Finset.sum_subtype
        (Finset.powersetCard q (Finset.univ : Finset (Fin n)))
        (fun _subset ↦ Iff.rfl)
        (fun _subset ↦
          definition48InverseFactorialReal n * collapse.orbitNumerator)]
    _ = (definition48InverseFactorialReal q *
            definition48InverseFactorialReal (n - q)) *
          collapse.orbitNumerator := by
      exact definition537_sum_inverseFactorialReal_mul_nonrootSubsetTerm
        (n := n) (m := m) (s := s)
        (fun _subset ↦ collapse.orbitNumerator)
        collapse.referenceSubset
        (by simpa [m, n, q] using collapse.referenceSubset_mem)
        constant collapse.s_le_particleCount q_le_n
    _ = definition48InverseFactorialReal k *
          collapse.normalizedOrbitAverage := by
      have complement_eq : n - q = k := by
        dsimp [n, q]
        omega
      rw [complement_eq]
      unfold normalizedOrbitAverage
      ring

end Definition538PhysicalErrorTailOrbitFactorialCollapseData

end

end Boltzmann.HardSphere
