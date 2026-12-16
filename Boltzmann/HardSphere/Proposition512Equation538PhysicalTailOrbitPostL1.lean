module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalTailOrbitFactorialCollapse
public import Boltzmann.HardSphere.Remark513Equation534OrbitSum

/-!
# Permutation-average form of the physical tail collapse

The orbit-average factorial collapse for equation (5.38) leaves the complete
non-root permutation numerator as abstract data.  This file expands that
numerator into a finite sum indexed by the exact Remark-5.13 permutation
carrier of the chosen normalized Definition-5.11 representative.

For `q = |M|_p-s`, the resulting fixed-ambient term is

`sum sigma, (1 / q!) * ((1 / k!) * orbitValue sigma)`.

Thus the factor `1 / q!` remains attached to the nonconstant permutation
orbit and `1 / k!` is the shifted grand-canonical coefficient.  The theorems
are finite algebraic consequences of a supplied numerator identification.
They do not construct the physical covariance needed for that identification,
identify the orbit values with equation-(5.32) terms, perform an integral--
series interchange, or construct the global equation-(5.39) boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Regular permutation average -/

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

/-- Expansion of the normalized orbit numerator into the finite permutation
average of the chosen normalized representative. -/
theorem normalizedOrbitAverage_eq_permutationAverage
    (collapse : Definition538PhysicalRegularTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k)
    (orbitValue : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters48.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1 → ℝ)
    (numerator_eq : collapse.orbitNumerator = ∑ permutation, orbitValue permutation) :
    collapse.normalizedOrbitAverage =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FParticleCount definition511Class - s) *
          orbitValue permutation := by
  rw [normalizedOrbitAverage, numerator_eq, Finset.mul_sum]

/-- Equation-(5.38) fixed-ambient coefficient written as a finite permutation
average with the shifted `1 / k!` coefficient inside each summand. -/
theorem fixedAmbient_eq_permutationAverage
    (collapse : Definition538PhysicalRegularTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k)
    (orbitValue : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters48.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1 → ℝ)
    (numerator_eq : collapse.orbitNumerator = ∑ permutation, orbitValue permutation) :
    definition538PhysicalRegularCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FParticleCount definition511Class - s + k) =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FParticleCount definition511Class - s) *
          (definition48InverseFactorialReal k * orbitValue permutation) := by
  rw [collapse.fixedAmbient_eq_inverseFactorial_mul_normalizedOrbitAverage,
    collapse.normalizedOrbitAverage_eq_permutationAverage orbitValue numerator_eq,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro permutation _
  ring

end Definition538PhysicalRegularTailOrbitFactorialCollapseData

/-! ## Signed exact-error permutation average -/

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

/-- Signed exact-error expansion of the normalized orbit numerator.  This is
not an unsigned upper-error or actual recurrence-error statement. -/
theorem normalizedOrbitAverage_eq_permutationAverage
    (collapse : Definition538PhysicalErrorTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k)
    (orbitValue : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters48.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1 → ℝ)
    (numerator_eq : collapse.orbitNumerator = ∑ permutation, orbitValue permutation) :
    collapse.normalizedOrbitAverage =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FErrorParticleCount definition511Class - s) *
          orbitValue permutation := by
  rw [normalizedOrbitAverage, numerator_eq, Finset.mul_sum]

/-- Signed exact-error fixed-ambient coefficient in finite permutation-average
form.  No identification with the actual equation-(5.17) error is made. -/
theorem fixedAmbient_eq_permutationAverage
    (collapse : Definition538PhysicalErrorTailOrbitFactorialCollapseData
      data i penrose definition511Class configurations k)
    (orbitValue : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters48.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1 → ℝ)
    (numerator_eq : collapse.orbitNumerator = ∑ permutation, orbitValue permutation) :
    definition538PhysicalErrorCollapsedFixedAmbientTerm data i penrose
        definition511Class configurations
        (definition537Definition511FErrorParticleCount definition511Class - s + k) =
      ∑ permutation,
        definition48InverseFactorialReal
            (definition537Definition511FErrorParticleCount definition511Class - s) *
          (definition48InverseFactorialReal k * orbitValue permutation) := by
  rw [collapse.fixedAmbient_eq_inverseFactorial_mul_normalizedOrbitAverage,
    collapse.normalizedOrbitAverage_eq_permutationAverage orbitValue numerator_eq,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro permutation _
  ring

end Definition538PhysicalErrorTailOrbitFactorialCollapseData

end

end Boltzmann.HardSphere
