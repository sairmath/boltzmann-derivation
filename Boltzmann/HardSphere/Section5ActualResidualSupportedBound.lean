module

public import Boltzmann.HardSphere.Section5ActualErrorSplit
public import Boltzmann.HardSphere.Section5ActualResidualSupportCount

/-!
# The actual second error has its supported literal class bound

The actual regular and error residuals vanish when their original physical
placement anchor is absent. Rewrite their complete class sums as sums over
exactly those anchor-supported classes before applying the established
coefficient-one class estimates. Nonfull branches inside this support may
still vanish; they are harmless overcounts.

The result bounds the unchanged `actualNextErrorTwo`. Every retained term
keeps its own particle count, epsilon exponent, and original residual L1
integral. Uniform residual-family norms, class counting and small-epsilon
absorption remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualSupportedBound

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5ActualResidualPropagationBound Section5ActualErrorSplit
open Boltzmann.HardSphere.Section5ActualResidualSupportCount
open scoped BigOperators

noncomputable section

private theorem supported_regular_bound
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ)
    (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (fun head : Configuration d s =>
      ∑' cls : Definition511F parameters ell s,
        actualRegularClassPropagatedResidual two hd positive tau cls residual head) ∧
      (∫ head : Configuration d s, |∑' cls : Definition511F parameters ell s,
        actualRegularClassPropagatedResidual two hd positive tau cls residual head|) ≤
        ∑' cls : ActualRegularResidualSupport parameters ell s,
          epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls.1 - s) : ℕ) : ℤ)) *
            ∫ initial : Configuration d (definition537Definition511FParticleCount cls.1),
              |residual (definition537Definition511FParticleCount cls.1) initial| := by
  letI : Finite (Definition511F parameters ell s) := definition511F_finite
  letI : Fintype (ActualRegularResidualSupport parameters ell s) := Fintype.ofFinite _
  have supportedRead (head : Configuration d s) :
      (∑' cls : Definition511F parameters ell s,
        actualRegularClassPropagatedResidual two hd positive tau cls residual head) =
      ∑' cls : ActualRegularResidualSupport parameters ell s,
        actualRegularClassPropagatedResidual two hd positive tau cls.1 residual head := by
    symm
    apply tsum_subtype_eq_of_support_subset
      (f := fun cls : Definition511F parameters ell s =>
        actualRegularClassPropagatedResidual two hd positive tau cls residual head)
      (s := {cls | Nonempty (Definition537PhysicalRegularTailPlacementAnchor cls
        (definition537PhysicalRegularNormalizedAdmissibleTailSubset
          (definition537Definition511FParticleCount cls - s) cls le_rfl))})
    intro cls nonzero
    by_contra absent
    have zero : actualRegularClassPropagatedResidual two hd positive tau cls residual head = 0 := by
      unfold actualRegularClassPropagatedResidual
      exact dite_eq_right absent
    exact nonzero zero
  have each (cls : ActualRegularResidualSupport parameters ell s) :=
    actualRegularClassPropagatedResidual_L1_bound two hd positive tau cls.1
      f0 finite residual inputL1
  simp only [supportedRead, tsum_fintype]
  have sumL1 := integrable_finsetSum Finset.univ (fun cls _ => (each cls).1)
  refine ⟨sumL1, ?_⟩
  calc
    _ ≤ ∫ head : Configuration d s,
        ∑ cls : ActualRegularResidualSupport parameters ell s,
          |actualRegularClassPropagatedResidual two hd positive tau cls.1 residual head| :=
      integral_mono sumL1.abs
        (integrable_finsetSum Finset.univ (fun cls _ => (each cls).1.abs))
        (fun head => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ cls : ActualRegularResidualSupport parameters ell s,
        ∫ head, |actualRegularClassPropagatedResidual two hd positive tau cls.1 residual head| :=
      integral_finsetSum _ (fun cls _ => (each cls).1.abs)
    _ ≤ _ := Finset.sum_le_sum (fun cls _ => (each cls).2)

private theorem supported_error_bound
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (capPositive : 1 ≤ parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ)
    (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (actualErrorResidualBudget (parameters := parameters)
      (ell := ell) (s := s) hd positive tau residual) ∧
      (∫ head : Configuration d s,
        actualErrorResidualBudget (parameters := parameters) (ell := ell) hd positive tau residual head) ≤
        ∑' cls : ActualErrorResidualSupport parameters ell s,
          epsilon ^ (-(((d - 1) * (definition537Definition511FErrorParticleCount cls.1 - s) : ℕ) : ℤ)) *
            ∫ initial : Configuration d (definition537Definition511FErrorParticleCount cls.1),
              |residual (definition537Definition511FErrorParticleCount cls.1) initial| := by
  letI : Finite (Definition511FError parameters ell s) := definition511FError_finite
  letI : Fintype (ActualErrorResidualSupport parameters ell s) := Fintype.ofFinite _
  have supportedRead (head : Configuration d s) :
      (∑' cls : Definition511FError parameters ell s,
        (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal) =
      ∑' cls : ActualErrorResidualSupport parameters ell s,
        (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls.1 residual head).toReal := by
    symm
    apply tsum_subtype_eq_of_support_subset
      (f := fun cls : Definition511FError parameters ell s =>
        (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal)
      (s := {cls | Nonempty (Definition537PhysicalErrorTailPlacementAnchor cls
        (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
          (definition537Definition511FErrorParticleCount cls - s) cls le_rfl))})
    intro cls nonzero
    by_contra absent
    change ¬ Nonempty (Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)) at absent
    have zero : (actualErrorClassPropagatedAbsoluteResidual hd positive tau cls residual head).toReal = 0 := by
      rw [actualErrorClassPropagatedAbsoluteResidual, dite_eq_right absent, ENNReal.toReal_zero]
    exact nonzero zero
  have each (cls : ActualErrorResidualSupport parameters ell s) :=
    actualErrorClassPropagatedAbsoluteResidual_L1_bound hd positive tau cls.1
      capPositive f0 finite residual inputL1
  unfold actualErrorResidualBudget
  simp only [supportedRead, tsum_fintype]
  refine ⟨integrable_finsetSum Finset.univ (fun cls _ => (each cls).1), ?_⟩
  rw [integral_finsetSum _ (fun cls _ => (each cls).1)]
  exact Finset.sum_le_sum (fun cls _ => (each cls).2)

/-- The unchanged second error is L1 and is bounded by only its actual
anchor-supported regular and error classes. Each class retains its own
original particle count and residual integral; no counting coefficient or
uniform residual norm is supplied as a premise. -/
theorem actualNextErrorTwo_supported_L1_bound
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (residual : ∀ N, Configuration d N → ℝ)
    (inputL1 : ∀ N, Integrable (residual N)) :
    Integrable (actualNextErrorTwo (ell := ell) (s := s) two hd positive tau residual) ∧
      (∫ head : Configuration d s,
        |actualNextErrorTwo (ell := ell) two hd positive tau residual head|) ≤
        (∑' cls : ActualRegularResidualSupport parameters ell s,
          epsilon ^ (-(((d - 1) * (definition537Definition511FParticleCount cls.1 - s) : ℕ) : ℤ)) *
            ∫ initial : Configuration d (definition537Definition511FParticleCount cls.1),
              |residual (definition537Definition511FParticleCount cls.1) initial|) +
        (∑' cls : ActualErrorResidualSupport parameters ell s,
          epsilon ^ (-(((d - 1) * (definition537Definition511FErrorParticleCount cls.1 - s) : ℕ) : ℤ)) *
            ∫ initial : Configuration d (definition537Definition511FErrorParticleCount cls.1),
              |residual (definition537Definition511FErrorParticleCount cls.1) initial|) := by
  have regular := supported_regular_bound (ell := ell) (s := s)
    two hd positive tau f0 finite residual inputL1
  have errors := supported_error_bound (ell := ell) (s := s) hd positive tau
    (by omega : 1 ≤ parameters.Lambda) f0 finite residual inputL1
  have nonnegative (head : Configuration d s) :
      0 ≤ actualNextErrorTwo (ell := ell) two hd positive tau residual head := by
    unfold actualNextErrorTwo actualErrorResidualBudget
    exact add_nonneg (abs_nonneg _) (tsum_nonneg (fun _ => ENNReal.toReal_nonneg))
  refine ⟨regular.1.abs.add errors.1, ?_⟩
  simp_rw [abs_of_nonneg (nonnegative _)]
  change (∫ head : Configuration d s,
    |∑' cls : Definition511F parameters ell s,
      actualRegularClassPropagatedResidual two hd positive tau cls residual head| +
        actualErrorResidualBudget (parameters := parameters) (ell := ell) hd positive tau residual head) ≤ _
  rw [integral_add regular.1.abs errors.1]
  exact add_le_add regular.2 errors.2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualSupportedBound
