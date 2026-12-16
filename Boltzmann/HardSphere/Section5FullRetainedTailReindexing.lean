module

public import Boltzmann.HardSphere.Section5FullSubsetTailCovariance

/-!
# Reindex the complete actual full marginal sums by original tail fibers

Compose the existing physical regular fiber equivalences. The complete full
quotient embeds into the broad physical quotient; its zero extension is
supported exactly on that image. Finite original carriers justify the two
sigma sums. This changes summation coordinates only, without interchanging
an integral and a series.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {ell s n : ℕ} {parameters : Definition57Parameters}

/-- The regular counterpart of the existing exact-error tail equivalence,
composed directly from the two existing original fiber equivalences. -/
def physicalRegularRetainedTailEquiv :
    Definition510Equation517PhysicalRegularRetainedClass (s + n) ell s parameters ≃
      Σ cls : Definition511F parameters ell s,
        Σ subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
          Definition537PhysicalRegularTailPlacementFiber subset :=
  (definition510Equation517PhysicalRegularRetainedDefinition511FiberEquiv (s + n) ell s parameters).trans
    (Equiv.sigmaCongrRight fun cls => definition537PhysicalRegularDefinition511TailFiberEquiv n cls)

/-- Exact coefficient-one reindexing of any complete full regular scalar
sum into the original Definition-5.11/subset/placement coordinates. -/
theorem tsum_fullRegular_eq_tailSigma
    (term : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters) → ℝ) :
    (∑' retained, term retained) =
      ∑' cls : Definition511F parameters ell s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
          ∑' placement : Definition537PhysicalRegularTailPlacementFiber subset,
            if full : retainedClassIsFull placement.1.1.1 then
              term ⟨placement.1.1.1, placement.1.1.2, full⟩ else 0 := by
  letI : Finite (Definition511F parameters ell s) := definition511F_finite
  letI (cls : Definition511F parameters ell s) (subset : Definition537PhysicalRegularAdmissibleTailSubset n cls) :=
    definition537PhysicalRegularTailPlacementFiber_finite subset
  let e := physicalRegularRetainedTailEquiv (n := n) (ell := ell) (s := s) (parameters := parameters)
  let value (retained : Definition510Equation517PhysicalRegularRetainedClass (s + n) ell s parameters) : ℝ :=
    if full : retainedClassIsFull retained.1 then term ⟨retained.1, retained.2, full⟩ else 0
  let forget (retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters)) :
      Definition510Equation517PhysicalRegularRetainedClass (s + n) ell s parameters := ⟨retained.1, retained.2.1⟩
  have injective : Function.Injective forget := by
    intro first second same
    apply Subtype.ext
    exact congrArg (fun retained : Definition510Equation517PhysicalRegularRetainedClass (s + n) ell s parameters => retained.1) same
  have extension : (∑' retained, term retained) = ∑' retained, value retained := by
    have identity := Function.Injective.tsum_eq injective (f := value) (by
      intro retained nonzero
      have full : retainedClassIsFull retained.1 := by
        by_contra missing
        exact nonzero (dite_eq_right missing)
      exact ⟨⟨retained.1, retained.2, full⟩, rfl⟩)
    calc
      _ = ∑' retained, value (forget retained) := by
        apply tsum_congr
        intro retained
        simp only [value, forget, dite_eq_left retained.2.2]
      _ = _ := identity
  rw [extension, ← e.symm.tsum_eq value]
  have sumAll : Summable (fun indexed => value (e.symm indexed)) := Summable.of_finite
  rw [sumAll.tsum_sigma]
  apply tsum_congr
  intro cls
  have sumRow : Summable (fun indexed => value (e.symm ⟨cls, indexed⟩)) := Summable.of_finite
  rw [sumRow.tsum_sigma]
  rfl

/-- Exact coefficient-one reindexing of the complete full error scalar
sum, reusing the existing original error tail equivalence. -/
theorem tsum_fullError_eq_tailSigma
    (term : FullErrorRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters) → ℝ) :
    (∑' retained, term retained) =
      ∑' cls : Definition511FError parameters ell s,
        ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
          ∑' placement : Definition537PhysicalErrorTailPlacementFiber subset,
            if full : retainedClassIsFull placement.1.1.1 then
              term ⟨placement.1.1.1, placement.1.1.2, full⟩ else 0 := by
  letI : Finite (Definition511FError parameters ell s) := definition511FError_finite
  letI (cls : Definition511FError parameters ell s) (subset : Definition537PhysicalErrorAdmissibleTailSubset n cls) :=
    definition537PhysicalErrorTailPlacementFiber_finite subset
  let e := definition537PhysicalActualErrorRetainedTailEquiv n ell s parameters
  let value (retained : Definition510Equation517PhysicalErrorRetainedClass (s + n) ell s parameters) : ℝ :=
    if full : retainedClassIsFull retained.1 then term ⟨retained.1, retained.2, full⟩ else 0
  let forget (retained : FullErrorRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters)) :
      Definition510Equation517PhysicalErrorRetainedClass (s + n) ell s parameters := ⟨retained.1, retained.2.1⟩
  have injective : Function.Injective forget := by
    intro first second same
    apply Subtype.ext
    exact congrArg (fun retained : Definition510Equation517PhysicalErrorRetainedClass (s + n) ell s parameters => retained.1) same
  have extension : (∑' retained, term retained) = ∑' retained, value retained := by
    have identity := Function.Injective.tsum_eq injective (f := value) (by
      intro retained nonzero
      have full : retainedClassIsFull retained.1 := by
        by_contra missing
        exact nonzero (dite_eq_right missing)
      exact ⟨⟨retained.1, retained.2, full⟩, rfl⟩)
    calc
      _ = ∑' retained, value (forget retained) := by
        apply tsum_congr
        intro retained
        simp only [value, forget, dite_eq_left retained.2.2]
      _ = _ := identity
  rw [extension, ← e.symm.tsum_eq value]
  have sumAll : Summable (fun indexed => value (e.symm indexed)) := Summable.of_finite
  rw [sumAll.tsum_sigma]
  apply tsum_congr
  intro cls
  have sumRow : Summable (fun indexed => value (e.symm ⟨cls, indexed⟩)) := Summable.of_finite
  rw [sumRow.tsum_sigma]
  rfl

variable {d : ℕ} {s_le_N : s ≤ s + n} (two : 2 ≤ parameters.Lambda)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s)

/-- The original complete full regular marginal sum has exactly the
Definition-5.11 subset aggregates used in the actual normalization formula. -/
theorem fullRegular_marginalSum_eq_subsetSum :
    (∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      ∫ tail : Configuration d n,
        fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density
          (actualTailAppend head tail)) =
      ∑' cls : Definition511F parameters ell s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
          fullRegularSubsetTailIntegral (s_le_N := s_le_N) two hd positive tau subset density head := by
  rw [tsum_fullRegular_eq_tailSigma]
  apply tsum_congr
  intro cls
  apply tsum_congr
  intro subset
  apply tsum_congr
  intro placement
  by_cases full : retainedClassIsFull placement.1.1.1
  · simp only [fullRegularPlacementTerm, dite_eq_left full]
  · simp only [fullRegularPlacementTerm, dite_eq_right full, integral_zero]

/-- The complete full error marginal majorant has exactly the original
Definition-5.11 subset and honest placement coordinates. -/
theorem fullError_marginalSum_eq_subsetSum :
    (∑' retained : FullErrorRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      ∫ tail : Configuration d n,
        fullErrorRetainedComplementMajorant retained hd positive tau density (actualTailAppend head tail)) =
      ∑' cls : Definition511FError parameters ell s,
        ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
          fullErrorSubsetTailIntegral hd positive tau subset density head := by
  rw [tsum_fullError_eq_tailSigma]
  apply tsum_congr
  intro cls
  apply tsum_congr
  intro subset
  apply tsum_congr
  intro placement
  by_cases full : retainedClassIsFull placement.1.1.1
  · simp only [fullErrorPlacementTerm, dite_eq_left full]
  · simp only [fullErrorPlacementTerm, dite_eq_right full, integral_zero]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
