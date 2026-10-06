module

public import Boltzmann.HardSphere.Section5FullQuotientTailIntegrals

/-!
# Original placement fibers carry the complete full marginal terms

Read each original strict placement as its complete full retained term;
the complementary nonfull branch contributes zero. Fullness is unchanged
by the original ambient action, so the proved actual tail normalization
descends to the existing placement-fiber equivalences without a coverage
or same-output pointwise covariance assumption.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal
noncomputable section

/-- Full ends are unchanged by the original physical quotient action. -/
theorem retainedClassIsFull_normalize_iff {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass N ell s parameters)
    (sigma : Equiv.Perm ℕ) (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    retainedClassIsFull (retained.normalize sigma admissible) ↔ retainedClassIsFull retained := by
  refine Quotient.inductionOn retained ?_
  intro representative
  exact Iff.rfl

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The complete full regular term on the original placement carrier,
with zero contribution from placements whose ends are not full. -/
def fullRegularPlacementTerm {cls : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n cls}
    (placement : Definition537PhysicalRegularTailPlacementFiber subset)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (output : Definition51FullConfiguration d (s + n)) : ℝ :=
  if full : retainedClassIsFull placement.1.1.1 then
    fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau
      ⟨placement.1.1.1, placement.1.1.2, full⟩ density output
  else 0

/-- The own full error majorant on the original placement carrier. -/
def fullErrorPlacementTerm {cls : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n cls}
    (placement : Definition537PhysicalErrorTailPlacementFiber subset)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (output : Definition51FullConfiguration d (s + n)) : ℝ :=
  if full : retainedClassIsFull placement.1.1.1 then
    fullErrorRetainedComplementMajorant ⟨placement.1.1.1, placement.1.1.2, full⟩ hd positive tau density output
  else 0

/-- The original regular placement-fiber normalization preserves its
complete integrated term for symmetric input, including the zero branch. -/
theorem ae_fullRegularPlacementTailIntegral_normalize {cls : Definition511F parameters ell s}
    (first second : Definition537PhysicalRegularAdmissibleTailSubset n cls)
    (placement : Definition537PhysicalRegularTailPlacementFiber first) :
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ initial, density (fun label => initial (admissible.toParticleLabelPerm label)) = density initial) →
      (∫ tail : Configuration d n,
        fullRegularPlacementTerm (s_le_N := s_le_N) two hd positive tau placement density (actualTailAppend head tail)) =
        ∫ tail : Configuration d n,
          fullRegularPlacementTerm (s_le_N := s_le_N) two hd positive tau
            (definition537PhysicalRegularTailPlacementFiberNormalize first second placement) density
            (actualTailAppend head tail) := by
  let sigma := definition537TailSubsetNormalizationNatPermutation s first second
  let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
  have fullness : retainedClassIsFull
      (definition537PhysicalRegularTailPlacementFiberNormalize first second placement).1.1.1 ↔
        retainedClassIsFull placement.1.1.1 :=
    retainedClassIsFull_normalize_iff placement.1.1.1 sigma admissible
  by_cases full : retainedClassIsFull placement.1.1.1
  · have targetFull := fullness.mpr full
    have sameRetained : fullRegularRetainedNormalize sigma admissible
        ⟨placement.1.1.1, placement.1.1.2, full⟩ =
        ⟨(definition537PhysicalRegularTailPlacementFiberNormalize first second placement).1.1.1,
          (definition537PhysicalRegularTailPlacementFiberNormalize first second placement).1.1.2, targetFull⟩ :=
      Subtype.ext rfl
    filter_upwards [ae_fullRegularTailIntegral_eq_of_symmetric (s_le_N := s_le_N) two hd positive tau first second
      ⟨placement.1.1.1, placement.1.1.2, full⟩ (congrArg Subtype.val placement.2)] with head transport
    intro density symmetric
    simp only [fullRegularPlacementTerm, dite_eq_left full, dite_eq_left targetFull]
    rw [← sameRetained]
    exact transport density symmetric
  · have targetNotFull := fun targetFull => full (fullness.mp targetFull)
    filter_upwards [] with head
    intro density _symmetric
    simp only [fullRegularPlacementTerm, dite_eq_right full, dite_eq_right targetNotFull, integral_zero]

/-- The original error placement-fiber normalization preserves the full
integrated actual majorant, with no actual-image restriction. -/
theorem ae_fullErrorPlacementTailIntegral_normalize {cls : Definition511FError parameters ell s}
    (first second : Definition537PhysicalErrorAdmissibleTailSubset n cls)
    (placement : Definition537PhysicalErrorTailPlacementFiber first) :
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ initial, density (fun label => initial (admissible.toParticleLabelPerm label)) = density initial) →
      (∫ tail : Configuration d n,
        fullErrorPlacementTerm hd positive tau placement density (actualTailAppend head tail)) =
        ∫ tail : Configuration d n,
          fullErrorPlacementTerm hd positive tau
            (definition537PhysicalErrorTailPlacementFiberNormalize first second placement) density
            (actualTailAppend head tail) := by
  let sigma := definition537TailSubsetNormalizationNatPermutation s first second
  let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
  have fullness : retainedClassIsFull
      (definition537PhysicalErrorTailPlacementFiberNormalize first second placement).1.1.1 ↔
        retainedClassIsFull placement.1.1.1 :=
    retainedClassIsFull_normalize_iff placement.1.1.1 sigma admissible
  by_cases full : retainedClassIsFull placement.1.1.1
  · have targetFull := fullness.mpr full
    have sameRetained : fullErrorRetainedNormalize
        ⟨placement.1.1.1, placement.1.1.2, full⟩ sigma admissible =
        ⟨(definition537PhysicalErrorTailPlacementFiberNormalize first second placement).1.1.1,
          (definition537PhysicalErrorTailPlacementFiberNormalize first second placement).1.1.2, targetFull⟩ :=
      Subtype.ext rfl
    filter_upwards [ae_fullErrorTailIntegral_eq_of_symmetric hd positive tau first second
      ⟨placement.1.1.1, placement.1.1.2, full⟩] with head transport
    intro density symmetric
    simp only [fullErrorPlacementTerm, dite_eq_left full, dite_eq_left targetFull]
    rw [← sameRetained]
    exact transport density symmetric
  · have targetNotFull := fun targetFull => full (fullness.mp targetFull)
    filter_upwards [] with head
    intro density _symmetric
    simp only [fullErrorPlacementTerm, dite_eq_right full, dite_eq_right targetNotFull, integral_zero]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
