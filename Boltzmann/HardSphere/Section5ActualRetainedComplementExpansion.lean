module

public import Boltzmann.HardSphere.Section5ActualRetainedImage
public import Boltzmann.HardSphere.Section5ActualErrorFiberBound

/-!
# Actual retained-only expansion after complete complement collapse

The original pair sum is grouped by its original printed retained image.
Every regular inner fiber is the complete complementary truncated operator;
the error fibers are bounded by that same operator after absolute value.
The original error term and its coefficient are preserved. The outer image
is explicit: no unsupported claim of broad retained-carrier coverage is made.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- The intrinsic regular retained factor followed by complete complement dynamics. -/
def actualRetainedComplementRegularTerm
    (retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  let pair := actualRetainedImageRepresentative two retained
  let split := actualRealizedPairSplit two pair
  if regular : actualRealizedPairIsRegular two pair then
    retainedActualPenroseOperator hd positive tau split regular
      (phaseFiberSumReal (actualSubsetExtendedFlow (discardedCanonicalCMolecule split).particleSet
        hd positive parameters.Lambda parameters.Gamma tau.1) density) output
  else 0

/-- The full chronological unsigned retained bound followed by complement dynamics. -/
def actualRetainedComplementErrorMajorant
    (retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  let pair := actualRetainedImageRepresentative two retained
  let split := actualRealizedPairSplit two pair
  if actualRealizedPairIsRegular two pair then 0
  else retainedCanonicalUnsignedOperator hd positive tau split
    (phaseFiberSumReal (actualSubsetExtendedFlow (discardedCanonicalCMolecule split).particleSet
      hd positive parameters.Lambda parameters.Gamma tau.1) (fun initial => |density initial|)) output

/-- Simultaneous regular collapse and error bound, before every original
retained-image index and every signed density on one output conull set. -/
theorem ae_actualRetainedImage_fiber_collapse (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two)
        (density : Definition51FullConfiguration d N → ℝ),
        (∑' other : ActualRetainedFiber two (actualRetainedImageRepresentative two retained),
          actualOwnCRegularPairTerm hd positive two tau other.1 density output) =
            actualRetainedComplementRegularTerm hd positive two tau retained density output ∧
        (∑' other : ActualRetainedFiber two (actualRetainedImageRepresentative two retained),
          actualOwnCErrorPairMajorant hd positive two tau other.1 density output) ≤
            actualRetainedComplementErrorMajorant hd positive two tau retained density output := by
  letI := actualRetainedImage_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  apply ae_all_iff.mpr
  intro retained
  let pair := actualRetainedImageRepresentative two retained
  have regimes (other : ActualRetainedFiber two pair) :
      actualRealizedPairIsRegular two other.1 ↔ actualRealizedPairIsRegular two pair := by
    rw [← actualPairRetainedClass_regular_iff, ← actualPairRetainedClass_regular_iff, other.2]
  by_cases regular : actualRealizedPairIsRegular two (actualRetainedImageRepresentative two retained)
  · filter_upwards [ae_actualRegularFiber_sum_eq_retained_complement two pair hd positive tau regular ellPositive]
      with output collapse
    intro density
    refine ⟨?_, ?_⟩
    · simpa only [actualRetainedComplementRegularTerm, dite_eq_left regular] using collapse density
    · have zero : ∀ other : ActualRetainedFiber two pair,
          actualOwnCErrorPairMajorant hd positive two tau other.1 density output = 0 := by
        intro other
        exact ite_eq_left ((regimes other).mpr regular)
      simp only [zero, tsum_zero, actualRetainedComplementErrorMajorant, ite_eq_left regular, le_refl]
  · filter_upwards [ae_actualErrorFiber_majorant_sum_le_retained_complement two pair hd positive tau regular]
      with output bound
    intro density
    refine ⟨?_, ?_⟩
    · have zero : ∀ other : ActualRetainedFiber two pair,
          actualOwnCRegularPairTerm hd positive two tau other.1 density output = 0 := by
        intro other
        exact dite_eq_right (fun active => regular ((regimes other).mp active))
      simp only [zero, tsum_zero, actualRetainedComplementRegularTerm, dite_eq_right regular]
    · simpa only [actualRetainedComplementErrorMajorant, ite_eq_right regular] using bound density

/-- The complete actual regular pair sum has now collapsed to a retained-only
sum with actual complementary dynamics, and the ORIGINAL error sum obeys
the corresponding retained-only unsigned bound. All summation carriers,
raw fibers and fixed root markings are the original proved ones. -/
theorem ae_actualTruncatedOperator_eq_retained_complement_plus_error (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            (∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
              actualRetainedComplementRegularTerm hd positive two tau retained density output) +
            ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
              actualErrorPairTerm hd positive two tau pair density output ∧
        |∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
          actualErrorPairTerm hd positive two tau pair density output| ≤
          ∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
            actualRetainedComplementErrorMajorant hd positive two tau retained density output := by
  letI := actualRetainedImage_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  filter_upwards [ae_actualTruncatedOperator_eq_ownC_regular_plus_error (ell := ell) (s_le_N := s_le_N)
    hd positive two tau ellPositive, ae_actualRetainedImage_fiber_collapse (ell := ell) (s_le_N := s_le_N)
      hd positive two tau ellPositive] with output expansion fibers
  intro density
  have regularSum :
      (∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
        actualOwnCRegularPairTerm hd positive two tau pair density output) =
      ∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
        actualRetainedComplementRegularTerm hd positive two tau retained density output := by
    rw [actualPair_sum_eq_retained_sum]
    exact tsum_congr (fun retained => (fibers retained density).1)
  have majorant :
      (∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
        actualOwnCErrorPairMajorant hd positive two tau pair density output) ≤
      ∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
        actualRetainedComplementErrorMajorant hd positive two tau retained density output := by
    rw [actualPair_sum_eq_retained_sum]
    exact Summable.tsum_le_tsum (fun retained => (fibers retained density).2) Summable.of_finite Summable.of_finite
  exact ⟨by rw [← regularSum]; exact (expansion density).1, (expansion density).2.trans majorant⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
