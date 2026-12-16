module

public import Boltzmann.HardSphere.Section5ActualRealizedPairFactors

/-!
# Actual regular/error expansion on the complete realized pair image

The actual truncated dynamics is the sum of the constructed regular
retained/discarded factors plus the original error terms. The entire error
sum is bounded by the actual unsigned retained/discarded operators. All
sums retain the original pair image; complementary C-dynamics summation
and passage to the broader printed pair carrier remain separate steps.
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

/-- The regular factor on its exact original pair carrier. -/
def actualRegularPairTerm
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if regular : actualRealizedPairIsRegular two pair then
    retainedActualPenroseOperator hd positive tau (actualRealizedPairSplit two pair) regular
      (actualRealizedPairDiscardedOperator two hd positive tau pair density) output
  else 0

/-- The original complete error term, without altering its raw source fiber. -/
def actualErrorPairTerm
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if actualRealizedPairIsRegular two pair then 0
  else physicalFullRealizedPairOperator hd positive two tau pair density output

/-- The complete actual unsigned retained/discarded error majorant. -/
def actualErrorPairMajorant
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if actualRealizedPairIsRegular two pair then 0
  else retainedCanonicalUnsignedOperator hd positive tau (actualRealizedPairSplit two pair)
    (actualRealizedPairDiscardedOperator two hd positive tau pair (fun initial => |density initial|)) output

/-- One output conull set works for every original pair and every density,
both for regular equality and the full actual error bound. -/
theorem ae_actualPair_regular_error_decomposition :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
        (density : Definition51FullConfiguration d N → ℝ),
        physicalFullRealizedPairOperator hd positive two tau pair density output =
          actualRegularPairTerm hd positive two tau pair density output +
            actualErrorPairTerm hd positive two tau pair density output ∧
        |actualErrorPairTerm hd positive two tau pair density output| ≤
          actualErrorPairMajorant hd positive two tau pair density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  apply ae_all_iff.mpr
  intro pair
  by_cases regular : actualRealizedPairIsRegular two pair
  · filter_upwards [ae_actualRealizedPairOperator_eq_retained_comp_discarded two hd positive tau pair regular]
      with output equality
    intro density
    simp only [actualRegularPairTerm, actualErrorPairTerm, actualErrorPairMajorant,
      dite_eq_left regular, ite_eq_left regular, add_zero, abs_zero, le_refl, and_true]
    exact equality density
  · filter_upwards [ae_actualRealizedPairOperator_abs_le_retained_comp_discarded two hd positive tau pair]
      with output bound
    intro density
    simp only [actualRegularPairTerm, actualErrorPairTerm, actualErrorPairMajorant,
      dite_eq_right regular, ite_eq_right regular, zero_add, true_and]
    exact bound density

/-- Actual truncated dynamics splits into the regular actual retained
operators and controlled actual errors, on the original coefficient-one
pair image. Finite carriers prove every displayed series is legitimate. -/
theorem ae_actualTruncatedOperator_eq_regular_plus_error (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            (∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
              actualRegularPairTerm hd positive two tau pair density output) +
            ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
              actualErrorPairTerm hd positive two tau pair density output ∧
        |∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
          actualErrorPairTerm hd positive two tau pair density output| ≤
          ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
            actualErrorPairMajorant hd positive two tau pair density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  filter_upwards [ae_actualTruncatedOperator_eq_fullRealizedPairSum (ell := ell) (s_le_N := s_le_N)
    hd positive two tau ellPositive,
    ae_actualPair_regular_error_decomposition (ell := ell) (s_le_N := s_le_N) hd positive two tau]
    with output full terms
  intro density
  constructor
  · rw [(full density).2, ← Summable.tsum_add Summable.of_finite Summable.of_finite]
    apply tsum_congr
    intro pair
    exact (terms pair density).1
  · letI := Fintype.ofFinite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    rw [tsum_fintype, tsum_fintype]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun pair _ => (terms pair density).2)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
