module

public import Boltzmann.HardSphere.Section5FullErrorRetainedOperator

/-!
# Extend the original unsigned error bound to the complete full error domain

Actual error coordinates embed injectively in the original full error
quotient. Their independently defined own unsigned operators agree almost
everywhere; the additional broad-domain terms are nonnegative. Existing
finiteness justifies the real-valued sums without a summability hypothesis.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)

/-- The actual image restricted to its original error coordinates. -/
abbrev ActualErrorRetainedImage :=
  {retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two //
    Definition510Equation517PhysicalRetainedClassIsError retained.1}

/-- Actual error coordinates keep exactly the same physical class in the
full printed error domain. No surjectivity assertion is made. -/
def actualErrorRetainedToFull
    (retained : ActualErrorRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters) :=
  ⟨retained.1.1, retained.2, by
    rw [← actualRetainedImageRepresentative_class two retained.1]
    exact actualPairRetainedClass_isFull two _⟩

/-- Each physical error class is counted at most once. -/
theorem actualErrorRetainedToFull_injective :
    Function.Injective (actualErrorRetainedToFull (N := N) (ell := ell) (s_le_N := s_le_N) two) := by
  intro first second same
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun retained : FullErrorRetainedClass (N := N) (ell := ell)
    (s := s) (parameters := parameters) => retained.1) same

/-- Removing the zero regular branch retains precisely the original actual
error coordinates, with coefficient one. -/
theorem actualRetainedImage_error_sum_eq
    (term : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two → ℝ)
    (zero : ∀ retained, Definition510Equation517PhysicalRetainedClassIsRegular retained.1 → term retained = 0) :
    (∑' retained, term retained) =
      ∑' retained : ActualErrorRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two, term retained.1 := by
  apply (Function.Injective.tsum_eq Subtype.val_injective ?_).symm
  intro retained nonzero
  have error : Definition510Equation517PhysicalRetainedClassIsError retained.1 := by
    rcases definition510Equation517PhysicalRetainedClass_regular_or_error retained.1 with regular | error
    · exact False.elim (nonzero (zero retained regular))
    · exact error
  exact ⟨⟨retained, error⟩, rfl⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The actual error term's unsigned complement majorant is the original
full error molecule's independently constructed own majorant. -/
theorem ae_actualErrorRetainedMajorant_eq_full
    (retained : ActualErrorRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        actualRetainedComplementErrorMajorant hd positive two tau retained.1 density output =
          fullErrorRetainedComplementMajorant (actualErrorRetainedToFull two retained) hd positive tau density output := by
  let pair := actualRetainedImageRepresentative two retained.1
  have same : actualPairRetainedClass two pair = (actualErrorRetainedToFull two retained).1 :=
    actualRetainedImageRepresentative_class two retained.1
  have irregular : ¬ actualRealizedPairIsRegular two pair := by
    intro regular
    have read := (actualPairRetainedClass_regular_iff two pair).mpr regular
    rw [same] at read
    exact definition510Equation517PhysicalRetainedClass_not_regular_and_error retained.1.1 ⟨read, retained.2⟩
  filter_upwards [ae_actualRetainedUnsignedOperator_eq_fullError
    (actualErrorRetainedToFull two retained) hd positive tau two pair same] with output compare
  intro density
  unfold actualRetainedComplementErrorMajorant
  rw [ite_eq_right irregular]
  rw [actualDiscarded_particleSet_eq_fullErrorComplement (actualErrorRetainedToFull two retained) two pair same]
  exact compare _

/-- The complete original retained-image error majorant is bounded by the
sum of the own unsigned operators over ALL full printed error molecules.
One output conull set precedes every signed density. -/
theorem ae_actualErrorRetainedMajorant_sum_le_full :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
          actualRetainedComplementErrorMajorant hd positive two tau retained density output) ≤
          ∑' retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
            fullErrorRetainedComplementMajorant retained hd positive tau density output := by
  letI := actualRetainedImage_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI := fullErrorRetainedClass_finite (ell := ell) (parameters := parameters) s_le_N
  filter_upwards [ae_all_iff.mpr (fun retained : ActualErrorRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two =>
    ae_actualErrorRetainedMajorant_eq_full two hd positive tau retained)] with output compare
  intro density
  rw [actualRetainedImage_error_sum_eq two _ (by
    intro retained regular
    have pairRegular : actualRealizedPairIsRegular two (actualRetainedImageRepresentative two retained) := by
      apply (actualPairRetainedClass_regular_iff two _).mp
      rwa [actualRetainedImageRepresentative_class]
    exact ite_eq_left pairRegular)]
  apply Summable.tsum_le_tsum_of_inj (actualErrorRetainedToFull two)
    (actualErrorRetainedToFull_injective two)
    (fun retained _ => fullErrorRetainedComplementMajorant_nonneg retained hd positive tau density output)
    (fun retained => le_of_eq (compare retained density)) Summable.of_finite Summable.of_finite

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
