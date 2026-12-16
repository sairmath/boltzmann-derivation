module

public import Boltzmann.HardSphere.Section5FullRegularRetainedCoverage
public import Boltzmann.HardSphere.Section5ActualRetainedComplementExpansion

/-!
# The actual expansion sums over every full paper regular retained class

The regular outer index is now the original physical regular quotient with
full ends, independently of creation. Coverage supplies an actual
presentation and the proved retained independence removes its effect on
the operator. Exact coefficient-one reindexing consumes the existing
complete complementary-flow collapse. The original error term and its
actual-image majorant are retained explicitly.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The whole full regular paper domain, with no actual-image predicate. -/
abbrev FullRegularRetainedClass :=
  {retained : Definition510Equation517PhysicalRetainedClass N ell s parameters //
    Definition510Equation517PhysicalRetainedClassIsRegular retained ∧ retainedClassIsFull retained}

variable (two : 2 ≤ parameters.Lambda)

/-- Coverage embeds the entire full regular domain into the original image. -/
def fullRegularRetainedToActualImage
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two :=
  ⟨retained.1, full_regular_retainedClass_mem_actualImage two retained.1 retained.2.1 retained.2.2⟩

/-- Physical classes are neither relabeled nor counted twice by coverage. -/
theorem fullRegularRetainedToActualImage_injective :
    Function.Injective (fullRegularRetainedToActualImage (N := N) (ell := ell) (s_le_N := s_le_N) two) := by
  intro first second same
  apply Subtype.ext
  exact congrArg (fun retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two => retained.1) same

include two s_le_N in
/-- The broad full regular quotient inherits finiteness from actual sources. -/
theorem fullRegularRetainedClass_finite :
    Finite (FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) := by
  letI := actualRetainedImage_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  exact Finite.of_injective _ (fullRegularRetainedToActualImage_injective (N := N) (ell := ell) (s_le_N := s_le_N) two)

/-- Every scalar term supported on regular retained coordinates reindexes
exactly over the complete full regular paper carrier. -/
theorem actualRetainedImage_regular_sum_eq_full_regular_sum
    (term : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two → ℝ)
    (zero : ∀ retained, ¬ Definition510Equation517PhysicalRetainedClassIsRegular retained.1 → term retained = 0) :
    (∑' retained, term retained) =
      ∑' retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
        term (fullRegularRetainedToActualImage (s_le_N := s_le_N) two retained) := by
  apply (Function.Injective.tsum_eq (fullRegularRetainedToActualImage_injective
    (N := N) (ell := ell) (s_le_N := s_le_N) two) ?_).symm
  intro retained nonzero
  have regular : Definition510Equation517PhysicalRetainedClassIsRegular retained.1 := by
    by_contra irregular
    exact nonzero (zero retained irregular)
  have full : retainedClassIsFull retained.1 := by
    rw [← actualRetainedImageRepresentative_class two retained]
    exact actualPairRetainedClass_isFull two _
  exact ⟨⟨retained.1, regular, full⟩, Subtype.ext rfl⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Actual intrinsic retained Penrose dynamics followed by the complete
complementary truncated dynamics, on each full regular paper class. -/
def fullRegularRetainedComplementTerm
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  actualRetainedComplementRegularTerm hd positive two tau
    (fullRegularRetainedToActualImage (s_le_N := s_le_N) two retained) density output

/-- The original truncated operator has the complete full-regular outer
sum and original error sum, with no regular actual-image assumption. -/
theorem ae_actualTruncatedOperator_eq_full_regular_complement_plus_error (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            (∑' retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
              fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density output) +
            ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
              actualErrorPairTerm hd positive two tau pair density output ∧
        |∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
          actualErrorPairTerm hd positive two tau pair density output| ≤
          ∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
            actualRetainedComplementErrorMajorant hd positive two tau retained density output := by
  filter_upwards [ae_actualTruncatedOperator_eq_retained_complement_plus_error
    (ell := ell) (s_le_N := s_le_N) hd positive two tau ellPositive] with output expansion
  intro density
  refine ⟨?_, (expansion density).2⟩
  rw [(expansion density).1]
  congr 1
  apply actualRetainedImage_regular_sum_eq_full_regular_sum
  intro retained irregular
  unfold actualRetainedComplementRegularTerm
  apply dite_eq_right
  intro regular
  apply irregular
  rw [← actualRetainedImageRepresentative_class two retained]
  exact (actualPairRetainedClass_regular_iff two _).mpr regular

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
