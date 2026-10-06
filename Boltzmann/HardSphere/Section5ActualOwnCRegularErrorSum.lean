module

public import Boltzmann.HardSphere.Section5ActualBodyOperatorComposition
public import Boltzmann.HardSphere.Section5ActualRegularErrorPairSum

/-!
# Actual regular/error pair expansion with each discarded molecule's own C operator

Replace each original discarded subproduct inside the retained raw fiber
using actual forward null images. The unchanged finite realized-pair
carrier gives the full original truncated operator and its error bound.
Collapse of the discarded-class fibers is not asserted here.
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

/-- The regular retained Penrose factor composed with the own actual C operator. -/
def actualOwnCRegularPairTerm
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if regular : actualRealizedPairIsRegular two pair then
    retainedActualPenroseOperator hd positive tau (actualRealizedPairSplit two pair) regular
      (actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two pair))
        hd positive parameters.Lambda parameters.Gamma tau density) output
  else 0

/-- The actual unsigned retained bound composed with the own actual C operator. -/
def actualOwnCErrorPairMajorant
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if actualRealizedPairIsRegular two pair then 0
  else retainedCanonicalUnsignedOperator hd positive tau (actualRealizedPairSplit two pair)
    (actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two pair))
      hd positive parameters.Lambda parameters.Gamma tau (fun initial => |density initial|)) output

/-- Both replacements are valid INSIDE the actual retained operator on
one output set before every realized pair and every signed density. -/
theorem ae_actualPairTerms_eq_ownC :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
        (density : Definition51FullConfiguration d N → ℝ),
        actualRegularPairTerm hd positive two tau pair density output =
          actualOwnCRegularPairTerm hd positive two tau pair density output ∧
        actualErrorPairMajorant hd positive two tau pair density output =
          actualOwnCErrorPairMajorant hd positive two tau pair density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  apply ae_all_iff.mpr
  intro pair
  let split := actualRealizedPairSplit two pair
  filter_upwards [ae_retained_comp_discarded_eq_ownC split hd positive tau] with output comparison
  intro density
  by_cases regular : actualRealizedPairIsRegular two pair
  · simp only [actualRegularPairTerm, actualOwnCRegularPairTerm, actualErrorPairMajorant,
      actualOwnCErrorPairMajorant, dite_eq_left regular, ite_eq_left regular, and_true]
    exact comparison (retainedActualPenroseWeight hd positive tau split regular) density
  · simp only [actualRegularPairTerm, actualOwnCRegularPairTerm, actualErrorPairMajorant,
      actualOwnCErrorPairMajorant, dite_eq_right regular, ite_eq_right regular, true_and]
    exact comparison (fun initial => paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split))
      (fun initial => |density initial|)

/-- The original actual truncated operator is the full regular own-C pair
sum plus the original error sum, with the corresponding own-C majorant.
The original realized carrier and coefficient one are unchanged. -/
theorem ae_actualTruncatedOperator_eq_ownC_regular_plus_error (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            (∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
              actualOwnCRegularPairTerm hd positive two tau pair density output) +
            ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
              actualErrorPairTerm hd positive two tau pair density output ∧
        |∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
          actualErrorPairTerm hd positive two tau pair density output| ≤
          ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
            actualOwnCErrorPairMajorant hd positive two tau pair density output := by
  filter_upwards [ae_actualTruncatedOperator_eq_regular_plus_error (ell := ell) (s_le_N := s_le_N)
    hd positive two tau ellPositive, ae_actualPairTerms_eq_ownC (ell := ell) (s_le_N := s_le_N) hd positive two tau]
    with output expansion terms
  intro density
  have regularSum :
      (∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
        actualRegularPairTerm hd positive two tau pair density output) =
      ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
        actualOwnCRegularPairTerm hd positive two tau pair density output :=
    tsum_congr (fun pair => (terms pair density).1)
  have errorSum :
      (∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
        actualErrorPairMajorant hd positive two tau pair density output) =
      ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
        actualOwnCErrorPairMajorant hd positive two tau pair density output :=
    tsum_congr (fun pair => (terms pair density).2)
  rw [← regularSum, ← errorSum]
  exact expansion density

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
