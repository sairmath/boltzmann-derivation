module

public import Boltzmann.HardSphere.Section5FullRegularRetainedExpansion
public import Boltzmann.HardSphere.Section5FullErrorRetainedMajorant

/-!
# Complete full retained domains in the actual Chapter-5 expansion

The original truncated transfer equals the sum over every full regular
retained class, followed by actual complementary dynamics, plus the
original actual error. Its absolute error is bounded by the own unsigned
operators summed over every full printed error retained class. Neither
outer domain is restricted by membership in an actual creation image.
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

/-- Original truncated dynamics expands over the complete full regular
paper quotient, with its unchanged actual error bounded over the complete
full error paper quotient. The output conull set precedes ALL signed
densities, and both outer sums have proved finite carriers. -/
theorem ae_actualTruncatedOperator_full_retained_expansion (ellPositive : 1 ≤ ell) :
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
          ∑' retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters),
            fullErrorRetainedComplementMajorant retained hd positive tau density output := by
  filter_upwards [ae_actualTruncatedOperator_eq_full_regular_complement_plus_error
    (ell := ell) (s_le_N := s_le_N) two hd positive tau ellPositive,
    ae_actualErrorRetainedMajorant_sum_le_full (ell := ell) (s_le_N := s_le_N) two hd positive tau]
    with output expansion bound
  intro density
  exact ⟨(expansion density).1, (expansion density).2.trans (bound density)⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
