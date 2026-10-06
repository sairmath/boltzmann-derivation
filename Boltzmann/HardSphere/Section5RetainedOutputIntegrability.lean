module

public import Boltzmann.HardSphere.Section5CanonicalOutputIntegrability
public import Boltzmann.HardSphere.Section5ActualRetainedMarginalExpansion

/-!
# Actual regular retained output is L1 from original input L1

The original retained caps and complete signed input multiplier discharge
the canonical geometric output theorem. The unchanged full complementary
T operator is L1 by its actual subset law. Consequently every complete
regular retained term is L1, including the full regular quotient carrier.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The complete genuine canonical retained output, with its own sign,
chronological paper weight and full original AL-prime, is integrable. -/
theorem integrable_integral_retainedCanonicalOperator
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (phaseFiberSumReal (canonicalGeometricUpdate (retainedCanonicalOneLayer split)
      (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1)
      (fun initial => retainedCanonicalSignedWeight hd positive tau split initial * density initial)) volume ∧
    (∫ output, phaseFiberSumReal (canonicalGeometricUpdate (retainedCanonicalOneLayer split)
      (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1)
      (fun initial => retainedCanonicalSignedWeight hd positive tau split initial * density initial) output) =
        ∫ initial, retainedCanonicalSignedWeight hd positive tau split initial * density initial :=
  integrable_integral_canonicalWeightedOperator (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive
    parameters.Lambda parameters.Gamma tau (retainedCanonical_deleted_componentCaps split)
    ((by decide : 1 ≤ 2).trans split.two_le_Lambda) _ density
    (retainedCanonicalSignedWeight_ne_zero_body hd positive tau split)
    (integrable_retainedCanonicalSignedWeight_mul split hd positive tau density inputL1)

/-- The retained operator's own complete recomputed Penrose factor has the
same actual L1 output, by the established pointwise weight identity. -/
theorem integrable_retainedActualPenroseOperator
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (retainedActualPenroseOperator hd positive tau split small density) volume := by
  have same : retainedActualPenroseOperator hd positive tau split small density =
      phaseFiberSumReal (canonicalGeometricUpdate (retainedCanonicalOneLayer split)
        (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1)
        (fun initial => retainedCanonicalSignedWeight hd positive tau split initial * density initial) := by
    funext output
    unfold retainedActualPenroseOperator
    apply tsum_congr
    intro initial
    dsimp only
    rw [retainedActualPenroseWeight_eq_canonical]
  rw [same]
  exact (integrable_integral_retainedCanonicalOperator hd positive tau split density inputL1).1

omit split in
/-- Every original actual-image regular term has L1 output; the unchanged
complement operator is integrated before the retained weight is applied. -/
theorem integrable_actualRetainedComplementRegularTerm (two : 2 ≤ parameters.Lambda)
    (retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (actualRetainedComplementRegularTerm hd positive two tau retained density) volume := by
  let pair := actualRetainedImageRepresentative two retained
  let split := actualRealizedPairSplit two pair
  change Integrable (fun output => if active : actualRealizedPairIsRegular two pair then
    retainedActualPenroseOperator hd positive tau split active
      (phaseFiberSumReal (actualSubsetExtendedFlow (discardedCanonicalCMolecule split).particleSet
        hd positive parameters.Lambda parameters.Gamma tau.1) density) output else 0) volume
  by_cases regular : actualRealizedPairIsRegular two pair
  · have complement := (integrable_integral_actualSubsetOperator (discardedCanonicalCMolecule split).particleSet
      hd positive parameters.Lambda parameters.Gamma (by omega : 1 ≤ parameters.Lambda) tau.1 density inputL1).1
    simp only [dite_eq_left regular]
    exact integrable_retainedActualPenroseOperator hd positive tau split regular _ complement
  · simp only [dite_eq_right regular]
    exact integrable_zero _ _ _

omit split in
/-- Complete regular quotient terms satisfy the former output-L1 boundary
solely from original input L1, using the proved full-carrier coverage. -/
theorem integrable_fullRegularRetainedComplementTerm (two : 2 ≤ parameters.Lambda)
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density) volume :=
  integrable_actualRetainedComplementRegularTerm hd positive tau two
    (fullRegularRetainedToActualImage (s_le_N := s_le_N) two retained) density inputL1

omit split in
/-- The unchanged actual total error is L1 from the original input alone. -/
theorem integrable_actualFullErrorSum_of_inputL1 (two : 2 ≤ parameters.Lambda) (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (actualFullErrorSum (ell := ell) (s_le_N := s_le_N) two hd positive tau density) volume :=
  integrable_actualFullErrorSum two hd positive tau ellPositive density inputL1
    (fun retained => integrable_fullRegularRetainedComplementTerm hd positive tau two retained density inputL1)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
