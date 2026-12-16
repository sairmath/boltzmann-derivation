module

public import Boltzmann.HardSphere.Section5ActualOutputContraction

/-!
# Complete retained regular and error terms contract original L1

The original paper and noninteraction factors lie in [0,1], and the O sign
has absolute value one. Combine the actual geometric output bound with the
unchanged complementary T contraction. These are bounds for each genuine
complete term, suitable for the original particle-number factorial series.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The full original retained multiplier has absolute value at most one. -/
theorem abs_retainedCanonicalSignedWeight_le_one
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (initial : Definition51FullConfiguration d N) :
    |retainedCanonicalSignedWeight hd positive tau split initial| ≤ 1 := by
  have sign : |overlapAtomSign (retainedCanonicalOneLayer split).molecule.data| = 1 := by
    rcases overlapAtomSign_eq_one_or_neg_one (retainedCanonicalOneLayer split).molecule.data with one | neg
    · simp only [one, abs_one]
    · simp only [neg, abs_neg, abs_one]
  have paper := paperWeight_mem_Icc (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
    hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split)
  have each (overlap : Definition510PossibleOverlap (definition510Equation525PhysicalUnderlyingBase split.source.1)) :
      |possibleOverlapNoninteractionFactor (definition510Equation525PhysicalUnderlyingBase split.source.1)
        hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial| ≤ 1 := by
    unfold possibleOverlapNoninteractionFactor definition57PropositionIndicator
    split_ifs <;> norm_num
  have product : |∏ overlap ∈ definition510PenroseAllowedPrime
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N parameters.Lambda
      split.two_le_Lambda split.source.2.1,
      possibleOverlapNoninteractionFactor (definition510Equation525PhysicalUnderlyingBase split.source.1)
        hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun overlap _ => each overlap)
  rw [retainedCanonicalSignedWeight, abs_mul, abs_mul, sign, one_mul, abs_of_nonneg paper.1]
  exact (mul_le_mul paper.2 product (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)

/-- The complete regular Penrose operator contracts the original L1 norm. -/
theorem integral_abs_retainedActualPenroseOperator_le
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    (∫ output, |retainedActualPenroseOperator hd positive tau split small density output|) ≤
      ∫ initial, |density initial| := by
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
  exact integral_abs_canonicalWeightedOperator_le (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive parameters.Lambda parameters.Gamma
    tau (retainedCanonical_deleted_componentCaps split) ((by decide : 1 ≤ 2).trans split.two_le_Lambda)
    _ density (retainedCanonicalSignedWeight_ne_zero_body hd positive tau split)
    (abs_retainedCanonicalSignedWeight_le_one hd positive tau split) inputL1
    (integrable_retainedCanonicalSignedWeight_mul split hd positive tau density inputL1)

/-- The complete full regular retained term, including its unchanged
complementary dynamics, contracts original input L1. -/
theorem integral_abs_fullRegularRetainedComplementTerm_le
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (two : 2 ≤ parameters.Lambda)
    (tau : PositiveLayerWidth)
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    (∫ output, |fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density output|) ≤
      ∫ initial, |density initial| := by
  let image := fullRegularRetainedToActualImage (s_le_N := s_le_N) two retained
  let pair := actualRetainedImageRepresentative two image
  let split := actualRealizedPairSplit two pair
  change (∫ output, |if active : actualRealizedPairIsRegular two pair then
    retainedActualPenroseOperator hd positive tau split active
      (phaseFiberSumReal (actualSubsetExtendedFlow (discardedCanonicalCMolecule split).particleSet
        hd positive parameters.Lambda parameters.Gamma tau.1) density) output else 0|) ≤ _
  by_cases regular : actualRealizedPairIsRegular two pair
  · simp only [dite_eq_left regular]
    have complement := (integrable_integral_actualSubsetOperator (discardedCanonicalCMolecule split).particleSet
      hd positive parameters.Lambda parameters.Gamma (by omega : 1 ≤ parameters.Lambda) tau.1 density inputL1).1
    exact (integral_abs_retainedActualPenroseOperator_le hd positive tau split regular _ complement).trans
      (integral_abs_actualSubsetOperator_le (discardedCanonicalCMolecule split).particleSet
        hd positive parameters.Lambda parameters.Gamma (by omega : 1 ≤ parameters.Lambda) tau.1 density inputL1)
  · simp only [dite_eq_right regular, abs_zero, integral_zero]
    exact integral_nonneg (fun _ => abs_nonneg _)

/-- The full error majorant contracts input L1, with its own genuine
unsigned paper operator and unchanged absolute-density complement transfer. -/
theorem integral_fullErrorRetainedComplementMajorant_le
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (capPositive : 1 ≤ parameters.Lambda)
    (tau : PositiveLayerWidth)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    (∫ output, fullErrorRetainedComplementMajorant retained hd positive tau density output) ≤
      ∫ initial, |density initial| := by
  let complement := phaseFiberSumReal (actualSubsetExtendedFlow (fullErrorComplementParticles retained)
    hd positive parameters.Lambda parameters.Gamma tau.1) (fun initial => |density initial|)
  have complementL1 := (integrable_integral_actualSubsetOperator (fullErrorComplementParticles retained)
    hd positive parameters.Lambda parameters.Gamma capPositive tau.1 _ inputL1.abs).1
  let M := fullErrorRetainedOneLayer retained
  let boundary := fullErrorRetainedBoundary retained
  let weight := fun initial : Definition51FullConfiguration d N =>
    paperWeight M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial (fullErrorRetainedIndex retained)
  have outputBound := integral_abs_canonicalWeightedOperator_le M (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained) hd positive parameters.Lambda parameters.Gamma tau
    (canonicalDeleted_componentCaps_of_exactBounds M (fullErrorRetainedDeletion retained) parameters
      (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1)
    capPositive weight complement
    (fun initial active => paperWeight_ne_zero_clusterSupport M boundary hd positive parameters.Lambda parameters.Gamma
      tau.1 initial (fullErrorRetainedIndex retained) active)
    (fun initial => by
      have bound := paperWeight_mem_Icc M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial (fullErrorRetainedIndex retained)
      exact (abs_of_nonneg bound.1).trans_le bound.2)
    complementL1 (integrable_actualPaperWeight_mul M boundary hd positive parameters.Lambda parameters.Gamma capPositive tau
      (fullErrorRetainedIndex retained) complement complementL1)
  have absoluteBound := outputBound.trans (integral_abs_actualSubsetOperator_le (fullErrorComplementParticles retained)
    hd positive parameters.Lambda parameters.Gamma capPositive tau.1 _ inputL1.abs)
  change (∫ output, |fullErrorRetainedComplementMajorant retained hd positive tau density output|) ≤
    ∫ initial, |(|density initial|)| at absoluteBound
  simpa only [abs_abs,
    abs_of_nonneg (fullErrorRetainedComplementMajorant_nonneg retained hd positive tau density _)] using absoluteBound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
