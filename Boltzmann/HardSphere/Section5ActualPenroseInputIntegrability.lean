module

public import Boltzmann.HardSphere.Section5ActualPaperWeightIntegrability
public import Boltzmann.HardSphere.Section5RetainedCanonicalOperator

/-!
# Actual complete Penrose input multipliers are integrable

The original possible-overlap noninteraction factor remains neutral off
the two BODY supports. Its actual positive-interaction complement is null
measurable. This gives every original finite AL/AL-prime product and the
complete signed retained input weight, without assuming input measurability.
No output-transfer integrability is asserted in this module.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- Original neutral off-support noninteraction is AE measurable. -/
theorem aemeasurable_actualPossibleOverlapNoninteractionFactor
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (overlap : Definition510PossibleOverlap base) :
    AEMeasurable (possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau.1 overlap)
      (volume : Measure (Definition51FullConfiguration d N)) := by
  have event := nullMeasurableSet_actualEdgeInteraction hd positive Lambda Gamma capPositive tau
    (possibleOverlapMolecules base overlap) (componentEdge base overlap.firstEdge)
    (componentEdge base overlap.secondEdge)
  have indicator := (aemeasurable_const :
    AEMeasurable (fun _ : Definition51FullConfiguration d N => (1 : ℝ)) volume).indicator₀ event
  convert (aemeasurable_const :
    AEMeasurable (fun _ : Definition51FullConfiguration d N => (1 : ℝ)) volume).sub indicator using 1
  funext initial
  simp only [possibleOverlapNoninteractionFactor, PossibleOverlapInteraction,
    definition57PropositionIndicator, Set.indicator_apply, Set.mem_ofPred_eq, Pi.sub_apply]
  rfl

/-- Every finite original AL or AL-prime carrier gives an AE measurable
product of its actual noninteraction factors. -/
theorem aemeasurable_actualPenroseNoninteractionProduct
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (overlaps : Finset (Definition510PossibleOverlap base)) :
    AEMeasurable (fun initial => ∏ overlap ∈ overlaps,
      possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau.1 overlap initial)
      (volume : Measure (Definition51FullConfiguration d N)) := by
  induction overlaps using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (aemeasurable_const : AEMeasurable (fun _ : Definition51FullConfiguration d N => (1 : ℝ)) volume)
  | @insert overlap rest absent ih =>
      convert (aemeasurable_actualPossibleOverlapNoninteractionFactor base hd positive Lambda Gamma capPositive tau overlap).mul ih using 1
      funext initial
      rw [Finset.prod_insert absent]
      rfl

private theorem product_norm_le_one
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (overlaps : Finset (Definition510PossibleOverlap base))
    (initial : Definition51FullConfiguration d N) :
    ‖∏ overlap ∈ overlaps, possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial‖ ≤ 1 := by
  have binary : (∏ overlap ∈ overlaps,
      possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial) = 0 ∨
      (∏ overlap ∈ overlaps,
      possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap initial) = 1 := by
    induction overlaps using Finset.induction_on with
    | empty => exact Or.inr Finset.prod_empty
    | @insert overlap rest absent ih =>
        rw [Finset.prod_insert absent]
        rcases ih with zero | one
        · rw [zero, mul_zero]
          exact Or.inl rfl
        · rw [one, mul_one]
          unfold possibleOverlapNoninteractionFactor definition57PropositionIndicator
          split_ifs <;> norm_num
  rcases binary with zero | one
  · rw [zero]
    norm_num
  · rw [one]
    norm_num

/-- The complete canonical retained sign, own paper weight and full
original AL-prime product preserve every original signed L1 input. -/
theorem integrable_retainedCanonicalSignedWeight_mul
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (fun initial => retainedCanonicalSignedWeight hd positive tau split initial * density initial) volume := by
  let base := definition510Equation525PhysicalUnderlyingBase split.source.1
  let overlaps := definition510PenroseAllowedPrime base s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1
  let multiplier := fun initial : Definition51FullConfiguration d N => ∏ overlap ∈ overlaps,
    possibleOverlapNoninteractionFactor base hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial
  have capPositive : 1 ≤ parameters.Lambda := (by decide : 1 ≤ 2).trans split.two_le_Lambda
  have weighted : Integrable (fun initial => multiplier initial * density initial) volume :=
    inputL1.bdd_mul
      (aemeasurable_actualPenroseNoninteractionProduct base hd positive parameters.Lambda parameters.Gamma capPositive tau overlaps).aestronglyMeasurable
      (Filter.Eventually.of_forall (product_norm_le_one base hd positive parameters.Lambda parameters.Gamma tau.1 overlaps))
  have paper := integrable_actualPaperWeight_mul (retainedCanonicalOneLayer split)
    (retainedCanonicalBoundary split) hd positive parameters.Lambda parameters.Gamma capPositive tau
    (retainedCanonicalIndex split) (fun initial => multiplier initial * density initial) weighted
  convert paper.const_mul (overlapAtomSign (retainedCanonicalOneLayer split).molecule.data) using 1
  funext initial
  simp only [retainedCanonicalSignedWeight, multiplier, overlaps, base, mul_assoc]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
