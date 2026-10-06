module

public import Boltzmann.HardSphere.Section5RetainedCanonicalOperator
public import Boltzmann.HardSphere.Section5OriginalErrorForestBound

/-!
# The actual unsigned retained operator with the full original order

The unsigned retained support still includes every original chronological
constraint. Its actual geometric fibers are those of the retained molecule
itself, by the same proved supported comparison used for the signed term.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Actual retained support including the source's complete original O order. -/
def sourceRetainedUnsignedOrderedFactor (initial : Definition51FullConfiguration d N) : ℝ :=
  sourceRetainedUnsignedFactor hd positive tau split.source initial *
    definition57PropositionIndicator (sourceOrderedContactEvent hd positive tau.1 split initial)

theorem sourceRetainedUnsignedOrderedFactor_nonneg (initial : Definition51FullConfiguration d N) :
    0 ≤ sourceRetainedUnsignedOrderedFactor hd positive tau split initial := by
  apply mul_nonneg (sourceUnsignedSplitFactors_nonneg hd positive tau split.source initial).1
  unfold definition57PropositionIndicator
  split_ifs <;> norm_num

/-- The complete signed factor is bounded without dropping chronological support. -/
theorem sourceRetainedOrderedFactor_abs_le (initial : Definition51FullConfiguration d N) :
    |sourceRetainedOrderedFactor hd positive tau split initial| ≤
      sourceRetainedUnsignedOrderedFactor hd positive tau split initial := by
  have indicator : 0 ≤ definition57PropositionIndicator
      (sourceOrderedContactEvent hd positive tau.1 split initial) := by
    unfold definition57PropositionIndicator
    split_ifs <;> norm_num
  unfold sourceRetainedOrderedFactor sourceRetainedUnsignedOrderedFactor
  rw [abs_mul, abs_of_nonneg indicator]
  exact mul_le_mul_of_nonneg_right
    (sourceRetainedForestFactor_abs_le hd positive tau split.source split.two_le_Lambda initial) indicator

/-- This unsigned ordered weight is retained-local in both Penrose regimes. -/
theorem sourceRetainedUnsignedOrderedFactor_discardedFlow
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    sourceRetainedUnsignedOrderedFactor hd positive tau split
        (sourceDiscardedGeometricFlow hd positive tau split.source query initial) =
      sourceRetainedUnsignedOrderedFactor hd positive tau split initial := by
  unfold sourceRetainedUnsignedOrderedFactor
  rw [sourceRetainedUnsignedFactor_discardedFlow hd positive tau split.source query initial,
    propext (sourceOrderedContactEvent_discardedFlow hd positive tau.1 tau split query initial)]

/-- The original unsigned ordered factor is exactly the retained molecule's
own complete paper indicator, on a single original-input conull set. -/
theorem ae_sourceRetainedUnsignedOrderedFactor_eq_paper :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      sourceRetainedUnsignedOrderedFactor hd positive tau split initial =
        paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split) := by
  filter_upwards [ae_retainedCanonical_paperWeight_eq_original_body_order split hd positive tau]
    with initial read
  rw [read]
  unfold sourceRetainedUnsignedOrderedFactor sourceRetainedUnsignedFactor
  by_cases ordered : sourceOrderedContactEvent hd positive tau.1 split initial
  · have selected : (∏ overlap ∈ split.source.2.1.1,
        definition57PropositionIndicator (PossibleOverlapInteraction (definition510Equation525PhysicalUnderlyingBase split.source.1)
          hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial)) = 1 := by
      apply Finset.prod_eq_one
      intro overlap member
      exact (definition57PropositionIndicator_eq_one_iff _).mpr
        (originalOrderedContactEvent_selected (definition510Equation525PhysicalUnderlyingBase split.source.1) (sourceOriginalOneLayer split)
          split.trace hd positive parameters.Lambda parameters.Gamma tau.1 ordered overlap member)
    rw [selected, mul_one]
  · rw [(definition57PropositionIndicator_eq_zero_iff _).mpr ordered, mul_zero, mul_zero]

/-- Unsigned original retained transport, using the retained molecule's
own complete chronological paper weight and its own actual mixed flow. -/
def retainedCanonicalUnsignedOperator (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  phaseFiberSumReal (canonicalGeometricUpdate (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1)
    (fun initial => paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split) * density initial) output

/-- No regular-regime assumption is needed for the unsigned retained comparison. -/
theorem ae_sourceRetainedUnsignedOperator_eq_canonical :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
          (fun initial => sourceRetainedUnsignedOrderedFactor hd positive tau split initial * density initial) output =
          retainedCanonicalUnsignedOperator hd positive tau split density output := by
  exact ae_sourceRetainedWeightedOperator_eq_canonical hd positive tau split
    (sourceRetainedUnsignedOrderedFactor hd positive tau split)
    (fun initial => paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split))
    (ae_sourceRetainedUnsignedOrderedFactor_eq_paper hd positive tau split)
    (fun initial active => paperWeight_ne_zero_clusterSupport _ _ hd positive _ _ _ initial
      (retainedCanonicalIndex split) active)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
