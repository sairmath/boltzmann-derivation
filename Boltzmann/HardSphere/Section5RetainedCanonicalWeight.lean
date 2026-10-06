module

public import Boltzmann.HardSphere.Section5RetainedCanonicalBody

/-!
# The retained factor uses its own complete original paper weight

The retained canonical molecule supplies BODY, joined interactions and the
full original O order. The original selected-interaction product is already
one on this ordered support. Its sign is the retained O-atom sign.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The retained molecule's own three-factor weight equals original
retained BODY times the source's exact original order event. -/
theorem ae_retainedCanonical_paperWeight_eq_original_body_order :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split) =
        (∏ index ∈ sourceRetainedComponentIndices split.source,
          sourceComponentBodyFactor hd positive tau split.source index initial) *
          definition57PropositionIndicator (sourceOrderedContactEvent hd positive tau.1 split initial) := by
  filter_upwards [ae_paperWeight_eq_body_mul_orderedContact
    (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
    hd positive parameters.Lambda parameters.Gamma tau.1 (retainedCanonicalIndex split)] with initial read
  rw [read, retainedCanonical_body_eq_original split hd positive tau initial,
    ← propext (sourceOrderedContactEvent_iff_retainedCanonical split hd positive tau.1 initial)]

/-- The literal retained source factor has the retained molecule's own
complete paper weight and own O sign. The original complete AL-prime
product is retained explicitly for its subsequent intrinsic identification. -/
theorem ae_sourceRetainedOrderedFactor_eq_canonicalPaper :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      sourceRetainedOrderedFactor hd positive tau split initial =
        overlapAtomSign (retainedCanonicalOneLayer split).molecule.data *
          paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
            hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split) *
          ∏ overlap ∈ definition510PenroseAllowedPrime
            (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
            parameters.Lambda split.two_le_Lambda split.source.2.1,
            possibleOverlapNoninteractionFactor (definition510Equation525PhysicalUnderlyingBase split.source.1)
              hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial := by
  filter_upwards [ae_retainedCanonical_paperWeight_eq_original_body_order split hd positive tau] with initial read
  have sign : overlapAtomSign (retainedCanonicalOneLayer split).molecule.data = (-1 : ℝ) ^ split.source.2.1.1.card :=
    (canonicalSourceSplit split).realization.retained_overlapAtomSign_eq_selectionForest_sign
  rw [read, sign]
  by_cases ordered : sourceOrderedContactEvent hd positive tau.1 split initial
  · have selected : (∏ overlap ∈ split.source.2.1.1,
        definition57PropositionIndicator (PossibleOverlapInteraction
          (definition510Equation525PhysicalUnderlyingBase split.source.1) hd positive
          parameters.Lambda parameters.Gamma tau.1 overlap initial)) = 1 := by
      apply Finset.prod_eq_one
      intro overlap member
      exact (definition57PropositionIndicator_eq_one_iff _).mpr
        (originalOrderedContactEvent_selected (definition510Equation525PhysicalUnderlyingBase split.source.1)
          (sourceOriginalOneLayer split) split.trace hd positive parameters.Lambda parameters.Gamma tau.1
          ordered overlap member)
    unfold sourceRetainedOrderedFactor sourceRetainedForestFactor
    rw [selected, (definition57PropositionIndicator_eq_one_iff _).mpr ordered]
    ring
  · unfold sourceRetainedOrderedFactor
    rw [(definition57PropositionIndicator_eq_zero_iff _).mpr ordered]
    ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
