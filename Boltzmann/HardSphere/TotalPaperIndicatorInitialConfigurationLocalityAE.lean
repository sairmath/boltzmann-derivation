module

public import Boltzmann.HardSphere.PaperOverlapTimeInitialConfigurationTransport
public import Boltzmann.HardSphere.PaperOverlapTimeChoiceAE

/-!
# Actual total PAPER multipliers are coordinate-local almost everywhere

Time-preserving transport across equal original physical restrictions
compares realization-relative products exactly. At a SOURCE configuration
where the already defined paper order is choice-independent, choose the
TARGET realization and transport it back to the source. Source choice
independence is sufficient; the target need not belong to any generic set.

Consequently ONE original physical AE set precedes EVERY target with the
same ambient restriction. No exceptional set is pulled back through a
singular section or zero extension, and no covariance of Classical.choice
is assumed. Unsupported configurations are handled using actual realization
transport in both directions and the unchanged totalization by zero.

This is not unconditional pointwise locality on the exceptional locus.
It concerns the existing PAPER multiplier, not certified full-reduction
order or equality of pointwise flow-fiber operators.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (indexing : Definition57ExactPaperOAtomIndexing M)

/-- Choice independence at ONLY the source makes the existing total PAPER
product identical at every target with the same actual ambient coordinates.
The target's chosen realization is transported back at unchanged times. -/
theorem definition57ExactTotalPaperIndicatorProduct_eq_of_initialRestriction_of_choiceIndependence
    (source target : Definition51FullConfiguration d N)
    (hrestriction : definition51RestrictConfiguration boundary.ambient.particleSet source =
      definition51RestrictConfiguration boundary.ambient.particleSet target)
    (independent : Definition57ExactPaperOverlapOrderChoiceIndependence
      (truncated := truncated) (boundary := boundary) (z0 := source) (indexing := indexing)) :
    definition57ExactTotalPaperIndicatorProduct truncated M boundary source indexing =
      definition57ExactTotalPaperIndicatorProduct truncated M boundary target indexing := by
  by_cases htarget : Nonempty (Definition57ExactPaperOverlapTimeRealization
      truncated M boundary target indexing)
  · let targetTimes := Classical.choice htarget
    let sourceTimes := targetTimes.transportInitialRestriction hrestriction.symm
    calc
      _ = definition57ExactPaperIndicatorProductAtRealization
          truncated M boundary sourceTimes :=
        definition57ExactTotalPaperIndicatorProduct_eq_atRealization_of_choiceIndependence
          independent sourceTimes
      _ = definition57ExactPaperIndicatorProductAtRealization
          truncated M boundary targetTimes :=
        (targetTimes.transportInitialRestriction_paperIndicatorProduct hrestriction.symm).symm
      _ = _ := by
        simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_left htarget, targetTimes]
  · have hsource : ¬ Nonempty (Definition57ExactPaperOverlapTimeRealization
        truncated M boundary source indexing) := by
      rintro ⟨times⟩
      exact htarget ⟨times.transportInitialRestriction hrestriction⟩
    simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_right hsource, dite_eq_right htarget]

/-- Almost every ORIGINAL physical source works for EVERY target sharing
its original ambient particle coordinates. Only the source is restricted
by AE; no arbitrary target or coordinate section must preserve null sets. -/
theorem ae_definition57ExactTotalPaperIndicatorProduct_eq_of_initialRestriction
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ source : Definition51FullConfiguration d N ∂volume,
      ∀ target : Definition51FullConfiguration d N,
        definition51RestrictConfiguration boundary.ambient.particleSet source =
          definition51RestrictConfiguration boundary.ambient.particleSet target →
        definition57ExactTotalPaperIndicatorProduct truncated M boundary source indexing =
          definition57ExactTotalPaperIndicatorProduct truncated M boundary target indexing := by
  have good := ae_definition57ExactPaperOverlapOrderChoiceIndependence
    truncated M boundary indexing hdimension hepsilon
  filter_upwards [good] with source independent
  intro target hrestriction
  exact definition57ExactTotalPaperIndicatorProduct_eq_of_initialRestriction_of_choiceIndependence
    truncated M boundary indexing source target hrestriction independent

end

end Boltzmann.HardSphere
