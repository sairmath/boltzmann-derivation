module

public import Boltzmann.HardSphere.ExactPenroseEquation510PaperIndicatorBridge

/-!
# A total conditional paper indicator for equation (5.10)

A paper overlap-time realization exists exactly when every joined-pair
interaction factor is supported.  Off that support the joined-pair product is
already zero, so the literal equation-(5.10) product can be totalized by zero.
On the support, this file evaluates the realization-relative paper product at
one opaque selected realization.

The resulting function is total in `(M,z0)`, relative to the explicit carrier
boundary and O-atom indexing.  Its raw definition does not assert that the
selected overlap times are canonical.  The named total identification Claim
keeps the two unresolved mathematical inputs visible: independence of the
literal order predicate from that selection, and support-relative
compatibility with the certified full associated reduction.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-- A paper overlap-time realization exists exactly when every joined-pair
interaction factor is supported. -/
theorem definition57ExactPaperOverlapTimeRealization_nonempty_iff_pairEvents
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M} :
    Nonempty (Definition57ExactPaperOverlapTimeRealization
        truncated M boundary z0 indexing) ↔
      ∀ pair : Definition57ExactJoinedClusterEdgePair M,
        Definition57ExactJoinedPairInteractionEvent
          truncated M boundary z0 pair := by
  constructor
  · rintro ⟨times⟩ pair
    exact times.pairEvent pair
  · intro events
    exact ⟨definition57ExactPaperOverlapTimeRealizationOfEvents
      indexing events⟩

/-- A total choice-based representative of the literal equation-(5.10)
product.  It is zero off joined-pair support and uses one selected physical
overlap-time realization on the support.

This definition alone does not assert independence of the selected overlap
times. -/
noncomputable def definition57ExactTotalPaperIndicatorProduct
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M) : ℝ := by
  classical
  exact if htimes : Nonempty (Definition57ExactPaperOverlapTimeRealization
        truncated M boundary z0 indexing) then
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary (Classical.choice htimes)
    else
      0

private theorem definition57ExactTotalPaperIndicatorProduct_eq_selected
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (htimes : Nonempty (Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)) :
    definition57ExactTotalPaperIndicatorProduct
        truncated M boundary z0 indexing =
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary (Classical.choice htimes) := by
  simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_left htimes]

/-- Off joined-pair support the total paper product is exactly zero. -/
theorem definition57ExactTotalPaperIndicatorProduct_eq_zero_of_not_pairEvents
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (hpairs : ¬ ∀ pair : Definition57ExactJoinedClusterEdgePair M,
      Definition57ExactJoinedPairInteractionEvent
        truncated M boundary z0 pair) :
    definition57ExactTotalPaperIndicatorProduct
        truncated M boundary z0 indexing = 0 := by
  have htimes : ¬ Nonempty (Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) := by
    intro htimes
    exact hpairs (Iff.mp
      (definition57ExactPaperOverlapTimeRealization_nonempty_iff_pairEvents
        (truncated := truncated) (boundary := boundary) (z0 := z0)
        (indexing := indexing)) htimes)
  simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_right htimes]

/-- Explicit choice independence identifies the total product with the paper
product at any supported overlap-time realization. -/
theorem definition57ExactTotalPaperIndicatorProduct_eq_atRealization_of_choiceIndependence
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (independent : Definition57ExactPaperOverlapOrderChoiceIndependence
      (truncated := truncated) (boundary := boundary) (z0 := z0)
      (indexing := indexing))
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) :
    definition57ExactTotalPaperIndicatorProduct
        truncated M boundary z0 indexing =
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary times := by
  let htimes : Nonempty (Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) := ⟨times⟩
  rw [definition57ExactTotalPaperIndicatorProduct_eq_selected
    (z0 := z0) (indexing := indexing) htimes]
  exact
    definition57ExactPaperIndicatorProductAtRealization_eq_of_choiceIndependence
      independent (Classical.choice htimes) times

/-- The minimal non-circular Claim identifying the certified product with a
choice-independent total paper product.

The realization antecedent makes the Claim vacuous off joined-pair support.
On the support it asks for one reference realization satisfying the existing
complete order-factor identification Claim.  That reference Claim contains
both unresolved inputs: overlap-time choice independence and the
support-relative comparison between the full associated reduction order
event and the pair-composed order event. -/
def Definition57ExactEquation510TotalPaperProductIdentificationClaim
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M) : Prop :=
  Nonempty (Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) →
    ∃ reference : Definition57ExactPaperOverlapTimeRealization
        truncated M boundary z0 indexing,
      Definition57ExactEquation510OrderFactorIdentificationClaim reference

/-- Under the total identification Claim, the certified equation-(5.10)
product equals the total paper product at every ambient configuration.

Off joined-pair support both products vanish through the common second finite
product.  On the support the realization-relative bridge consumes both
conjuncts of the reference identification Claim. -/
theorem definition57ExactIndicatorProduct_eq_totalPaperProduct_of_identificationClaim
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (identification :
      Definition57ExactEquation510TotalPaperProductIdentificationClaim
        truncated M boundary z0 indexing) :
    definition57ExactIndicatorProduct truncated M boundary z0 =
      definition57ExactTotalPaperIndicatorProduct
        truncated M boundary z0 indexing := by
  classical
  by_cases htimes : Nonempty (Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
  · rw [definition57ExactTotalPaperIndicatorProduct_eq_selected
      (z0 := z0) (indexing := indexing) htimes]
    rcases identification htimes with ⟨reference, href⟩
    exact
      definition57ExactIndicatorProduct_eq_paperAtRealization_of_identificationClaim
        reference (Classical.choice htimes) href
  · have hpairs : ¬ ∀ pair : Definition57ExactJoinedClusterEdgePair M,
        Definition57ExactJoinedPairInteractionEvent
          truncated M boundary z0 pair := by
      intro hpairs
      exact htimes (Iff.mpr
        (definition57ExactPaperOverlapTimeRealization_nonempty_iff_pairEvents
          (truncated := truncated) (boundary := boundary) (z0 := z0)
          (indexing := indexing)) hpairs)
    simp only [not_forall] at hpairs
    rcases hpairs with ⟨pair, hpair⟩
    have hpairZero :
        (∏ current : Definition57ExactJoinedClusterEdgePair M,
          definition57ExactJoinedPairInteractionIndicator
            truncated M boundary z0 current) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ pair)
      exact (definition57PropositionIndicator_eq_zero_iff _).2 hpair
    simp only [definition57ExactIndicatorProduct,
      definition57ExactTotalPaperIndicatorProduct,
      dite_eq_right htimes, hpairZero, mul_zero, zero_mul]

end

end Boltzmann.HardSphere
