module

public import Boltzmann.HardSphere.ExactPenroseEquation510PaperOrderFactorBoundary

/-!
# Conditional bridge to the literal equation-(5.10) indicator

The paper-side overlap-time realization already certifies every joined-pair
interaction.  Relative to that explicit realization, this file defines the
three-factor right-hand side printed in equation (5.10): the deleted-cluster
factors, the joined-pair interaction factors, and the literal `1_prec` order
factor.

Choice independence makes this product independent of the selected physical
overlap times.  The named order-factor identification Claim then identifies
it with the existing certified full-reduction product.  Both statements are
conditional: the current development proves neither choice independence nor
the support-relative comparison between pair-composed overlap times and the
full associated reduction.

Because an overlap-time realization itself contains all joined-pair
interaction witnesses, this is a support-relative product, not a total
paper-side indicator on arbitrary `(M,z0)` data outside the pair support.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

namespace Definition57ExactPaperOverlapTimeRealization

/-- Every joined-pair factor is positive on the support carried by a
paper-side overlap-time realization. -/
theorem pairEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    Definition57ExactJoinedPairInteractionEvent
      truncated M boundary z0 pair := by
  rcases indexing.joinedPair_surjective pair with ⟨atom, hatom⟩
  subst pair
  exact ⟨times.interaction atom⟩

end Definition57ExactPaperOverlapTimeRealization

/-- The literal three-factor right-hand side of equation (5.10), evaluated at
one explicit paper-side overlap-time realization. -/
noncomputable def definition57ExactPaperIndicatorProductAtRealization
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) : ℝ :=
  (∏ cluster : Definition57ExactCluster M.molecule,
    definition53TruncatedMoleculeIndicator truncated
      (boundary.clusters.molecule cluster) z0) *
    (∏ pair : Definition57ExactJoinedClusterEdgePair M,
      definition57ExactJoinedPairInteractionIndicator
        truncated M boundary z0 pair) *
    definition57PropositionIndicator
      (Definition57ExactPaperOverlapOrderEvent times)

/-- Choice independence of the literal order predicate makes the complete
paper-side product independent of the selected overlap-time realization. -/
theorem definition57ExactPaperIndicatorProductAtRealization_eq_of_choiceIndependence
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
    (first second : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing) :
    definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary first =
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary second := by
  unfold definition57ExactPaperIndicatorProductAtRealization
  rw [propext (independent first second)]

private theorem definition57ExactIndicatorProduct_eq_paperAtReference
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (reference : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
    (supportIdentification :
      Definition57ExactEquation510NonOrderSupport truncated M boundary z0 →
        (Definition57ExactCertifiedOverlapOrderEvent
            truncated M boundary.ambient z0 ↔
          Definition57ExactPaperOverlapOrderEvent reference)) :
    definition57ExactIndicatorProduct truncated M boundary z0 =
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary reference := by
  classical
  by_cases hclusters : ∀ cluster : Definition57ExactCluster M.molecule,
      Definition53TruncatedMoleculeEvent truncated
        (boundary.clusters.molecule cluster) z0
  · have hsupport :
        Definition57ExactEquation510NonOrderSupport
          truncated M boundary z0 :=
      ⟨hclusters, reference.pairEvent⟩
    unfold definition57ExactIndicatorProduct
    unfold definition57ExactPaperIndicatorProductAtRealization
    rw [propext (supportIdentification hsupport)]
  · simp only [not_forall] at hclusters
    rcases hclusters with ⟨cluster, hcluster⟩
    have hzero :
        (∏ current : Definition57ExactCluster M.molecule,
          definition53TruncatedMoleculeIndicator truncated
            (boundary.clusters.molecule current) z0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ cluster)
      exact (definition53TruncatedMoleculeIndicator_eq_zero_iff
        truncated (boundary.clusters.molecule cluster) z0).2 hcluster
    simp only [definition57ExactIndicatorProduct,
      definition57ExactPaperIndicatorProductAtRealization, hzero, zero_mul]

/-- Under the complete named identification Claim, the certified equation-
(5.10) product equals the literal paper product for every selected physical
overlap-time realization.

The reference realization supplies the support-relative comparison with the
certified full reduction.  Choice independence then transports the result to
the requested realization, so both conjuncts of the Claim are used. -/
theorem definition57ExactIndicatorProduct_eq_paperAtRealization_of_identificationClaim
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (reference requested : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary z0 indexing)
    (identification :
      Definition57ExactEquation510OrderFactorIdentificationClaim reference) :
    definition57ExactIndicatorProduct truncated M boundary z0 =
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary requested := by
  calc
    definition57ExactIndicatorProduct truncated M boundary z0 =
        definition57ExactPaperIndicatorProductAtRealization
          truncated M boundary reference :=
      definition57ExactIndicatorProduct_eq_paperAtReference
        reference identification.2
    _ = definition57ExactPaperIndicatorProductAtRealization
          truncated M boundary requested :=
      definition57ExactPaperIndicatorProductAtRealization_eq_of_choiceIndependence
        identification.1 reference requested

end

end Boltzmann.HardSphere
