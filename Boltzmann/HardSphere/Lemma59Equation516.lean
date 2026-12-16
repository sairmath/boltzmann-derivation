module

public import Boltzmann.HardSphere.ExactPenroseEquation510
public import Boltzmann.HardSphere.Lemma59TruncatedIndicatorBound

/-!
# Lemma 5.9, equation (5.16): the O-atom half at the certified boundary

Locked source: arXiv:2408.07818v3, Lemma 5.9 and equation (5.16), printed
page 42; Definition 5.7(1) and equation (5.10), printed page 41; Remark 5.4,
printed page 40.

For a molecule with O-atoms the paper's proof of Lemma 5.9 reads (5.10)
factor by factor.  Each cluster factor `1^{Λ,Γ}_{M_j}` is at most `1_{M_j}`
by the C-molecule case, each joined-pair factor `1_{(M_j,e)∼(M_j',e')}` is at
most the natural overlap indicator `1_{e overlaps e'}` by Remark 5.4, and the
order factor `1_≺` is carried across unchanged.  That is equation (5.16).

This file proves (5.16) for the certified-boundary indicator of equation
(5.10), whose definition is literally that three-factor product.  The
natural-overlap event of a joined pair reuses the pair's own fixed interaction
context, with Remark 5.4's overlap in place of Definition 5.3's interaction.

The paper adds that the right-hand side of (5.16) "exactly equals `1_M`".
That identification, of the product with the equation-(3.8) indicator of the
O-molecule itself, is not made here: it needs the Definition-3.8 event of the
whole one-layer molecule with O-atoms on the ambient carrier, which this
development does not yet state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal BigOperators

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- The natural-overlap witness of a joined cluster-edge pair: the pair's fixed
interaction context, with Remark 5.4's natural overlap in place of Definition
5.3's interaction. -/
structure Definition57ExactJoinedPairOverlapWitness
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) where
  context : Definition57FixedInteractionContext truncated
    (boundary.clusters.molecule (boundary.joinedPair pair).first.1)
    (boundary.clusters.molecule (boundary.joinedPair pair).second.1) z0
  overlap : Definition53NaturalEdgeOverlap
    context.toDefinition53InteractionContext
    (boundary.joinedPair pair).firstEdge
    (boundary.joinedPair pair).secondEdge

/-- The event `e overlaps with e'` of equation (5.16) for one joined pair. -/
def Definition57ExactJoinedPairOverlapEvent
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) : Prop :=
  Nonempty (Definition57ExactJoinedPairOverlapWitness truncated M boundary z0 pair)

/-- Its real-valued indicator. -/
noncomputable def definition57ExactJoinedPairOverlapIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) : ℝ :=
  definition57PropositionIndicator
    (Definition57ExactJoinedPairOverlapEvent truncated M boundary z0 pair)

/-- Remark 5.4 at a joined pair: interaction implies natural overlap. -/
theorem definition57ExactJoinedPairOverlapEvent_of_interaction
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {z0 : Definition51FullConfiguration d N}
    {pair : Definition57ExactJoinedClusterEdgePair M}
    (hinteraction : Definition57ExactJoinedPairInteractionEvent truncated M boundary z0 pair) :
    Definition57ExactJoinedPairOverlapEvent truncated M boundary z0 pair :=
  hinteraction.elim fun witness => ⟨⟨witness.context, witness.interaction.naturalOverlap⟩⟩

private theorem propositionIndicator_nonneg (event : Prop) :
    0 ≤ definition57PropositionIndicator event := by
  classical
  unfold definition57PropositionIndicator
  split_ifs <;> norm_num

private theorem propositionIndicator_mono {first second : Prop} (h : first → second) :
    definition57PropositionIndicator first ≤ definition57PropositionIndicator second := by
  classical
  unfold definition57PropositionIndicator
  split_ifs with hfirst hsecond
  · exact le_rfl
  · exact absurd (h hfirst) hsecond
  · norm_num
  · exact le_rfl

/-- The joined-pair interaction indicator is at most the overlap indicator. -/
theorem definition57ExactJoinedPairInteractionIndicator_le_overlapIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    definition57ExactJoinedPairInteractionIndicator truncated M boundary z0 pair ≤
      definition57ExactJoinedPairOverlapIndicator truncated M boundary z0 pair :=
  propositionIndicator_mono definition57ExactJoinedPairOverlapEvent_of_interaction

/-- The right-hand side of equation (5.16): the product of the cluster
indicators `1_{M_j}`, the joined-pair overlap indicators, and the order factor
`1_≺`. -/
noncomputable def definition57Equation516RightHandSide
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  (∏ cluster : Definition57ExactCluster M.molecule,
    definition38MoleculeIndicator truncated (boundary.clusters.molecule cluster) z0) *
    (∏ pair : Definition57ExactJoinedClusterEdgePair M,
      definition57ExactJoinedPairOverlapIndicator truncated M boundary z0 pair) *
    definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated M boundary.ambient z0)

private theorem clusterIndicator_nonneg
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    0 ≤ definition53TruncatedMoleculeIndicator truncated M z0 := by
  classical
  unfold definition53TruncatedMoleculeIndicator
  split_ifs <;> norm_num

/-- **Lemma 5.9, equation (5.16).**  The certified-boundary truncated indicator
of equation (5.10) is at most the product of the cluster indicators `1_{M_j}`,
the joined-pair overlap indicators, and the order factor. -/
theorem lemma59_equation516
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactTruncatedMoleculeIndicator truncated M boundary z0 ≤
      definition57Equation516RightHandSide truncated M boundary z0 := by
  unfold definition57ExactTruncatedMoleculeIndicator definition57ExactIndicatorProduct
    definition57Equation516RightHandSide
  have hclusters : (∏ cluster : Definition57ExactCluster M.molecule,
        definition53TruncatedMoleculeIndicator truncated
          (boundary.clusters.molecule cluster) z0) ≤
      ∏ cluster : Definition57ExactCluster M.molecule,
        definition38MoleculeIndicator truncated (boundary.clusters.molecule cluster) z0 :=
    Finset.prod_le_prod₀ (fun cluster _ => clusterIndicator_nonneg truncated _ z0)
      fun cluster _ => lemma59_definition53TruncatedMoleculeIndicator_le truncated _ z0
  have hpairs : (∏ pair : Definition57ExactJoinedClusterEdgePair M,
        definition57ExactJoinedPairInteractionIndicator truncated M boundary z0 pair) ≤
      ∏ pair : Definition57ExactJoinedClusterEdgePair M,
        definition57ExactJoinedPairOverlapIndicator truncated M boundary z0 pair :=
    Finset.prod_le_prod₀ (fun pair _ => propositionIndicator_nonneg _)
      fun pair _ =>
        definition57ExactJoinedPairInteractionIndicator_le_overlapIndicator
          truncated M boundary z0 pair
  refine mul_le_mul (mul_le_mul hclusters hpairs
    (Finset.prod_nonneg fun pair _ => propositionIndicator_nonneg _)
    (Finset.prod_nonneg fun cluster _ => definition38MoleculeIndicator_nonneg truncated _ z0))
    le_rfl (propositionIndicator_nonneg _) ?_
  exact mul_nonneg
    (Finset.prod_nonneg fun cluster _ => definition38MoleculeIndicator_nonneg truncated _ z0)
    (Finset.prod_nonneg fun pair _ => propositionIndicator_nonneg _)

end

end Boltzmann.HardSphere
