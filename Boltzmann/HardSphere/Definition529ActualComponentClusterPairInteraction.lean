module

public import Boltzmann.HardSphere.Definition529ActualComponentReconstructionIso
public import Boltzmann.HardSphere.ReductionWitnessComparison
public import Boltzmann.HardSphere.SameLabelPairInteractionNaturality

/-!
# Actual component-cluster interactions on the original physical labels

The already constructed actual cluster isomorphisms transport a pair of
local reconstructed edges to the corresponding ORIGINAL reconstructed
clusters, with the SAME truncated dynamics and initial configuration.
Their exact support and physical-label identities discharge every
same-label transport premise.

The original interaction context may be independently supplied: proved
reduction-witness independence compares it with the transported context.
Neither rule equivariance nor an assumed local oracle is required.
Both source and original contexts are explicit, genuine certificates.

The statements concern actual isomorphic IMAGE edges. Identification with
separate joined-pair presentations still requires their source-edge ancestry.
No multiplicity-free pair indexing, overlap-order product, independent local
prescribed flow, or full equation-(5.14)/(5.59) factorization is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (first second : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule)
    (z0 : Definition51FullConfiguration d N)
    (localContext : Definition57FixedInteractionContext realization.truncated
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule first)
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule second)
      z0)
    (originalContext : Definition57FixedInteractionContext realization.truncated
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev part first).1)
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev part second).1) z0)
    (firstEdge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule first).data.incidence.Edge)
    (secondEdge : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule second).data.incidence.Edge)

/-- Actual local edge interaction is equivalent to interaction of its
actual reconstructed images, even for an independently supplied original
context. All dynamics, labels and initial coordinates remain unchanged. -/
theorem retainedActualComponentClusterPair_edgeInteraction_iff :
    Definition53EdgeInteraction originalContext.toDefinition53InteractionContext
        ((realization.retainedActualComponentReconstructionDataIso Hprev part first
          ).incidenceIso.edgeEquiv firstEdge)
        ((realization.retainedActualComponentReconstructionDataIso Hprev part second
          ).incidenceIso.edgeEquiv secondEdge) ↔
      Definition53EdgeInteraction localContext.toDefinition53InteractionContext
        firstEdge secondEdge := by
  let firstIso := realization.retainedActualComponentReconstructionDataIso Hprev part first
  let secondIso := realization.retainedActualComponentReconstructionDataIso Hprev part second
  have firstSet := (realization.retainedActualComponentCluster_particleSet_eq
    Hprev part first).symm
  have secondSet := (realization.retainedActualComponentCluster_particleSet_eq
    Hprev part second).symm
  have firstLabels := fun line =>
    (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part first line).symm
  have secondLabels := fun line =>
    (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part second line).symm
  let mapped := definition57FixedInteractionContext_isoMap
    (truncated := realization.truncated)
    (first := (realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule first)
    (second := (realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule second)
    (first' := realization.equation510Boundary.clusters.molecule
      (realization.retainedActualComponentClusterEquiv Hprev part first).1)
    (second' := realization.equation510Boundary.clusters.molecule
      (realization.retainedActualComponentClusterEquiv Hprev part second).1)
    firstIso firstSet firstLabels secondIso secondSet secondLabels z0 localContext
  have imageInteraction := definition53EdgeInteraction_isoMap_iff_sameLabels
    (truncated := realization.truncated)
    (first := (realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule first)
    (second := (realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule second)
    (first' := realization.equation510Boundary.clusters.molecule
      (realization.retainedActualComponentClusterEquiv Hprev part first).1)
    (second' := realization.equation510Boundary.clusters.molecule
      (realization.retainedActualComponentClusterEquiv Hprev part second).1)
    firstIso firstSet firstLabels secondIso secondSet secondLabels z0 localContext
    firstEdge secondEdge
  exact (definition57FixedInteractionContext_edgeInteraction_iff originalContext mapped
    (firstIso.incidenceIso.edgeEquiv firstEdge)
    (secondIso.incidenceIso.edgeEquiv secondEdge)).trans imageInteraction

/-- The complete complementary noninteraction predicate has the same
actual-image equality, independently of the original reduction witnesses. -/
theorem retainedActualComponentClusterPair_edgeNoninteraction_iff :
    Definition53EdgeNoninteraction originalContext.toDefinition53InteractionContext
        ((realization.retainedActualComponentReconstructionDataIso Hprev part first
          ).incidenceIso.edgeEquiv firstEdge)
        ((realization.retainedActualComponentReconstructionDataIso Hprev part second
          ).incidenceIso.edgeEquiv secondEdge) ↔
      Definition53EdgeNoninteraction localContext.toDefinition53InteractionContext
        firstEdge secondEdge := by
  classical
  simpa only [Definition53EdgeInteraction, not_not] using
    not_congr (realization.retainedActualComponentClusterPair_edgeInteraction_iff
      Hprev part first second z0 localContext originalContext firstEdge secondEdge)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
