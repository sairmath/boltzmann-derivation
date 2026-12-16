module

public import Boltzmann.HardSphere.ExactPenroseEquation510UniformCarrierFamily

/-!
# Factorwise naturality of the uniform certified equation-(5.10) family

This file assembles a `Definition510Equation529CarrierExactFactorNaturality`
for the uniform certified equation-(5.10) factor family from an explicit
per-relabeling coherence boundary.

The cluster index transport is genuinely derived: an order-preserving
non-root relabeling carries a raw incidence isomorphism, and the exact
deleted-cluster carrier transports along it by the proved
`deletedClusterEquiv`.  The joined-pair index transport and the three
factor-kind covariance laws are explicit boundary fields.  The joined-pair
transport is constructible in principle from the incidence isomorphism
(post-deletion edges, cluster owners, and joining O-atoms all transport),
but that construction and the covariance of the certified indicators under
a relabeling both mix the per-molecule carrier boundaries chosen at the two
molecules, which the bare uniform boundary family does not relate; they
therefore remain named obligations here.

No inhabitant of the coherence boundary is asserted, and nothing in this
file weakens the assembled naturality: the constructor only reorganizes the
boundary fields across the three-summand index.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- The derived exact-cluster index transport along an order-preserving
non-root relabeling. -/
def definition57ExactEquation510UniformClusterEquiv
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) :
    Definition57ExactCluster source.molecule ≃
      Definition57ExactCluster target.molecule :=
  relabeling.dataIso.incidenceIso.deletedClusterEquiv

/-- The explicit coherence boundary of the uniform certified
equation-(5.10) factor family along order-preserving non-root relabelings.

`pairEquiv` transports the multiplicity-free joined cluster-edge pairs; the
three covariance fields are the factor-kind covariance laws of the uniform
family's normalized factors.  All four fields relate the per-molecule
carrier boundaries chosen at the two molecules, which the bare uniform
boundary family does not constrain, so they are genuine open obligations
and no inhabitant is asserted. -/
structure Definition57ExactEquation510UniformFactorCoherenceBoundary
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell) :
    Type where
  /-- Transport of the multiplicity-free joined cluster-edge pairs. -/
  pairEquiv : ∀ (source target : Definition57OneLayerMolecule ell),
    Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule →
      Definition57ExactJoinedClusterEdgePair source ≃
        Definition57ExactJoinedClusterEdgePair target
  /-- Covariance of the normalized cluster indicator factors. -/
  cluster_covariant : ∀
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (cluster : Definition57ExactCluster source.molecule)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount),
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).factor target
        (Sum.inl
          (definition57ExactEquation510UniformClusterEquiv
            relabeling cluster)) targetZ =
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor source (Sum.inl cluster)
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  /-- Covariance of the normalized joined-pair interaction factors. -/
  pair_covariant : ∀
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount),
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).factor target
        (Sum.inr (Sum.inl (pairEquiv source target relabeling pair)))
        targetZ =
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor source (Sum.inr (Sum.inl pair))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)
  /-- Covariance of the normalized certified order factor. -/
  order_covariant : ∀
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount),
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).factor target (Sum.inr (Sum.inr Unit.unit))
        targetZ =
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor source (Sum.inr (Sum.inr Unit.unit))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ)

namespace Definition57ExactEquation510UniformFactorCoherenceBoundary

variable {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau Lambda Gamma rule}
  {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}

/-- Assemble the complete factorwise naturality of the uniform certified
equation-(5.10) family from the coherence boundary.  The cluster summand
transports along the derived deleted-cluster equivalence, the joined-pair
summand along the boundary's transport, and the order summand is fixed. -/
def toFactorNaturality
    (coherence : Definition57ExactEquation510UniformFactorCoherenceBoundary
      truncated family) :
    Definition510Equation529CarrierExactFactorNaturality
      (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family) where
  indexEquiv source target relabeling :=
    Equiv.sumCongr
      (definition57ExactEquation510UniformClusterEquiv relabeling)
      (Equiv.sumCongr (coherence.pairEquiv source target relabeling)
        (Equiv.refl Unit))
  factor_covariant source target relabeling sourceIndex targetZ := by
    cases sourceIndex with
    | inl cluster =>
        exact coherence.cluster_covariant
          source target relabeling cluster targetZ
    | inr remaining =>
        cases remaining with
        | inl pair =>
            exact coherence.pair_covariant
              source target relabeling pair targetZ
        | inr u =>
            cases u
            exact coherence.order_covariant
              source target relabeling targetZ

/-- The complete uniform equation-(5.10) multiplier is covariant along
every order-preserving non-root relabeling, from the coherence boundary
alone. -/
theorem multiplier_covariant
    (coherence : Definition57ExactEquation510UniformFactorCoherenceBoundary
      truncated family)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).multiplier target targetZ =
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).multiplier source
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) :=
  coherence.toFactorNaturality.multiplier_covariant
    source target relabeling targetZ

end Definition57ExactEquation510UniformFactorCoherenceBoundary

end

end Boltzmann.HardSphere
