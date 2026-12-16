module

public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairTransport

/-!
# Ambient coherence and the derived equation-(5.10) covariance laws

The uniform factor coherence boundary demands three normalized,
chart-conjugated covariance laws.  This file derives all three from a
strictly weaker, chart-free ambient coherence boundary whose clauses state
the paper's representation independence directly: along every
order-preserving non-root relabeling the two per-molecule carrier
boundaries use the same ambient particle set, intertwined line labels,
equal reconstructed cluster molecules, and equivalent joined-pair and
overlap-order events at every shared ambient configuration.

The chart computation is proved here: with equal particle sets and
intertwined labels, the zero-filled merged configurations produced by the
two normalized carrier charts agree, so every normalized factor value
reduces to an ambient value at one common configuration, where the ambient
clauses apply.  The ambient clauses themselves remain the named open
boundary; nothing here asserts an inhabitant.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Chart-free ambient coherence of a uniform carrier boundary family along
order-preserving non-root relabelings.

The clauses relate the per-molecule boundaries chosen at two molecules,
which the bare uniform family does not constrain; no inhabitant is
asserted.  Audit (see `ExactPenroseEquation510CoherenceAudit`): because
every ambient realization pins its particle set to the literal image of
the line labels, the label-intertwining clause forces the physical labels
to be preserved along every relabeling
(`Definition57ExactEquation510AmbientCoherenceBoundary.labels_preserved`),
so this boundary is strictly stronger than the paper's representation
independence, which compares the two boundaries only up to the induced
permutation of the ambient particles.  The permutation-conjugated
restatement is staged work; the derivations below remain valid for any
inhabitant. -/
structure Definition57ExactEquation510AmbientCoherenceBoundary
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (family :
      Definition57ExactEquation510UniformCarrierBoundaryFamily N ell) :
    Prop where
  particleSet_eq : ∀ {source target : Definition57OneLayerMolecule ell},
    Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule →
      (family target).ambient.particleSet =
        (family source).ambient.particleSet
  lineLabel_intertwine : ∀
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (line : source.molecule.data.incidence.Line),
    ((family target).ambient.lineLabelEquiv
        (relabeling.dataIso.incidenceIso.lineEquiv line)).1 =
      ((family source).ambient.lineLabelEquiv line).1
  cluster_molecule_eq : ∀
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (cluster : Definition57ExactCluster source.molecule),
    (family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv
          relabeling cluster) =
      (family source).clusters.molecule cluster
  pair_event_iff : ∀
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source)
    (z0 : Definition51FullConfiguration d N),
    Definition57ExactJoinedPairInteractionEvent truncated target
        (family target) z0
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair) ↔
      Definition57ExactJoinedPairInteractionEvent truncated source
        (family source) z0 pair
  order_event_iff : ∀
    {source target : Definition57OneLayerMolecule ell}
    (_relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (z0 : Definition51FullConfiguration d N),
    Definition57ExactCertifiedOverlapOrderEvent truncated target
        (family target).ambient z0 ↔
      Definition57ExactCertifiedOverlapOrderEvent truncated source
        (family source).ambient z0

/-! ## The chart computation -/

/-- With equal ambient particle sets and intertwined line labels, the two
zero-filled merged configurations produced by the normalized carrier charts
agree at every normalized target configuration. -/
theorem definition57ExactEquation510_merged_eq
    {source target : Definition57OneLayerMolecule ell}
    {sourceBoundary : Definition57ExactEquation510CarrierBoundary
      N ell source}
    {targetBoundary : Definition57ExactEquation510CarrierBoundary
      N ell target}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (hset : targetBoundary.ambient.particleSet =
      sourceBoundary.ambient.particleSet)
    (hlabel : ∀ line : source.molecule.data.incidence.Line,
      (targetBoundary.ambient.lineLabelEquiv
          (relabeling.dataIso.incidenceIso.lineEquiv line)).1 =
        (sourceBoundary.ambient.lineLabelEquiv line).1)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    definition51MergeConfiguration targetBoundary.ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          targetBoundary).symm targetZ) 0 =
      definition51MergeConfiguration sourceBoundary.ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          sourceBoundary).symm
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) 0 := by
  funext label
  by_cases hmemS : label ∈ sourceBoundary.ambient.particleSet
  · have hmemT : label ∈ targetBoundary.ambient.particleSet := by
      rw [hset]; exact hmemS
    rw [definition51MergeConfiguration_apply_mem _ _ _ label hmemT,
      definition51MergeConfiguration_apply_mem _ _ _ label hmemS]
    show targetZ
        (Identity.equivFin (targetBoundary.ambient.lineLabelEquiv.symm
          ⟨label, hmemT⟩)) =
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
        relabeling.dataIso targetZ
        (Identity.equivFin (sourceBoundary.ambient.lineLabelEquiv.symm
          ⟨label, hmemS⟩))
    rw [definition57MoleculeDataIsoConfigurationEquiv_apply,
      Equiv.symm_apply_apply]
    have hline : targetBoundary.ambient.lineLabelEquiv.symm
        ⟨label, hmemT⟩ =
        relabeling.dataIso.incidenceIso.lineEquiv
          (sourceBoundary.ambient.lineLabelEquiv.symm ⟨label, hmemS⟩) := by
      rw [Equiv.symm_apply_eq]
      refine Subtype.ext ?_
      rw [hlabel (sourceBoundary.ambient.lineLabelEquiv.symm
        ⟨label, hmemS⟩)]
      rw [Equiv.apply_symm_apply]
    rw [hline]
    rfl
  · have hmemT : label ∉ targetBoundary.ambient.particleSet := by
      rw [hset]; exact hmemS
    rw [definition51MergeConfiguration_apply_not_mem _ _ _ label hmemT,
      definition51MergeConfiguration_apply_not_mem _ _ _ label hmemS]
    rfl

/-! ## The derived covariance laws -/

namespace Definition57ExactEquation510AmbientCoherenceBoundary

variable {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau Lambda Gamma rule}
  {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}

/-- The normalized cluster indicator factors are covariant. -/
theorem cluster_covariant_derived
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated family)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (cluster : Definition57ExactCluster source.molecule)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).factor target
        (Sum.inl
          (definition57ExactEquation510UniformClusterEquiv
            relabeling cluster)) targetZ =
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor source (Sum.inl cluster)
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  show definition53TruncatedMoleculeIndicator truncated
      ((family target).clusters.molecule
        (definition57ExactEquation510UniformClusterEquiv
          relabeling cluster))
      (definition51MergeConfiguration (family target).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family target)).symm targetZ) 0) =
    definition53TruncatedMoleculeIndicator truncated
      ((family source).clusters.molecule cluster)
      (definition51MergeConfiguration (family source).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family source)).symm
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) 0)
  rw [coherence.cluster_molecule_eq relabeling cluster,
    definition57ExactEquation510_merged_eq relabeling
      (coherence.particleSet_eq relabeling)
      (coherence.lineLabel_intertwine relabeling) targetZ]

/-- The normalized joined-pair interaction factors are covariant. -/
theorem pair_covariant_derived
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated family)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).factor target
        (Sum.inr (Sum.inl
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair))) targetZ =
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor source (Sum.inr (Sum.inl pair))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  show definition57ExactJoinedPairInteractionIndicator truncated target
      (family target)
      (definition51MergeConfiguration (family target).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family target)).symm targetZ) 0)
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair) =
    definition57ExactJoinedPairInteractionIndicator truncated source
      (family source)
      (definition51MergeConfiguration (family source).ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d)
          (family source)).symm
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) 0)
      pair
  rw [definition57ExactEquation510_merged_eq relabeling
    (coherence.particleSet_eq relabeling)
    (coherence.lineLabel_intertwine relabeling) targetZ]
  exact congrArg definition57PropositionIndicator
    (propext (coherence.pair_event_iff relabeling pair _))

/-- The normalized certified order factor is covariant. -/
theorem order_covariant_derived
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated family)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family).factor target (Sum.inr (Sum.inr Unit.unit))
        targetZ =
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor source (Sum.inr (Sum.inr Unit.unit))
        (definition57MoleculeDataIsoConfigurationEquiv (d := d)
          relabeling.dataIso targetZ) := by
  show definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated target
        (family target).ambient
        (definition51MergeConfiguration
          (family target).ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            (family target)).symm targetZ) 0)) =
    definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent truncated source
        (family source).ambient
        (definition51MergeConfiguration
          (family source).ambient.particleSet
          ((definition57ExactEquation510CarrierChart (d := d)
            (family source)).symm
            (definition57MoleculeDataIsoConfigurationEquiv (d := d)
              relabeling.dataIso targetZ)) 0))
  rw [definition57ExactEquation510_merged_eq relabeling
    (coherence.particleSet_eq relabeling)
    (coherence.lineLabel_intertwine relabeling) targetZ]
  exact congrArg definition57PropositionIndicator
    (propext (coherence.order_event_iff relabeling _))

/-! ## Assembly -/

/-- The complete normalized coherence boundary, derived from ambient
coherence alone. -/
def toUniformFactorCoherenceBoundary
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated family) :
    Definition57ExactEquation510UniformFactorCoherenceBoundary
      truncated family :=
  Definition57ExactEquation510UniformFactorCoherenceBoundary.ofDerivedPairEquiv
    truncated family
    coherence.cluster_covariant_derived
    coherence.pair_covariant_derived
    coherence.order_covariant_derived

/-- The complete factorwise naturality of the uniform equation-(5.10)
family, derived from ambient coherence alone. -/
def toFactorNaturality
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated family) :
    Definition510Equation529CarrierExactFactorNaturality
      (definition57ExactEquation510UniformTruncatedFactorFamily
        truncated family) :=
  coherence.toUniformFactorCoherenceBoundary.toFactorNaturality

end Definition57ExactEquation510AmbientCoherenceBoundary

end

end Boltzmann.HardSphere
