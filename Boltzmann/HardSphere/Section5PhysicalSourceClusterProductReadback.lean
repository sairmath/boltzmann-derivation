module

public import Boltzmann.HardSphere.Section5PhysicalEquation525PaperSource

/-!
# The original base component product is the actual created cluster product

The actual creation trace transports every original particle line and its
deleted-cluster owner. The actual component restriction then identifies
each base component's physical subset with the corresponding reconstructed
created cluster's physical subset. Reading Definition 5.1 on those SAME
subsets proves equality of the two existing product maps at every input and
time, without dynamics uniqueness, support restrictions or a flow equality
premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem chain_lineOfEdge
    {start target : LabeledMolecule} (chain : LabeledOCreationChain start target)
    (edge : target.data.incidence.Edge) :
    start.data.incidence.lineOfEdge (chain.edgeToStart edge) =
      chain.lineToStartEquiv (target.data.incidence.lineOfEdge edge) := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      change _ = prior.lineToStartEquiv (created.creation.lineEquiv _)
      rw [LabeledOCreationChain.edgeToStart_snoc, ih, created.creation.lineOfEdge_map]

private theorem trace_owner
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
    {target : LabeledMolecule} (trace : Definition510CreationTrace base G schedule target)
    (line : target.data.incidence.Line) :
    trace.baseClusterEquivTargetDeletedCluster.symm (definition57ExactClusterOfLine target line) =
      base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed
        (trace.chain.lineToStartEquiv line) := by
  let edge := (target.wellFormed.lineEndWellFormed.bottomEndOf line).1
  change definition510BaseDeletedClusterEquiv base
    (trace.chain.deletedClusterEquiv.symm (target.data.incidence.deletedClusterOfEdge edge)) = _
  rw [trace.chain.deletedClusterEquiv_symm_deletedClusterOfEdge]
  change base.1.data.incidence.moleculeComponentOfEdge (trace.chain.edgeToStart edge) = _
  rw [definition510BaseClusterOfEdge_eq_clusterOfLine]
  have lines := chain_lineOfEdge trace.chain edge
  change base.1.data.incidence.lineOfEdge (trace.chain.edgeToStart edge) =
    trace.chain.lineToStartEquiv (target.data.incidence.lineOfEdge edge) at lines
  rw [lines, target.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]

section Trace

variable {d N ell k : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
  {base : Definition55FullOneLayerCMolecule N ell}
  {IsComponent : Definition55ComponentRealizationPredicate N ell}
  (components : Definition510Equation527InteractionBoundary (k := k) truncated IsComponent base)
  (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  (trace : Definition510CreationTrace base G schedule M.molecule)

private def componentIndex (cluster : Definition57ExactCluster M.molecule) : Definition55ComponentLabel k :=
  components.components.componentEquiv.symm (trace.baseClusterEquivTargetDeletedCluster.symm cluster)

private def retainedLines (cluster : Definition57ExactCluster M.molecule) :
    Definition57ExactClusterLine M cluster ≃
      ComponentRestrictionLine base.1.data
        (components.componentRestriction (componentIndex truncated components M trace cluster)).sourceWellFormed.lineEndWellFormed
        {components.components.componentEquiv (componentIndex truncated components M trace cluster)} :=
  Equiv.subtypeEquiv trace.chain.lineToStartEquiv (fun line => by
    rw [base.1.data.mem_linesInMoleculeComponents_iff]
    change definition57ExactClusterOfLine M.molecule line = cluster ↔
      base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed
        (trace.chain.lineToStartEquiv line) ∈
          {components.components.componentEquiv (componentIndex truncated components M trace cluster)}
    rw [Finset.mem_singleton, ← trace_owner trace line]
    change _ ↔ trace.baseClusterEquivTargetDeletedCluster.symm _ =
      components.components.componentEquiv
        (components.components.componentEquiv.symm (trace.baseClusterEquivTargetDeletedCluster.symm cluster))
    rw [Equiv.apply_symm_apply]
    exact trace.baseClusterEquivTargetDeletedCluster.symm.injective.eq_iff.symm)

private def clusterLineToComponent (cluster : Definition57ExactCluster M.molecule) :
    (boundary.clusters.molecule cluster).data.incidence.Line ≃
      (components.components.component (componentIndex truncated components M trace cluster)).data.incidence.Line :=
  ((boundary.clusters.realizes cluster).lineEquiv.trans
    (retainedLines truncated components M trace cluster)).trans
      (components.componentRestriction (componentIndex truncated components M trace cluster)).lineEquiv

private theorem particleLabel_read
    (cluster : Definition57ExactCluster M.molecule)
    (line : (boundary.clusters.molecule cluster).data.incidence.Line) :
    (components.components.component (componentIndex truncated components M trace cluster)).particleLabel
        (clusterLineToComponent truncated components M boundary trace cluster line) =
      (boundary.clusters.molecule cluster).particleLabel line := by
  let original := (boundary.clusters.realizes cluster).lineEquiv line
  have componentLabel := components.componentLineLabel (componentIndex truncated components M trace cluster)
    (retainedLines truncated components M trace cluster original)
  have originalLabel := (boundary.clusters.realizes cluster).label_eq line
  have baseLabel := trace.chain.label_lineToStartEquiv original.1
  apply Subtype.ext
  exact (congrArg Subtype.val componentLabel).trans (originalLabel.trans baseLabel).symm

private theorem particleSet_eq (cluster : Definition57ExactCluster M.molecule) :
    (boundary.clusters.molecule cluster).particleSet =
      (components.components.component (componentIndex truncated components M trace cluster)).particleSet := by
  ext label
  constructor
  · intro member
    obtain ⟨line, named⟩ := (boundary.clusters.molecule cluster).lineLabelEquiv.surjective ⟨label, member⟩
    have name : (components.components.component (componentIndex truncated components M trace cluster)).particleLabel
        (clusterLineToComponent truncated components M boundary trace cluster line) = label :=
      (particleLabel_read truncated components M boundary trace cluster line).trans (congrArg Subtype.val named)
    exact name ▸ (components.components.component (componentIndex truncated components M trace cluster)).particleLabel_mem _
  · intro member
    obtain ⟨line, named⟩ :=
      (components.components.component (componentIndex truncated components M trace cluster)).lineLabelEquiv.surjective
        ⟨label, member⟩
    let localLine := (clusterLineToComponent truncated components M boundary trace cluster).symm line
    have name := particleLabel_read truncated components M boundary trace cluster localLine
    rw [(clusterLineToComponent truncated components M boundary trace cluster).apply_symm_apply] at name
    have same : (boundary.clusters.molecule cluster).particleLabel localLine = label :=
      name.symm.trans (congrArg Subtype.val named)
    rw [← same]
    exact (boundary.clusters.molecule cluster).particleLabel_mem localLine

private theorem partialRead_congr
    (first second : Definition51ParticleSubset N) (same : first = second)
    (label : Definition46ParticleLabel N) (inFirst : label ∈ first) (inSecond : label ∈ second)
    (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    definition51PartialFlowMap truncated.partialDynamics first time
        (definition51RestrictConfiguration first initial) ⟨label, inFirst⟩ =
      definition51PartialFlowMap truncated.partialDynamics second time
        (definition51RestrictConfiguration second initial) ⟨label, inSecond⟩ := by
  subst second
  rfl

include trace in
/-- The existing base-component product and the existing created-cluster
product are the SAME physical map at every time, by the actual trace's
particle-label and component-restriction identifications. -/
theorem definition510CreationTrace_componentProduct_eq_clusterProduct
    (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    definition56ComponentPartialProductFlowMap truncated components.components time initial =
      definition51AmbientComposedPartialFlowMap truncated.partialDynamics
        (definition57PhysicalClusterSubsets M boundary) time initial := by
  funext label
  have covered : label ∈ Finset.univ.biUnion components.components.particleSubsets.subset := by
    rw [components.components.particleSubsets_cover]
    exact Finset.mem_univ _
  obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
  let originalIndex := (definition46ParticleLabelEquivFin k).symm index
  let cluster := trace.baseClusterEquivTargetDeletedCluster
    (components.components.componentEquiv originalIndex)
  have indexRead : componentIndex truncated components M trace cluster = originalIndex := by
    simp only [componentIndex, cluster, Equiv.symm_apply_apply]
  have subsets : (definition57PhysicalClusterSubsets M boundary).subset ((Fintype.equivFin _) cluster) =
      components.components.particleSubsets.subset index := by
    change (boundary.clusters.molecule ((Fintype.equivFin _).symm ((Fintype.equivFin _) cluster))).particleSet = _
    rw [Equiv.symm_apply_apply, particleSet_eq truncated components M boundary trace, indexRead]
    rfl
  have first := definition51AmbientComposedPartialFlowMap_apply_mem truncated.partialDynamics
    components.components.particleSubsets time initial index label member
  have second := definition51AmbientComposedPartialFlowMap_apply_mem truncated.partialDynamics
    (definition57PhysicalClusterSubsets M boundary) time initial ((Fintype.equivFin _) cluster)
      label (subsets.symm ▸ member)
  exact first.trans ((partialRead_congr truncated _ _ subsets label
    (subsets.symm ▸ member) member time initial).symm.trans second.symm)

end Trace

/-- On the ORIGINAL physical source and its EXISTING AL(F) component data,
the base component product equals the canonical created cluster product
without choosing a new source representative or imposing a support event. -/
theorem definition510PhysicalSource_componentProduct_eq_createdClusterProduct
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (allowed : Definition510Equation525PhysicalSourceAllowedBoundary truncated source)
    (time : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    definition56ComponentPartialProductFlowMap truncated allowed.interaction.components time initial =
      definition51AmbientComposedPartialFlowMap truncated.partialDynamics
        (definition57PhysicalClusterSubsets
          (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
            (definition510Equation525PhysicalForget source))
          (definition510PhysicalCreatedCanonicalCarrierBoundary
            (definition510Equation525PhysicalForget source)).toExactBoundary) time initial := by
  obtain ⟨schedule, ⟨trace⟩⟩ := source.2.2.2
  exact definition510CreationTrace_componentProduct_eq_clusterProduct truncated allowed.interaction
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule (definition510Equation525PhysicalForget source))
    (definition510PhysicalCreatedCanonicalCarrierBoundary (definition510Equation525PhysicalForget source)).toExactBoundary
    trace time initial

end
end Boltzmann.HardSphere
