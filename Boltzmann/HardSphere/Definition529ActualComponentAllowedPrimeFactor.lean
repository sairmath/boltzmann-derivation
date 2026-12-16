module

public import Boltzmann.HardSphere.Definition529ActualComponentEndpointPresentation
public import Boltzmann.HardSphere.SameLabelPairInteractionExistence
public import Boltzmann.HardSphere.ReductionWitnessComparison

/-!
# Actual owner-local factors of the original allowed-prime indices

Every original AL-prime index determines an actual potential pair in its
Definition-5.14 owner component. Both complete cluster-owned endpoints are
decoded through the literal component restriction; the actual local raw
edges are recovered from the stored reconstruction certificates. Their
original images and original base-edge ancestry are proved, not assumed.

The original totalized noninteraction factor equals the complement of the
genuine local Definition-5.3 interaction-existence event, at the SAME
truncated dynamics and ambient configuration. Genuine contexts contain both
complete cluster-event witnesses, so the neutral value off either event is
preserved without an event or context-existence hypothesis.

The ORIGINAL AL-prime index still parametrizes this construction. This does
not construct an independently selected local AL-prime boundary, identify
the certified overlap-order factor, prescribe a local flow, or prove a full
operator factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

private theorem actualAllowedEndpoint_exists
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.molecule.data
      target.molecule.data components)
    (endpoint : Definition57ExactClusterEdge source)
    (selected : definition57ExactComponentOfCluster source.molecule endpoint.1 ∈
      components) :
    ∃ localEndpoint : Definition57ExactClusterEdge target,
      definition57ExactClusterEdgeEmbeddingSelectedSource restriction localEndpoint =
        endpoint := by
  obtain ⟨originalCluster, originalEdge⟩ := endpoint
  obtain ⟨localCluster, hcluster⟩ :=
    restriction.deletedClusterEquivSelectedSource.surjective
      ⟨originalCluster, selected⟩
  have howner : (restriction.deletedClusterEquivSelectedSource localCluster).1 =
      originalCluster := congrArg Subtype.val hcluster
  cases howner
  let edgeEquiv := definition57ExactClusterDeletedEdgeEquivSelectedSource
    restriction localCluster
  refine ⟨⟨localCluster, edgeEquiv.symm originalEdge⟩, ?_⟩
  apply definition57ExactClusterEdge_ext
  · rfl
  · exact congrArg Subtype.val (edgeEquiv.apply_symm_apply originalEdge)

private def actualAllowedRawEdge
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (clusters : Definition57ExactClusterReconstructionFamily N ell M)
    (endpoint : Definition57ExactClusterEdge M) :
    (clusters.molecule endpoint.1).data.incidence.Edge :=
  (clusters.realizes endpoint.1).targetEdgeEquiv.symm
    ((clusters.realizes endpoint.1).sourceDeletedEdgeTargetEquiv endpoint.2)

private theorem actualAllowedRawEdge_source
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (clusters : Definition57ExactClusterReconstructionFamily N ell M)
    (endpoint : Definition57ExactClusterEdge M) :
    (clusters.realizes endpoint.1).deletedEdgeEquiv
      ((clusters.molecule endpoint.1).data.incidence.maximalOvSegmentOf
        (actualAllowedRawEdge clusters endpoint)) = endpoint.2 := by
  let reconstruction := clusters.realizes endpoint.1
  apply reconstruction.sourceDeletedEdgeTargetEquiv.injective
  calc
    _ = reconstruction.targetEdgeEquiv (actualAllowedRawEdge clusters endpoint) :=
      (reconstruction.targetEdgeEquiv_source _).symm
    _ = _ := reconstruction.targetEdgeEquiv.apply_symm_apply _

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F)

local notation "Part" => realization.allowedPrimeComponentPart Hprev index
local notation "LocalM" => definition514ActualComponentOneLayerMolecule
  realization.retainedExactFAtRoot Hprev Part
local notation "LocalBoundary" =>
  realization.retainedActualComponentCarrierBoundary Hprev Part
local notation "Restriction" => definition514ActualComponentRestriction
  realization.retainedExactFAtRoot Hprev Part
local notation "OriginalPair" => realization.allowedPrimePair index

private theorem actualAllowedPair_exists :
    ∃ pair : Definition510RetainedPotentialPairRealization LocalM (LocalBoundary).clusters,
      definition57ExactClusterEdgeEmbeddingSelectedSource Restriction pair.first =
          (OriginalPair).first ∧
        definition57ExactClusterEdgeEmbeddingSelectedSource Restriction pair.second =
          (OriginalPair).second := by
  obtain ⟨first, hfirst⟩ := actualAllowedEndpoint_exists
    (source := realization.retained) (target := LocalM) Restriction (OriginalPair).first
    (realization.allowedPrime_clusterOwners_mem_component Hprev index).1
  obtain ⟨second, hsecond⟩ := actualAllowedEndpoint_exists
    (source := realization.retained) (target := LocalM) Restriction (OriginalPair).second
    (realization.allowedPrime_clusterOwners_mem_component Hprev index).2
  have firstOwner := congrArg
    (fun endpoint : Definition57ExactClusterEdge realization.retained => endpoint.1) hfirst
  have secondOwner := congrArg
    (fun endpoint : Definition57ExactClusterEdge realization.retained => endpoint.1) hsecond
  have distinct : first.1 ≠ second.1 := by
    intro equal
    apply (OriginalPair).clusters_ne
    exact firstOwner.symm.trans
      ((congrArg (fun cluster =>
        ((Restriction).deletedClusterEquivSelectedSource cluster).1) equal).trans secondOwner)
  have sameComponent :
      definition57ExactComponentOfCluster (LocalM).molecule first.1 =
        definition57ExactComponentOfCluster (LocalM).molecule second.1 := by
    apply (Restriction).moleculeComponentEquivSelectedSource.injective
    apply Subtype.ext
    change
      ((Restriction).moleculeComponentEquivSelectedSource
        ((LocalM).molecule.data.incidence.deletedClusterToMoleculeComponent first.1)).1 =
      ((Restriction).moleculeComponentEquivSelectedSource
        ((LocalM).molecule.data.incidence.deletedClusterToMoleculeComponent second.1)).1
    exact ((Restriction).moleculeComponentEquivSelectedSource_deletedCluster first.1).trans
      (((congrArg
        (definition57ExactComponentOfCluster realization.retained.molecule) firstOwner).trans
          ((OriginalPair).component_eq.trans (congrArg
            (definition57ExactComponentOfCluster realization.retained.molecule)
            secondOwner).symm)).trans
        ((Restriction).moleculeComponentEquivSelectedSource_deletedCluster second.1).symm)
  exact ⟨{
    first := first
    second := second
    clusters_ne := distinct
    component_eq := sameComponent
    firstEdge := actualAllowedRawEdge (LocalBoundary).clusters first
    secondEdge := actualAllowedRawEdge (LocalBoundary).clusters second
    firstEdge_eq := actualAllowedRawEdge_source (LocalBoundary).clusters first
    secondEdge_eq := actualAllowedRawEdge_source (LocalBoundary).clusters second
  }, hfirst, hsecond⟩

/-- The actual owner-local potential pair of an ORIGINAL AL-prime index.
Both endpoints and raw edges are constructed from the literal restriction
and the actual local reconstruction, without a local-pair existence premise. -/
def retainedActualComponentAllowedPrimePair :
    Definition510RetainedPotentialPairRealization LocalM (LocalBoundary).clusters :=
  Classical.choose (actualAllowedPair_exists realization Hprev index)

/-- Both complete original cluster-owned endpoints are retained exactly. -/
theorem retainedActualComponentAllowedPrimePair_endpoints :
    definition57ExactClusterEdgeEmbeddingSelectedSource Restriction
        (realization.retainedActualComponentAllowedPrimePair Hprev index).first =
        (OriginalPair).first ∧
      definition57ExactClusterEdgeEmbeddingSelectedSource Restriction
        (realization.retainedActualComponentAllowedPrimePair Hprev index).second =
        (OriginalPair).second :=
  Classical.choose_spec (actualAllowedPair_exists realization Hprev index)

/-- Both local endpoints have the literal canonically oriented ORIGINAL
base-edge ancestry, read through the exact segment restriction decoder. -/
theorem retainedActualComponentAllowedPrimePair_sourceEdges :
    realization.sourceDeletedEdge
        ((Restriction).cSkeletonEdgeEquivSelectedSource
          (realization.retainedActualComponentAllowedPrimePair Hprev index).first.2.1).1 =
        index.1.firstEdge ∧
      realization.sourceDeletedEdge
        ((Restriction).cSkeletonEdgeEquivSelectedSource
          (realization.retainedActualComponentAllowedPrimePair Hprev index).second.2.1).1 =
        index.1.secondEdge := by
  obtain ⟨hfirst, hsecond⟩ :=
    realization.retainedActualComponentAllowedPrimePair_endpoints Hprev index
  constructor
  · change realization.sourceDeletedEdge
      (definition57ExactClusterEdgeEmbeddingSelectedSource Restriction
        (realization.retainedActualComponentAllowedPrimePair Hprev index).first).2.1 = _
    rw [hfirst]
    exact realization.allowedPrimePair_first_source index
  · change realization.sourceDeletedEdge
      (definition57ExactClusterEdgeEmbeddingSelectedSource Restriction
        (realization.retainedActualComponentAllowedPrimePair Hprev index).second).2.1 = _
    rw [hsecond]
    exact realization.allowedPrimePair_second_source index

/-- The separately stored ORIGINAL reconstructed raw edges are exactly
the images of the constructed local raw edges under the SAME full isomorphisms. -/
theorem retainedActualComponentAllowedPrimePair_rawEdges :
    HEq (OriginalPair).firstEdge
      ((realization.retainedActualComponentReconstructionDataIso Hprev Part
        (realization.retainedActualComponentAllowedPrimePair Hprev index).first.1
      ).incidenceIso.edgeEquiv
        (realization.retainedActualComponentAllowedPrimePair Hprev index).firstEdge) ∧
    HEq (OriginalPair).secondEdge
      ((realization.retainedActualComponentReconstructionDataIso Hprev Part
        (realization.retainedActualComponentAllowedPrimePair Hprev index).second.1
      ).incidenceIso.edgeEquiv
        (realization.retainedActualComponentAllowedPrimePair Hprev index).secondEdge) := by
  let pair := realization.retainedActualComponentAllowedPrimePair Hprev index
  obtain ⟨hfirst, hsecond⟩ :=
    realization.retainedActualComponentAllowedPrimePair_endpoints Hprev index
  exact ⟨realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev Part pair.first (OriginalPair).first hfirst.symm
      pair.firstEdge (OriginalPair).firstEdge pair.firstEdge_eq (OriginalPair).firstEdge_eq,
    realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev Part pair.second (OriginalPair).second hsecond.symm
      pair.secondEdge (OriginalPair).secondEdge pair.secondEdge_eq (OriginalPair).secondEdge_eq⟩

private theorem actualAllowedInteraction_exists_context
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeInteraction index z0 ↔
      ∃ context : Definition57FixedInteractionContext realization.truncated
        (realization.equation510Boundary.clusters.molecule (OriginalPair).first.1)
        (realization.equation510Boundary.clusters.molecule (OriginalPair).second.1) z0,
        Definition53EdgeInteraction context.toDefinition53InteractionContext
          (OriginalPair).firstEdge (OriginalPair).secondEdge := by
  classical
  constructor
  · intro interaction
    by_cases hfirst : realization.allowedPrimeFirstClusterEvent index z0
    · by_cases hsecond : realization.allowedPrimeSecondClusterEvent index z0
      · refine ⟨realization.interactionContext z0 index hfirst hsecond, ?_⟩
        simpa only [allowedPrimeInteraction, dite_eq_left hfirst, dite_eq_left hsecond] using interaction
      · simp only [allowedPrimeInteraction, dite_eq_left hfirst, dite_eq_right hsecond] at interaction
    · simp only [allowedPrimeInteraction, dite_eq_right hfirst] at interaction
  · rintro ⟨context, interaction⟩
    have hfirst : realization.allowedPrimeFirstClusterEvent index z0 :=
      ⟨context.firstReduction⟩
    have hsecond : realization.allowedPrimeSecondClusterEvent index z0 :=
      ⟨context.secondReduction⟩
    have selectedInteraction :=
      (definition57FixedInteractionContext_edgeInteraction_iff context
        (realization.interactionContext z0 index hfirst hsecond)
        (OriginalPair).firstEdge (OriginalPair).secondEdge).mp interaction
    simpa only [allowedPrimeInteraction, dite_eq_left hfirst, dite_eq_left hsecond]
      using selectedInteraction

private theorem actualAllowedPair_interaction_transport
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (localPair : Definition510RetainedPotentialPairRealization
      (definition514ActualComponentOneLayerMolecule realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part).clusters)
    (originalPair : Definition510RetainedPotentialPairRealization
      realization.retained realization.equation510Boundary.clusters)
    (hfirst : originalPair.first = definition57ExactClusterEdgeEmbeddingSelectedSource
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
      localPair.first)
    (hsecond : originalPair.second = definition57ExactClusterEdgeEmbeddingSelectedSource
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
      localPair.second)
    (z0 : Definition51FullConfiguration d N) :
    (∃ context : Definition57FixedInteractionContext realization.truncated
      (realization.equation510Boundary.clusters.molecule originalPair.first.1)
      (realization.equation510Boundary.clusters.molecule originalPair.second.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        originalPair.firstEdge originalPair.secondEdge) ↔
    (∃ context : Definition57FixedInteractionContext realization.truncated
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        localPair.first.1)
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        localPair.second.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        localPair.firstEdge localPair.secondEdge) := by
  obtain ⟨originalFirst, originalSecond, _distinct, _sameComponent,
    originalFirstEdge, originalSecondEdge, firstPresentation, secondPresentation⟩ := originalPair
  dsimp only at hfirst hsecond ⊢
  subst originalFirst
  subst originalSecond
  have firstRaw := eq_of_heq
    (realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev part localPair.first _ rfl localPair.firstEdge originalFirstEdge
      localPair.firstEdge_eq firstPresentation)
  have secondRaw := eq_of_heq
    (realization.retainedActualComponentEndpointPresentation_rawEdge_heq
      Hprev part localPair.second _ rfl localPair.secondEdge originalSecondEdge
      localPair.secondEdge_eq secondPresentation)
  rw [firstRaw, secondRaw]
  exact definition53_exists_edgeInteraction_isoMap_iff_sameLabels
    (realization.retainedActualComponentReconstructionDataIso Hprev part localPair.first.1)
    (realization.retainedActualComponentCluster_particleSet_eq Hprev part localPair.first.1).symm
    (fun line => (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part localPair.first.1 line).symm)
    (realization.retainedActualComponentReconstructionDataIso Hprev part localPair.second.1)
    (realization.retainedActualComponentCluster_particleSet_eq Hprev part localPair.second.1).symm
    (fun line => (realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev part localPair.second.1 line).symm)
    z0 localPair.firstEdge localPair.secondEdge

/-- The actual totalized original interaction is precisely existence of a
genuine interaction context for its constructed actual owner-local pair.
Both full cluster events, including absence of unexpected precollisions,
are carried by the context's reduction witnesses; no support premise is added. -/
theorem retainedActualComponentAllowedPrime_interaction_iff
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeInteraction index z0 ↔
      ∃ context : Definition57FixedInteractionContext realization.truncated
        ((LocalBoundary).clusters.molecule
          (realization.retainedActualComponentAllowedPrimePair Hprev index).first.1)
        ((LocalBoundary).clusters.molecule
          (realization.retainedActualComponentAllowedPrimePair Hprev index).second.1) z0,
        Definition53EdgeInteraction context.toDefinition53InteractionContext
          (realization.retainedActualComponentAllowedPrimePair Hprev index).firstEdge
          (realization.retainedActualComponentAllowedPrimePair Hprev index).secondEdge := by
  obtain ⟨hfirst, hsecond⟩ :=
    realization.retainedActualComponentAllowedPrimePair_endpoints Hprev index
  exact (actualAllowedInteraction_exists_context realization index z0).trans
    (actualAllowedPair_interaction_transport realization Hprev Part
      (realization.retainedActualComponentAllowedPrimePair Hprev index) OriginalPair
      hfirst.symm hsecond.symm z0)

/-- Pointwise equality with the genuine actual owner-local dynamical
factor. The original neutral value one is included even off either cluster
event. The index is still the ORIGINAL AL-prime index, not an independently
constructed local equation-(5.29) boundary. -/
theorem retainedActualComponentAllowedPrime_noninteractionFactor_eq
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeNoninteractionFactor index z0 =
      1 - penroseEventIndicator
        (∃ context : Definition57FixedInteractionContext realization.truncated
          ((LocalBoundary).clusters.molecule
            (realization.retainedActualComponentAllowedPrimePair Hprev index).first.1)
          ((LocalBoundary).clusters.molecule
            (realization.retainedActualComponentAllowedPrimePair Hprev index).second.1) z0,
          Definition53EdgeInteraction context.toDefinition53InteractionContext
            (realization.retainedActualComponentAllowedPrimePair Hprev index).firstEdge
            (realization.retainedActualComponentAllowedPrimePair Hprev index).secondEdge) := by
  rw [← realization.one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor index z0]
  exact congrArg (fun event : Prop => 1 - penroseEventIndicator event)
    (propext (realization.retainedActualComponentAllowedPrime_interaction_iff Hprev index z0))

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
