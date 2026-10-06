module

public import Boltzmann.HardSphere.ExactClusterRestrictionRecollisionBridge
public import Boltzmann.HardSphere.RootedPenroseCreationRecollisionCounts
public import Boltzmann.HardSphere.RootedPenroseRetainedRerooting

/-!
# Exact Definition-5.7 representative carried by the retained restriction

This file transfers the exact deleted-cluster invariants of a supplied
Proposition-5.10 creation target to its supplied standalone retained
whole-component restriction.  It then combines those invariants with the
explicit external-root rerooting construction.

Every result remains conditional on both a certified creation trace and an
exact retained/discarded component-restriction realization.  No creation
trace, standalone restriction, or equation-(5.25)--(5.26) reindexing
bijection is constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## Source-exact fibers in the generic restriction language -/

/-- The filtered particle-line carrier used by Definition 5.7 is exactly the
generic deleted-cluster line fiber. -/
def definition57ExactClusterLineSubtypeEquivDeletedClusterLine
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    {line : M.data.incidence.Line //
      line ∈ definition57ExactClusterLines M cluster} ≃
      DeletedClusterLine M.data.incidence
        M.wellFormed.lineEndWellFormed cluster where
  toFun line := ⟨line.1,
    (definition57_mem_exactClusterLines_iff M cluster line.1).mp line.2⟩
  invFun line := ⟨line.1,
    (definition57_mem_exactClusterLines_iff M cluster line.1).mpr line.2⟩
  left_inv line := by
    apply Subtype.ext
    rfl
  right_inv line := by
    apply Subtype.ext
    rfl

/-- Definition 5.7's exact particle number is the cardinality of the generic
deleted-cluster line fiber. -/
theorem definition57ExactClusterParticleNumber_eq_card_deletedClusterLine
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    definition57ExactClusterParticleNumber M cluster =
      Fintype.card (DeletedClusterLine M.data.incidence
        M.wellFormed.lineEndWellFormed cluster) := by
  rw [definition57ExactClusterParticleNumber]
  calc
    (definition57ExactClusterLines M cluster).card =
        Fintype.card {line : M.data.incidence.Line //
          line ∈ definition57ExactClusterLines M cluster} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (DeletedClusterLine M.data.incidence
          M.wellFormed.lineEndWellFormed cluster) :=
      Fintype.card_congr
        (definition57ExactClusterLineSubtypeEquivDeletedClusterLine
          M cluster)

/-- The filtered exact-cluster fiber used by Definition 5.7 is exactly the
generic deleted-cluster fiber of a complete component. -/
def definition57ExactClustersInComponentSubtypeEquiv
    (M : LabeledMolecule) (component : Definition57ExactComponent M) :
    {cluster : Definition57ExactCluster M //
      cluster ∈ definition57ExactClustersInComponent M component} ≃
      DeletedClusterInComponent M.data.incidence component where
  toFun cluster := ⟨cluster.1,
    (definition57_mem_exactClustersInComponent_iff
      M component cluster.1).mp cluster.2⟩
  invFun cluster := ⟨cluster.1,
    (definition57_mem_exactClustersInComponent_iff
      M component cluster.1).mpr cluster.2⟩
  left_inv cluster := by
    apply Subtype.ext
    rfl
  right_inv cluster := by
    apply Subtype.ext
    rfl

/-- Definition 5.7's exact component cluster number is the cardinality of
the generic deleted-cluster fiber of that complete component. -/
theorem definition57ExactComponentClusterNumber_eq_card_deletedClusterFiber
    (M : LabeledMolecule) (component : Definition57ExactComponent M) :
    definition57ExactComponentClusterNumber M component =
      Fintype.card (DeletedClusterInComponent M.data.incidence component) := by
  rw [definition57ExactComponentClusterNumber]
  calc
    (definition57ExactClustersInComponent M component).card =
        Fintype.card {cluster : Definition57ExactCluster M //
          cluster ∈ definition57ExactClustersInComponent M component} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card
          (DeletedClusterInComponent M.data.incidence component) :=
      Fintype.card_congr
        (definition57ExactClustersInComponentSubtypeEquiv M component)

namespace Definition510RetainedDiscardedRestrictionRealization

variable {N ell s Lambda Gamma : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base F.1 schedule target}

/-! ## Exact retained cluster and component carriers -/

/-- The earlier HardSphere component equivalence and the generic restriction
equivalence have the same underlying selected source component.  Recording
this explicitly prevents the two independently introduced interfaces from
silently diverging. -/
@[simp]
theorem componentEquivSelectedSource_val_eq_moleculeComponentEquiv
    {source standalone : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction :
      ComponentRestrictionRealization source standalone components)
    (component : standalone.incidence.MoleculeComponent) :
    (componentEquivSelectedSource restriction component).1 =
      (restriction.moleculeComponentEquivSelectedSource component).1 :=
  rfl

/-- Exact deleted clusters of the rerooted retained molecule correspond to
exactly the target clusters owned by retained complete components.  The
codomain is the trace's literal retained-cluster finset, rather than an
extensionally equivalent component predicate. -/
def retainedClusterEquivTargetRetainedCluster
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Definition57ExactCluster realization.retainedWithExternalRoots ≃
      {cluster : Definition57ExactCluster target //
        cluster ∈ trace.targetRetainedDeletedClusters s_le_N} := by
  change Definition57ExactCluster realization.retained ≃
    {cluster : Definition57ExactCluster target //
      cluster ∈ trace.targetRetainedDeletedClusters s_le_N}
  let carrierEquiv :
      ComponentRestrictionDeletedCluster target.data
          (trace.targetRetainedComponents s_le_N) ≃
        {cluster : Definition57ExactCluster target //
          cluster ∈ trace.targetRetainedDeletedClusters s_le_N} := {
    toFun := fun cluster => ⟨cluster.1,
      (trace.mem_targetRetainedDeletedClusters_iff s_le_N cluster.1).mpr
        cluster.2⟩
    invFun := fun cluster => ⟨cluster.1,
      (trace.mem_targetRetainedDeletedClusters_iff s_le_N cluster.1).mp
        cluster.2⟩
    left_inv := by
      intro cluster
      apply Subtype.ext
      rfl
    right_inv := by
      intro cluster
      apply Subtype.ext
      rfl }
  exact realization.retainedRestriction.deletedClusterEquivSelectedSource.trans
    carrierEquiv

/-- Forgetting the trace-specific retained-cluster proof recovers the
generic component-restriction cluster equivalence. -/
@[simp]
theorem retainedClusterEquivTargetRetainedCluster_val
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (cluster : Definition57ExactCluster
      realization.retainedWithExternalRoots) :
    (realization.retainedClusterEquivTargetRetainedCluster cluster).1 =
      (realization.retainedRestriction
        |>.deletedClusterEquivSelectedSource cluster).1 :=
  rfl

/-- The existing complete-component equivalence is also the exact component
equivalence for the rerooted retained molecule, since rerooting changes only
finish-layer root markers. -/
def retainedWithExternalRootsComponentEquivTargetRetainedComponent
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Definition57ExactComponent realization.retainedWithExternalRoots ≃
      {component : Definition57ExactComponent target //
        component ∈ trace.targetRetainedComponents s_le_N} := by
  change Definition57ExactComponent realization.retained ≃
    {component : Definition57ExactComponent target //
      component ∈ trace.targetRetainedComponents s_le_N}
  exact realization.retainedRestriction.moleculeComponentEquivSelectedSource

/-- The generic exact-component map agrees extensionally with the retained
component map used by the root-extraction layer. -/
@[simp]
theorem retainedWithExternalRootsComponentEquiv_apply_eq_retainedComponentEquiv
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (component : Definition57ExactComponent
      realization.retainedWithExternalRoots) :
    realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent
        component =
      realization.retainedComponentEquivTargetRetainedComponent component := by
  apply Subtype.ext
  rfl

/-! ## Exact particle and component-cluster counts -/

/-- Whole-component restriction, followed by root-marker replacement,
preserves the exact particle count of every retained deleted cluster. -/
theorem retainedWithExternalRoots_exactClusterParticleNumber_eq_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (cluster : Definition57ExactCluster
      realization.retainedWithExternalRoots) :
    definition57ExactClusterParticleNumber
        realization.retainedWithExternalRoots cluster =
      definition57ExactClusterParticleNumber target
        (realization.retainedClusterEquivTargetRetainedCluster cluster).1 := by
  change definition57ExactClusterParticleNumber realization.retained cluster = _
  rw [definition57ExactClusterParticleNumber_eq_card_deletedClusterLine,
    definition57ExactClusterParticleNumber_eq_card_deletedClusterLine]
  let selected :=
    realization.retainedRestriction.deletedClusterEquivSelectedSource cluster
  have hcount := realization.retainedRestriction.card_deletedClusterLine_eq
    selected
  have hpreimage :
      realization.retainedRestriction.deletedClusterEquivSelectedSource.symm
          selected = cluster :=
    realization.retainedRestriction.deletedClusterEquivSelectedSource
      |>.symm_apply_apply cluster
  rw [hpreimage] at hcount
  exact hcount.symm

/-- Whole-component restriction, followed by root-marker replacement,
preserves the exact number of deleted clusters in every retained complete
component. -/
theorem retainedWithExternalRoots_exactComponentClusterNumber_eq_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (component : Definition57ExactComponent
      realization.retainedWithExternalRoots) :
    definition57ExactComponentClusterNumber
        realization.retainedWithExternalRoots component =
      definition57ExactComponentClusterNumber target
        (realization
          |>.retainedWithExternalRootsComponentEquivTargetRetainedComponent
            component).1 := by
  change definition57ExactComponentClusterNumber realization.retained component = _
  rw [definition57ExactComponentClusterNumber_eq_card_deletedClusterFiber,
    definition57ExactComponentClusterNumber_eq_card_deletedClusterFiber]
  exact realization.retainedRestriction.card_deletedClusterInComponent_eq
    component

/-- The Lemma-5.5 particle cap transfers through the exact retained
restriction to every cluster of the rerooted retained molecule. -/
theorem retainedWithExternalRoots_exactClusterParticleNumber_le
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (cluster : Definition57ExactCluster
      realization.retainedWithExternalRoots) :
    definition57ExactClusterParticleNumber
        realization.retainedWithExternalRoots cluster ≤ Lambda := by
  rw [realization
    |>.retainedWithExternalRoots_exactClusterParticleNumber_eq_target]
  exact trace.targetExactClusterParticleNumber_le_of_baseComponentsBounded
    hbounded
    (realization.retainedClusterEquivTargetRetainedCluster cluster).1

/-- Whole-component restriction, followed by root-marker replacement,
preserves the public Definition-5.7 recollision number of every retained
deleted cluster. -/
theorem retainedWithExternalRoots_exactClusterRecollisionNumber_eq_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (cluster : Definition57ExactCluster
      realization.retainedWithExternalRoots) :
    definition57ExactClusterRecollisionNumber
        realization.retainedWithExternalRoots cluster =
      definition57ExactClusterRecollisionNumber target
        (realization.retainedClusterEquivTargetRetainedCluster cluster).1 := by
  change definition57ExactClusterRecollisionNumber
      realization.retained cluster = _
  rw [definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber,
    definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber]
  exact realization.retainedRestriction
    |>.deletedClusterRecollisionNumber_eq_selectedSource cluster

/-- The Lemma-5.5 recollision cap transfers through the exact retained
restriction to every cluster of the rerooted retained molecule. -/
theorem retainedWithExternalRoots_exactClusterRecollisionNumber_le
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (cluster : Definition57ExactCluster
      realization.retainedWithExternalRoots) :
    definition57ExactClusterRecollisionNumber
        realization.retainedWithExternalRoots cluster ≤ (Gamma : ℤ) := by
  rw [realization
    |>.retainedWithExternalRoots_exactClusterRecollisionNumber_eq_target]
  exact trace.targetExactClusterRecollisionNumber_le_of_baseComponentsBounded
    hbounded
    (realization.retainedClusterEquivTargetRetainedCluster cluster).1

/-- The selected creation graph is a forest, and restriction to its union of
retained whole components preserves that literal multigraph property.
Rerooting changes no incidence data. -/
theorem retainedWithExternalRoots_exactClusterGraphIsForest
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda) :
    Definition57ExactClusterGraphIsForest
      realization.retainedWithExternalRoots := by
  change Definition57ExactClusterGraphIsForest realization.retained
  apply realization.retainedRestriction.deletedClusterGraph_isForest_of_source
  exact trace.targetExactClusterGraphIsForest_of_selectionForest
    s_le_N Lambda two_le_Lambda F rfl

/-- The retained rerooted molecule uses only labels from the printed ambient
particle interval `[1,N]`. -/
theorem retainedWithExternalRoots_labelSet_subset_full
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    realization.retainedWithExternalRoots.labels.labelSet ⊆
      Finset.Icc 1 N := by
  change realization.retained.labels.labelSet ⊆ Finset.Icc 1 N
  intro label hlabel
  have hunion : label ∈
      realization.retained.labels.labelSet ∪
        realization.discarded.labels.labelSet :=
    Finset.mem_union_left _ hlabel
  rw [realization.retainedLabelSet_union_discardedLabelSet_eq_full] at hunion
  exact hunion

/-! ## Exact discarded one-layer and particle-bound clauses -/

/-- The standalone discarded whole-component restriction remains in the
same physical layer as the creation target. -/
theorem discarded_isSingleLayerAt
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Definition57IsSingleLayerAt ell realization.discarded := by
  rcases trace.target_isSingleLayerAt with ⟨hlow, hhigh⟩
  constructor
  · rw [← realization.discardedRestriction.bounds_eq]
    exact hlow
  · rw [← realization.discardedRestriction.bounds_eq]
    exact hhigh

/-- Exact particle number is preserved for every cluster of the discarded
whole-component restriction. -/
theorem discarded_exactClusterParticleNumber_eq_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (cluster : Definition57ExactCluster realization.discarded) :
    definition57ExactClusterParticleNumber realization.discarded cluster =
      definition57ExactClusterParticleNumber target
        (realization.discardedRestriction
          |>.deletedClusterEquivSelectedSource cluster).1 := by
  rw [definition57ExactClusterParticleNumber_eq_card_deletedClusterLine,
    definition57ExactClusterParticleNumber_eq_card_deletedClusterLine]
  let selected := realization.discardedRestriction
    |>.deletedClusterEquivSelectedSource cluster
  have hcount := realization.discardedRestriction.card_deletedClusterLine_eq
    selected
  have hpreimage :
      realization.discardedRestriction.deletedClusterEquivSelectedSource.symm
          selected = cluster :=
    realization.discardedRestriction.deletedClusterEquivSelectedSource
      |>.symm_apply_apply cluster
  rw [hpreimage] at hcount
  exact hcount.symm

/-- The base Lemma-5.5 particle cap transfers to every exact discarded
cluster. -/
theorem discarded_exactClusterParticleNumber_le
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (cluster : Definition57ExactCluster realization.discarded) :
    definition57ExactClusterParticleNumber realization.discarded cluster ≤
      Lambda := by
  rw [realization.discarded_exactClusterParticleNumber_eq_target]
  exact trace.targetExactClusterParticleNumber_le_of_baseComponentsBounded
    hbounded
    (realization.discardedRestriction
      |>.deletedClusterEquivSelectedSource cluster).1

/-- Exact public Definition-5.7 recollision number is preserved for every
cluster of the discarded whole-component restriction. -/
theorem discarded_exactClusterRecollisionNumber_eq_target
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (cluster : Definition57ExactCluster realization.discarded) :
    definition57ExactClusterRecollisionNumber realization.discarded cluster =
      definition57ExactClusterRecollisionNumber target
        (realization.discardedRestriction
          |>.deletedClusterEquivSelectedSource cluster).1 := by
  rw [definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber,
    definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber]
  exact realization.discardedRestriction
    |>.deletedClusterRecollisionNumber_eq_selectedSource cluster

/-- The base Lemma-5.5 recollision cap transfers to every exact discarded
cluster. -/
theorem discarded_exactClusterRecollisionNumber_le
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (cluster : Definition57ExactCluster realization.discarded) :
    definition57ExactClusterRecollisionNumber realization.discarded cluster ≤
      (Gamma : ℤ) := by
  rw [realization.discarded_exactClusterRecollisionNumber_eq_target]
  exact trace.targetExactClusterRecollisionNumber_le_of_baseComponentsBounded
    hbounded
    (realization.discardedRestriction
      |>.deletedClusterEquivSelectedSource cluster).1

/-- Every exact cluster of the discarded C-molecule satisfies the inherited
Definition-5.7 particle and recollision bounds. -/
theorem discarded_exactEveryClusterWithinBounds
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base) :
    Definition57ExactEveryClusterWithinBounds
      ⟨Lambda, Gamma⟩ realization.discarded := by
  intro cluster
  exact ⟨realization.discarded_exactClusterParticleNumber_le
      hbounded cluster,
    realization.discarded_exactClusterRecollisionNumber_le hbounded cluster⟩

/-! ## Case-1 and Case-2 component counts -/

/-- In Penrose Case 1, every complete component of the retained standalone
molecule contains strictly fewer than `Lambda` exact deleted clusters. -/
theorem retainedWithExternalRoots_componentClusterNumber_lt_case1
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hall : (definition510RootedTruncatedPenroseData base s_le_N)
      |>.AllRootComponentsSmall Lambda F.1)
    (component : Definition57ExactComponent
      realization.retainedWithExternalRoots) :
    definition57ExactComponentClusterNumber
        realization.retainedWithExternalRoots component < Lambda := by
  rw [realization
    |>.retainedWithExternalRoots_exactComponentClusterNumber_eq_target]
  exact trace.targetRetainedComponentClusterNumber_lt_case1
    F two_le_Lambda hall
    (realization
      |>.retainedWithExternalRootsComponentEquivTargetRetainedComponent
        component)

/-- In Penrose Case 2, every complete component of the retained standalone
molecule contains at most `Lambda` exact deleted clusters. -/
theorem retainedWithExternalRoots_componentClusterNumber_le_case2
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    (component : Definition57ExactComponent
      realization.retainedWithExternalRoots) :
    definition57ExactComponentClusterNumber
        realization.retainedWithExternalRoots component ≤ Lambda := by
  rw [realization
    |>.retainedWithExternalRoots_exactComponentClusterNumber_eq_target]
  exact trace.targetRetainedComponentClusterNumber_le_case2
    F boundary
    (realization
      |>.retainedWithExternalRootsComponentEquivTargetRetainedComponent
        component)

/-- In Penrose Case 2, exactly one complete component of the retained
standalone molecule contains `Lambda` exact deleted clusters. -/
theorem existsUnique_retainedWithExternalRoots_componentClusterNumber_eq_case2
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1) :
    ∃! component : Definition57ExactComponent
        realization.retainedWithExternalRoots,
      definition57ExactComponentClusterNumber
        realization.retainedWithExternalRoots component = Lambda := by
  let componentEquiv :=
    realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent
  rcases trace.existsUnique_targetRetainedComponentClusterNumber_eq_case2
      F boundary with ⟨targetComponent, htargetCard, htargetUnique⟩
  let retainedComponent := componentEquiv.symm targetComponent
  refine ⟨retainedComponent, ?_, ?_⟩
  · change definition57ExactComponentClusterNumber
      realization.retainedWithExternalRoots retainedComponent = Lambda
    rw [realization
      |>.retainedWithExternalRoots_exactComponentClusterNumber_eq_target]
    have hmap : componentEquiv retainedComponent = targetComponent :=
      componentEquiv.apply_symm_apply targetComponent
    rw [hmap]
    exact htargetCard
  · intro other hother
    apply componentEquiv.injective
    rw [componentEquiv.apply_symm_apply]
    apply htargetUnique (componentEquiv other)
    rw [← realization
      |>.retainedWithExternalRoots_exactComponentClusterNumber_eq_target]
    exact hother

/-! ## Exact representative predicates -/

/-- Given any compatible exact recollision bound, all common Definition-5.7
representative clauses follow.  The direct theorem below supplies this bound
from component-restriction transport. -/
theorem retainedWithExternalRoots_commonRepresentativeConditions_of_recollision
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (hrecollision : ∀ cluster : Definition57ExactCluster
        realization.retainedWithExternalRoots,
      definition57ExactClusterRecollisionNumber
        realization.retainedWithExternalRoots cluster ≤ (Gamma : ℤ)) :
    Definition57ExactCommonRepresentativeConditions
      ⟨Lambda, Gamma⟩ ell s realization.retainedWithExternalRoots := by
  rcases realization.retainedWithExternalRoots_rootAndLayerConditions with
    ⟨hell, hsingle, hroots, hcoverage⟩
  refine ⟨hell, hsingle, hroots, hcoverage, ?_, ?_⟩
  · intro cluster
    exact ⟨realization.retainedWithExternalRoots_exactClusterParticleNumber_le
      hbounded cluster, hrecollision cluster⟩
  · exact realization.retainedWithExternalRoots_exactClusterGraphIsForest
      two_le_Lambda

/-- Case 1 gives a literal exact `F_Lambda` representative from any supplied
compatible exact recollision bound. -/
theorem retainedWithExternalRoots_isFRepresentative_of_recollision
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (hrecollision : ∀ cluster : Definition57ExactCluster
        realization.retainedWithExternalRoots,
      definition57ExactClusterRecollisionNumber
        realization.retainedWithExternalRoots cluster ≤ (Gamma : ℤ))
    (hall : (definition510RootedTruncatedPenroseData base s_le_N)
      |>.AllRootComponentsSmall Lambda F.1) :
    Definition57ExactIsFRepresentative ⟨Lambda, Gamma⟩ ell s
      realization.retainedWithExternalRoots :=
  ⟨realization
      |>.retainedWithExternalRoots_commonRepresentativeConditions_of_recollision
        two_le_Lambda hbounded hrecollision,
    realization.retainedWithExternalRoots_componentClusterNumber_lt_case1
      two_le_Lambda hall⟩

/-- Case 2 gives a literal exact `F_Lambda^err` representative from any
supplied compatible exact recollision bound. -/
theorem retainedWithExternalRoots_isFErrorRepresentative_of_recollision
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (hrecollision : ∀ cluster : Definition57ExactCluster
        realization.retainedWithExternalRoots,
      definition57ExactClusterRecollisionNumber
        realization.retainedWithExternalRoots cluster ≤ (Gamma : ℤ))
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1) :
    Definition57ExactIsFErrorRepresentative ⟨Lambda, Gamma⟩ ell s
      realization.retainedWithExternalRoots :=
  ⟨realization
      |>.retainedWithExternalRoots_commonRepresentativeConditions_of_recollision
        two_le_Lambda hbounded hrecollision,
    realization.retainedWithExternalRoots_componentClusterNumber_le_case2
      boundary,
    realization
      |>.existsUnique_retainedWithExternalRoots_componentClusterNumber_eq_case2
        boundary⟩

/-- General classification adapter for a supplied compatible exact
recollision bound. -/
theorem retainedWithExternalRoots_exactRepresentativeClassification_of_recollision
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (hrecollision : ∀ cluster : Definition57ExactCluster
        realization.retainedWithExternalRoots,
      definition57ExactClusterRecollisionNumber
        realization.retainedWithExternalRoots cluster ≤ (Gamma : ℤ)) :
    Definition57ExactIsFRepresentative ⟨Lambda, Gamma⟩ ell s
        realization.retainedWithExternalRoots ∨
      Definition57ExactIsFErrorRepresentative ⟨Lambda, Gamma⟩ ell s
        realization.retainedWithExternalRoots := by
  generalize hregime :
    definition510SelectionForestRegime base s_le_N Lambda
      two_le_Lambda F = regime
  cases regime with
  | case1 hall =>
      exact Or.inl
        (realization.retainedWithExternalRoots_isFRepresentative_of_recollision
          two_le_Lambda hbounded hrecollision hall)
  | case2 boundary =>
      exact Or.inr
        (realization
          |>.retainedWithExternalRoots_isFErrorRepresentative_of_recollision
            two_le_Lambda hbounded hrecollision boundary)

/-- All common exact Definition-5.7 clauses for the rerooted retained
molecule follow from the bounded base, the certified creation trace, and the
supplied exact whole-component restriction. -/
theorem retainedWithExternalRoots_commonRepresentativeConditions
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base) :
    Definition57ExactCommonRepresentativeConditions
      ⟨Lambda, Gamma⟩ ell s realization.retainedWithExternalRoots :=
  realization
    |>.retainedWithExternalRoots_commonRepresentativeConditions_of_recollision
      two_le_Lambda hbounded
        (realization.retainedWithExternalRoots_exactClusterRecollisionNumber_le
          hbounded)

/-- Case 1 produces the literal exact Definition-5.7 regular
representative. -/
theorem retainedWithExternalRoots_isFRepresentative
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (hall : (definition510RootedTruncatedPenroseData base s_le_N)
      |>.AllRootComponentsSmall Lambda F.1) :
    Definition57ExactIsFRepresentative ⟨Lambda, Gamma⟩ ell s
      realization.retainedWithExternalRoots :=
  realization.retainedWithExternalRoots_isFRepresentative_of_recollision
    two_le_Lambda hbounded
      (realization.retainedWithExternalRoots_exactClusterRecollisionNumber_le
        hbounded)
    hall

/-- Case 2 produces the literal exact Definition-5.7 error
representative. -/
theorem retainedWithExternalRoots_isFErrorRepresentative
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1) :
    Definition57ExactIsFErrorRepresentative ⟨Lambda, Gamma⟩ ell s
      realization.retainedWithExternalRoots :=
  realization
    |>.retainedWithExternalRoots_isFErrorRepresentative_of_recollision
      two_le_Lambda hbounded
        (realization.retainedWithExternalRoots_exactClusterRecollisionNumber_le
          hbounded)
      boundary

/-- Exact Proposition-5.10 Part-1 classification of the standalone retained
molecule.  It is conditional on the supplied creation trace and supplied
whole-component restriction realization, but has no additional cluster-bound
or graph-transport premise. -/
theorem retainedWithExternalRoots_exactRepresentativeClassification
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (hbounded : Definition55AllComponentsBounded
      (Lambda := Lambda) (Gamma := Gamma) base) :
    Definition57ExactIsFRepresentative ⟨Lambda, Gamma⟩ ell s
        realization.retainedWithExternalRoots ∨
      Definition57ExactIsFErrorRepresentative ⟨Lambda, Gamma⟩ ell s
        realization.retainedWithExternalRoots :=
  realization
    |>.retainedWithExternalRoots_exactRepresentativeClassification_of_recollision
      two_le_Lambda hbounded
        (realization.retainedWithExternalRoots_exactClusterRecollisionNumber_le
          hbounded)

end Definition510RetainedDiscardedRestrictionRealization

end

end Boltzmann.HardSphere
