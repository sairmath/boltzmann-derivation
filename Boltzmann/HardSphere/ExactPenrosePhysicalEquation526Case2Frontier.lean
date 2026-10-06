module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalCoverage
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport

/-!
# Observable Case-2 frontier of the canonical equation-(5.26) split

In Case 2 of the rooted Penrose selection, exploration stops in the first
rooted component that reaches `Lambda` clusters.  Components operated before
that stopping component are retained in full, while every selected component
outside the operated region through the stopping root is a singleton cluster.

The chronological construction data are not observable in equation (5.26).
This file records their weakest output-facing consequence.  There is an
external root label carried by a `Lambda`-cluster component such that every
component whose external root labels all occur strictly after that label is a
singleton cluster.  The predicate mentions only the labeled output molecule,
its exact components, and physical labels.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## Output-facing frontier predicates -/

/-- A complete component lies strictly after an external-root frontier when
every one of its particle lines carrying a label in `[1,s]` has label larger
than the frontier label. -/
def Definition57ExactComponentAfterExternalRootFrontier
    (s : ℕ) (M : LabeledMolecule) (frontier : Definition510Root s)
    (component : Definition57ExactComponent M) : Prop :=
  ∀ line : M.data.incidence.Line,
    definition57ExactComponentOfLine M line = component →
      M.labels line ∈ Finset.Icc 1 s → frontier.1 < M.labels line

/-- Observable shadow of the Case-2 stopping rule.

The frontier label occurs in a component with exactly `Lambda` clusters, and
every component lying strictly after that frontier is a singleton cluster.
No source forest, total creation schedule, or creation trace occurs in this
predicate. -/
def Definition57ExactHasCase2SingletonFrontier
    (Lambda s : ℕ) (M : LabeledMolecule) : Prop :=
  ∃ frontier : Definition510Root s,
    ∃ saturated : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M saturated = Lambda ∧
        (∃ line : M.data.incidence.Line,
          definition57ExactComponentOfLine M line = saturated ∧
            M.labels line = frontier.1) ∧
        ∀ component : Definition57ExactComponent M,
          Definition57ExactComponentAfterExternalRootFrontier
              s M frontier component →
            definition57ExactComponentClusterNumber M component = 1

/-! ## Transport through strict physical isomorphisms -/

/-- Being strictly after a displayed external-root frontier is preserved and
reflected by every all-label-preserving physical molecule isomorphism. -/
theorem physicalLabeledMoleculeIso_exactComponentAfterExternalRootFrontier_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (s : ℕ) (frontier : Definition510Root s)
    (component : Definition57ExactComponent source) :
    Definition57ExactComponentAfterExternalRootFrontier s target frontier
        (iso.exactComponentEquiv component) ↔
      Definition57ExactComponentAfterExternalRootFrontier s source frontier
        component := by
  constructor
  · intro htarget line howner hlabel
    have htargetOwner :
        definition57ExactComponentOfLine target
            (iso.dataIso.incidenceIso.lineEquiv line) =
          iso.exactComponentEquiv component := by
      rw [← iso.exactComponentEquiv_componentOfLine, howner]
    have htargetLabel :
        target.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈
          Finset.Icc 1 s := by
      rw [iso.label_map]
      exact hlabel
    have hbound := htarget
      (iso.dataIso.incidenceIso.lineEquiv line) htargetOwner htargetLabel
    simpa only [iso.label_map] using hbound
  · intro hsource line howner hlabel
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm line
    have hline : iso.dataIso.incidenceIso.lineEquiv sourceLine = line :=
      iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply line
    have hsourceOwner :
        definition57ExactComponentOfLine source sourceLine = component := by
      apply iso.exactComponentEquiv.injective
      rw [iso.exactComponentEquiv_componentOfLine]
      simpa only [hline] using howner
    have hsourceLabel : source.labels sourceLine ∈ Finset.Icc 1 s := by
      rw [← iso.label_map sourceLine, hline]
      exact hlabel
    have hbound := hsource sourceLine hsourceOwner hsourceLabel
    rw [← iso.label_map sourceLine, hline] at hbound
    exact hbound

/-- The complete observable Case-2 singleton-frontier condition is
preserved and reflected by strict physical molecule isomorphisms. -/
theorem physicalLabeledMoleculeIso_hasCase2SingletonFrontier_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (Lambda s : ℕ) :
    Definition57ExactHasCase2SingletonFrontier Lambda s target ↔
      Definition57ExactHasCase2SingletonFrontier Lambda s source := by
  suffices hmap : ∀ {first second : LabeledMolecule},
      PhysicalLabeledMoleculeIso first second →
        Definition57ExactHasCase2SingletonFrontier Lambda s first →
          Definition57ExactHasCase2SingletonFrontier Lambda s second by
    exact ⟨hmap iso.symm, hmap iso⟩
  intro first second map hfirst
  rcases hfirst with
    ⟨frontier, saturated, hsaturated, ⟨line, howner, hlabel⟩,
      hsingle⟩
  refine ⟨frontier, map.exactComponentEquiv saturated, ?_, ?_, ?_⟩
  · rw [map.exactComponentClusterNumber_map]
    exact hsaturated
  · refine ⟨map.dataIso.incidenceIso.lineEquiv line, ?_, ?_⟩
    · rw [← map.exactComponentEquiv_componentOfLine, howner]
    · exact (map.label_map line).trans hlabel
  · intro component hafter
    let firstComponent := map.exactComponentEquiv.symm component
    have hfirstAfter :
        Definition57ExactComponentAfterExternalRootFrontier
          s first frontier firstComponent := by
      apply (physicalLabeledMoleculeIso_exactComponentAfterExternalRootFrontier_iff
        map s frontier firstComponent).mp
      simpa [firstComponent] using hafter
    have hone := hsingle firstComponent hfirstAfter
    rw [← map.exactComponentClusterNumber_map firstComponent] at hone
    simpa [firstComponent] using hone

/-! ## The exact trace-level Case-2 singleton theorem -/

namespace Definition510CreationTrace

variable {N ell s Lambda : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}

/-- A target component outside the operated Case-2 region through `r0` has
exactly one deleted cluster.  This is the direct molecule-level transport of
the current selection code's quotient-component singleton theorem. -/
theorem targetComponentClusterNumber_eq_one_of_not_mem_componentsThrough_case2
    (trace : Definition510CreationTrace base F.1 schedule target)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    (component : Definition57ExactComponent target)
    (houtside :
      let data := definition510RootedTruncatedPenroseData base s_le_N
      let graphComponent :=
        trace.targetComponentEquivRootedGraphComponent s_le_N component
      (data.graphAt F.1).componentRepresentative graphComponent ∉
        data.componentsThrough F.1 boundary.r0) :
    definition57ExactComponentClusterNumber target component = 1 := by
  let data := definition510RootedTruncatedPenroseData base s_le_N
  let graphComponent :=
    trace.targetComponentEquivRootedGraphComponent s_le_N component
  rw [trace.targetComponentClusterNumber_eq_rootedGraphComponentCard s_le_N,
    data.componentVertices_eq_singleton_of_not_mem_componentsThrough_case2
      Lambda (definition510PossibleOverlapSet base) F boundary graphComponent
        houtside,
    Finset.card_singleton]

end Definition510CreationTrace

/-! ## Components in the operated prefix -/

variable {Cluster Edge Root : Type*}
  [Fintype Cluster] [DecidableEq Cluster]
  [Fintype Edge] [Fintype Root] [LinearOrder Root]

/-- Membership in the operated region through a cutoff is witnessed by a
root no later than that cutoff. -/
private theorem exists_root_le_of_mem_componentsThrough
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (cutoff : Root) (cluster : Cluster)
    (hcluster : cluster ∈ data.componentsThrough F cutoff) :
    ∃ root : Root, root ≤ cutoff ∧
      cluster ∈ data.rootComponentVertices F root := by
  rw [RootedTruncatedPenroseData.componentsThrough,
    Finset.mem_union] at hcluster
  rcases hcluster with hbefore | hcutoff
  · rw [RootedTruncatedPenroseData.componentsBefore,
      Finset.mem_biUnion] at hbefore
    rcases hbefore with ⟨root, hroot, hcluster⟩
    exact ⟨root, (Finset.mem_filter.mp hroot).2.le, hcluster⟩
  · exact ⟨cutoff, le_rfl, hcutoff⟩

/-! ## External root lines in the retained output -/

namespace Definition510RetainedDiscardedRestrictionRealization

variable {N ell s Lambda : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {schedule : Definition510OverlapSchedule base F.1}
  {target : LabeledMolecule}
  {trace : Definition510CreationTrace base F.1 schedule target}

/-- The line in the standalone retained output obtained from the transported
target line carrying a displayed external root label. -/
def retainedExternalRootLine
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (root : Definition510Root s) :
    realization.retainedWithExternalRoots.data.incidence.Line :=
  realization.retainedRestriction.lineEquiv
    ⟨trace.targetExternalRootLine s_le_N root,
      (mem_retainedRestrictionLineCarrier_iff (trace := trace)
        (trace.targetExternalRootLine s_le_N root)).mpr
          (targetExternalRootLine_mem_targetRetainedLines
            (trace := trace) root)⟩

@[simp]
theorem retainedWithExternalRoots_retainedExternalRootLine_label
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (root : Definition510Root s) :
    realization.retainedWithExternalRoots.labels
        (realization.retainedExternalRootLine root) = root.1 := by
  change realization.retained.labels
      (realization.retainedExternalRootLine root) = root.1
  rw [show realization.retained.labels
      (realization.retainedExternalRootLine root) =
        target.labels (trace.targetExternalRootLine s_le_N root) by
      exact realization.retainedLabel_map _]
  exact trace.targetExternalRootLine_label s_le_N root

@[simp]
theorem retainedWithExternalRootsComponentEquiv_componentOf_retainedExternalRootLine
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (root : Definition510Root s) :
    (realization
      |>.retainedWithExternalRootsComponentEquivTargetRetainedComponent
        (definition57ExactComponentOfLine
          realization.retainedWithExternalRoots
          (realization.retainedExternalRootLine root))).1 =
      definition57ExactComponentOfLine target
        (trace.targetExternalRootLine s_le_N root) := by
  change (componentEquivSelectedSource realization.retainedRestriction
      (realization.retained.data.incidence.moleculeComponentOfLine
        realization.retained.wellFormed.lineEndWellFormed
        (realization.retainedExternalRootLine root))).1 = _
  rw [show realization.retainedExternalRootLine root =
      realization.retainedRestriction.lineEquiv
        ⟨trace.targetExternalRootLine s_le_N root,
          (mem_retainedRestrictionLineCarrier_iff (trace := trace)
            (trace.targetExternalRootLine s_le_N root)).mpr
              (targetExternalRootLine_mem_targetRetainedLines
                (trace := trace) root)⟩ by rfl,
    componentEquivSelectedSource_moleculeComponentOfLine_map]
  rfl

/-! ## Case-2 necessity for every exact retained realization -/

/-- Every retained output of a Case-2 selection has the observable singleton
frontier forced by the stopping rule. -/
theorem retainedWithExternalRoots_hasCase2SingletonFrontier
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1) :
    Definition57ExactHasCase2SingletonFrontier Lambda s
      realization.retainedWithExternalRoots := by
  let data := definition510RootedTruncatedPenroseData base s_le_N
  let componentEquiv :=
    realization.retainedWithExternalRootsComponentEquivTargetRetainedComponent
  let saturated : Definition57ExactComponent
      realization.retainedWithExternalRoots :=
    definition57ExactComponentOfLine realization.retainedWithExternalRoots
      (realization.retainedExternalRootLine boundary.r0)
  refine ⟨boundary.r0, saturated, ?_, ?_, ?_⟩
  · rw [realization
      |>.retainedWithExternalRoots_exactComponentClusterNumber_eq_target,
      realization
        |>.retainedWithExternalRootsComponentEquiv_componentOf_retainedExternalRootLine,
      trace.targetComponentClusterNumber_eq_rootedGraphComponentCard s_le_N,
      trace.targetComponentEquiv_componentOf_targetExternalRootLine]
    exact data.boundaryComponent_card_eq_case2 boundary
  · refine ⟨realization.retainedExternalRootLine boundary.r0, rfl, ?_⟩
    exact realization
      |>.retainedWithExternalRoots_retainedExternalRootLine_label boundary.r0
  · intro component hafter
    let targetComponent : Definition57ExactComponent target :=
      (componentEquiv component).1
    let graphComponent :=
      trace.targetComponentEquivRootedGraphComponent s_le_N targetComponent
    have houtside :
        (data.graphAt F.1).componentRepresentative graphComponent ∉
          data.componentsThrough F.1 boundary.r0 := by
      intro hthrough
      rcases exists_root_le_of_mem_componentsThrough data F.1 boundary.r0
          ((data.graphAt F.1).componentRepresentative graphComponent)
          hthrough with ⟨root, hrootLe, hrepresentative⟩
      have hrepresentativeComponent :
          (data.graphAt F.1).componentOf
              ((data.graphAt F.1).componentRepresentative graphComponent) =
            graphComponent :=
        ((data.graphAt F.1).mem_componentVertices_iff graphComponent
          ((data.graphAt F.1).componentRepresentative graphComponent)).mp
            ((data.graphAt F.1)
              |>.componentRepresentative_mem_componentVertices graphComponent)
      have hrootRepresentative :
          (data.graphAt F.1).componentOf (data.rootCluster root) =
            (data.graphAt F.1).componentOf
              ((data.graphAt F.1).componentRepresentative graphComponent) :=
        ((data.graphAt F.1).componentOf_eq_iff
          (data.rootCluster root)
          ((data.graphAt F.1).componentRepresentative graphComponent)).mpr
            ((data.mem_rootComponentVertices_iff F.1 root
              ((data.graphAt F.1).componentRepresentative graphComponent)).mp
                hrepresentative)
      have hrootGraph :
          (data.graphAt F.1).componentOf (data.rootCluster root) =
            graphComponent :=
        hrootRepresentative.trans hrepresentativeComponent
      have howner :
          definition57ExactComponentOfLine
              realization.retainedWithExternalRoots
              (realization.retainedExternalRootLine root) = component := by
        apply componentEquiv.injective
        apply Subtype.ext
        apply (trace.targetComponentEquivRootedGraphComponent s_le_N).injective
        rw [realization
          |>.retainedWithExternalRootsComponentEquiv_componentOf_retainedExternalRootLine,
          trace.targetComponentEquiv_componentOf_targetExternalRootLine]
        exact hrootGraph
      have hrootLineLabel :
          realization.retainedWithExternalRoots.labels
              (realization.retainedExternalRootLine root) ∈
            Finset.Icc 1 s := by
        rw [realization
          |>.retainedWithExternalRoots_retainedExternalRootLine_label]
        exact root.2
      have hrootGt : boundary.r0.1 < root.1 := by
        have := hafter (realization.retainedExternalRootLine root) howner
          hrootLineLabel
        simpa only [realization
          |>.retainedWithExternalRoots_retainedExternalRootLine_label] using this
      exact (not_lt_of_ge hrootLe) hrootGt
    rw [realization
      |>.retainedWithExternalRoots_exactComponentClusterNumber_eq_target]
    exact trace
      |>.targetComponentClusterNumber_eq_one_of_not_mem_componentsThrough_case2
        boundary targetComponent houtside

/-- If a retained output is an exact error representative, its selection
regime must be Case 2 and hence its observable singleton frontier exists. -/
theorem retainedWithExternalRoots_error_hasCase2SingletonFrontier
    {Gamma : ℕ}
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace)
    (two_le_Lambda : 2 ≤ Lambda)
    (herror : Definition57ExactIsFErrorRepresentative
      ⟨Lambda, Gamma⟩ ell s realization.retainedWithExternalRoots) :
    Definition57ExactHasCase2SingletonFrontier Lambda s
      realization.retainedWithExternalRoots := by
  generalize hregime :
    definition510SelectionForestRegime base s_le_N Lambda
      two_le_Lambda F = regime
  cases regime with
  | case1 hall =>
      rcases herror.2.2 with ⟨component, hcomponent, _⟩
      have hsmall := realization
        |>.retainedWithExternalRoots_componentClusterNumber_lt_case1
          two_le_Lambda hall component
      have hcomponent' : definition57ExactComponentClusterNumber
          realization.retainedWithExternalRoots component = Lambda := by
        simpa using hcomponent
      omega
  | case2 boundary =>
      exact realization.retainedWithExternalRoots_hasCase2SingletonFrontier
        boundary

end Definition510RetainedDiscardedRestrictionRealization

/-! ## Canonical equation-(5.26) error outputs -/

/-- The retained molecule of any canonical fixed-trace split that is
classified as an error representative necessarily has the observable
Case-2 singleton frontier. -/
theorem definition510Equation526PhysicalCanonicalSplit_error_hasCase2SingletonFrontier
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1)
    (herror : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s
      (definition510Equation526PhysicalCanonicalSplitBoundary
        source two_le_Lambda schedule trace).physicalEquation526Pair.retained.1) :
    Definition57ExactHasCase2SingletonFrontier parameters.Lambda s
      (definition510Equation526PhysicalCanonicalSplitBoundary
        source two_le_Lambda schedule trace).physicalEquation526Pair.retained.1 := by
  let boundary := definition510Equation526PhysicalCanonicalSplitBoundary
    source two_le_Lambda schedule trace
  change Definition57ExactHasCase2SingletonFrontier parameters.Lambda s
    boundary.realization.retainedWithExternalRoots
  apply boundary.realization
    |>.retainedWithExternalRoots_error_hasCase2SingletonFrontier two_le_Lambda
  exact herror.1

/-! ## Necessary range at the strict physical quotient -/

/-- Necessary output range of the rooted Penrose split on raw physical
equation-(5.26) pairs.  A regular retained molecule needs no extra clause;
an error retained molecule must carry the observable Case-2 frontier. -/
def Definition510Equation526PhysicalPairInCase2FrontierRange
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) : Prop :=
  Definition57PhysicalExactIsFRepresentative parameters ell s
      pair.retained.1 ∨
    (Definition57PhysicalExactIsFErrorRepresentative parameters ell s
        pair.retained.1 ∧
      Definition57ExactHasCase2SingletonFrontier parameters.Lambda s
        pair.retained.1)

/-- The raw necessary-range predicate depends only on the strict physical
isomorphism class of the printed pair. -/
theorem definition510Equation526PhysicalPairInCase2FrontierRange_iff
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters}
    (equivalent :
      Definition510Equation526PhysicalPairEquivalent first second) :
    Definition510Equation526PhysicalPairInCase2FrontierRange second ↔
      Definition510Equation526PhysicalPairInCase2FrontierRange first := by
  rcases equivalent.1 with ⟨iso⟩
  unfold Definition510Equation526PhysicalPairInCase2FrontierRange
  rw [iso.physicalExactIsFRepresentative_iff,
    iso.physicalExactIsFErrorRepresentative_iff,
    physicalLabeledMoleculeIso_hasCase2SingletonFrontier_iff iso]

/-- Every canonical fixed-trace equation-(5.26) pair satisfies the necessary
regular-or-error-with-frontier range condition. -/
theorem definition510Equation526PhysicalCanonicalSplit_pairInCase2FrontierRange
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (schedule : Definition510OverlapSchedule
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1)
    (trace : Definition510CreationTrace
      (definition510Equation525PhysicalUnderlyingBase source.1)
      source.2.1.1 schedule source.2.2.1) :
    Definition510Equation526PhysicalPairInCase2FrontierRange
      (definition510Equation526PhysicalCanonicalSplitBoundary
        source two_le_Lambda schedule trace).physicalEquation526Pair := by
  let boundary := definition510Equation526PhysicalCanonicalSplitBoundary
    source two_le_Lambda schedule trace
  rcases boundary.retainedWithExternalRoots_physicalExactRepresentativeClassification
      with regular | error
  · exact Or.inl regular
  · refine Or.inr ⟨error, ?_⟩
    exact
      definition510Equation526PhysicalCanonicalSplit_error_hasCase2SingletonFrontier
        source two_le_Lambda schedule trace error

/-- Every explicit split boundary, including one with an arbitrary exact
standalone restriction realization, satisfies the same necessary range. -/
theorem definition510Equation526PhysicalSplit_pairInCase2FrontierRange
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalPairInCase2FrontierRange
      split.physicalEquation526Pair := by
  let canonical := definition510Equation526PhysicalCanonicalSplitBoundary
    split.source split.two_le_Lambda split.schedule split.trace
  have hcanonical :
      Definition510Equation526PhysicalPairInCase2FrontierRange
        canonical.physicalEquation526Pair :=
    definition510Equation526PhysicalCanonicalSplit_pairInCase2FrontierRange
      split.source split.two_le_Lambda split.schedule split.trace
  have hclasses : canonical.physicalEquation526PairClass =
      split.physicalEquation526PairClass := by
    exact definition510Equation526PhysicalPairClass_eq_of_commonTrace
      split.source split.two_le_Lambda split.schedule split.trace
      canonical.realization split.realization
  have hequivalent : Definition510Equation526PhysicalPairEquivalent
      canonical.physicalEquation526Pair split.physicalEquation526Pair :=
    (definition510Equation526PhysicalPairClass_eq_iff
      canonical.physicalEquation526Pair split.physicalEquation526Pair).mp
        hclasses
  exact
    (definition510Equation526PhysicalPairInCase2FrontierRange_iff
      hequivalent).mpr hcanonical

/-- Descended necessary-range predicate on strict physical pair classes. -/
def Definition510Equation526PhysicalPairClassInCase2FrontierRange
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) : Prop :=
  Quotient.liftOn pairClass
    Definition510Equation526PhysicalPairInCase2FrontierRange
    (fun _ _ equivalent ↦
      propext
        (definition510Equation526PhysicalPairInCase2FrontierRange_iff
          equivalent).symm)

@[simp]
theorem definition510Equation526PhysicalPairClassInCase2FrontierRange_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    Definition510Equation526PhysicalPairClassInCase2FrontierRange
        (definition510Equation526PhysicalPairClass pair) ↔
      Definition510Equation526PhysicalPairInCase2FrontierRange pair :=
  Iff.rfl

/-- Every strict physical pair class produced by an explicit split boundary
lies in the descended necessary range. -/
theorem definition510Equation526PhysicalSplitPairProjection_inCase2FrontierRange
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalPairClassInCase2FrontierRange
      (definition510Equation526PhysicalSplitPairProjection split) := by
  change Definition510Equation526PhysicalPairInCase2FrontierRange
    split.physicalEquation526Pair
  exact definition510Equation526PhysicalSplit_pairInCase2FrontierRange split

/-- Necessary range theorem for the image of the physical split-pair
projection.  It makes no converse or non-surjectivity claim. -/
theorem definition510Equation526PhysicalPairClassInCase2FrontierRange_of_mem_range
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters)
    (himage : pairClass ∈ Set.range
      (definition510Equation526PhysicalSplitPairProjection
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N))) :
    Definition510Equation526PhysicalPairClassInCase2FrontierRange
      pairClass := by
  rcases himage with ⟨split, rfl⟩
  exact
    definition510Equation526PhysicalSplitPairProjection_inCase2FrontierRange
      split

/-- Surjectivity of the physical split-pair projection would force every
strict printed pair class to satisfy the descended Case-2 frontier range
condition.  This is a necessary consequence only; neither surjectivity nor a
converse range theorem is asserted. -/
theorem definition510Equation526PhysicalPairClassInCase2FrontierRange_of_pairProjection_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (hsurjective : Function.Surjective
      (definition510Equation526PhysicalSplitPairProjection
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N)))
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :
    Definition510Equation526PhysicalPairClassInCase2FrontierRange
      pairClass := by
  rcases hsurjective pairClass with ⟨split, rfl⟩
  exact
    definition510Equation526PhysicalSplitPairProjection_inCase2FrontierRange
      split

end

end Boltzmann.HardSphere
