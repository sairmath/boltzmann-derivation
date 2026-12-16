module

public import Boltzmann.HardSphere.RootedPenroseCreationClassification

/-!
# Retained root-component carriers in Proposition 5.10

The molecule `M_F` produced by the selected O-creations is not the retained
molecule `M` used later in Proposition 5.10.  The latter keeps exactly the
complete components of `M_F` corresponding to components of `Cl_F` that
contain an external root in `[s]`.  This file defines that restriction on
three exact finite carriers:

* complete molecule components;
* all-O-deleted clusters, including empty-end clusters;
* particle lines, including atom-free lines.

The definitions are transported through the canonical creation-trace graph
isomorphism and the exact auxiliary-graph/molecule-component equivalence.
Every target O-atom is proved to have both deleted-cluster endpoints in the
retained carrier.  Thus discarded components contain no selected O-atom.

No standalone `MoleculeData` is constructed here.  In particular, an
atom-submolecule construction alone cannot recover retained atom-free lines.
The final structure records necessary component, cluster, line, ownership,
and label identifications for any later retained-molecule construction; it
is deliberately not claimed to be sufficient for a full incidence-level
molecule isomorphism.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-! ## Root-containing target components -/

/-- A complete target component is retained when its corresponding component
of `Cl_G` contains at least one externally selected root cluster. -/
def TargetComponentContainsExternalRoot
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (component : Definition57ExactComponent target) : Prop :=
  ∃ root : Definition510Root s,
    (definition510RootedTruncatedPenroseData base s_le_N).rootCluster root ∈
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G
        ).componentVertices
          (trace.targetComponentEquivRootedGraphComponent s_le_N component)

/-- Exact complete-component carrier retained after discarding all components
of `M_G` that contain no external root. -/
def targetRetainedComponents
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    Finset (Definition57ExactComponent target) := by
  classical
  letI : Fintype (Definition57ExactComponent target) := Fintype.ofFinite _
  exact Finset.univ.filter
    (trace.TargetComponentContainsExternalRoot s_le_N)

/-- Exact complete-component carrier discarded from `M_G`. -/
def targetDiscardedComponents
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    Finset (Definition57ExactComponent target) := by
  classical
  letI : Fintype (Definition57ExactComponent target) := Fintype.ofFinite _
  exact Finset.univ \ trace.targetRetainedComponents s_le_N

@[simp]
theorem mem_targetRetainedComponents_iff
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (component : Definition57ExactComponent target) :
    component ∈ trace.targetRetainedComponents s_le_N ↔
      trace.TargetComponentContainsExternalRoot s_le_N component := by
  classical
  simp [targetRetainedComponents]

@[simp]
theorem mem_targetDiscardedComponents_iff
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (component : Definition57ExactComponent target) :
    component ∈ trace.targetDiscardedComponents s_le_N ↔
      component ∉ trace.targetRetainedComponents s_le_N := by
  classical
  simp [targetDiscardedComponents]

theorem targetRetainedComponents_disjoint_targetDiscardedComponents
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    Disjoint (trace.targetRetainedComponents s_le_N)
      (trace.targetDiscardedComponents s_le_N) := by
  classical
  rw [targetDiscardedComponents]
  exact Finset.disjoint_sdiff

theorem component_mem_targetRetainedComponents_or_targetDiscardedComponents
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (component : Definition57ExactComponent target) :
    component ∈ trace.targetRetainedComponents s_le_N ∨
      component ∈ trace.targetDiscardedComponents s_le_N := by
  classical
  by_cases hretained : component ∈
      trace.targetRetainedComponents s_le_N
  · exact Or.inl hretained
  · exact Or.inr ((trace.mem_targetDiscardedComponents_iff
      s_le_N component).mpr hretained)

/-! ## Exact deleted-cluster and line carriers -/

/-- All exact target deleted clusters owned by retained complete components. -/
def targetRetainedDeletedClusters
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    Finset (Definition57ExactCluster target) := by
  classical
  letI : Fintype (Definition57ExactCluster target) := Fintype.ofFinite _
  exact Finset.univ.filter fun cluster =>
    definition57ExactComponentOfCluster target cluster ∈
      trace.targetRetainedComponents s_le_N

/-- All exact target deleted clusters owned by discarded complete
components.  This complement retains clusters represented only by empty
ends. -/
def targetDiscardedDeletedClusters
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    Finset (Definition57ExactCluster target) := by
  classical
  letI : Fintype (Definition57ExactCluster target) := Fintype.ofFinite _
  exact Finset.univ \ trace.targetRetainedDeletedClusters s_le_N

/-- All target particle lines owned by retained complete components. -/
def targetRetainedLines
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    Finset target.data.incidence.Line := by
  classical
  exact target.data.incidence.lineFinset.filter fun line =>
    definition57ExactComponentOfLine target line ∈
      trace.targetRetainedComponents s_le_N

/-- All target particle lines owned by discarded complete components.  The
definition is component-based and therefore does not lose atom-free lines. -/
def targetDiscardedLines
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    Finset target.data.incidence.Line :=
  target.data.incidence.lineFinset \ trace.targetRetainedLines s_le_N

@[simp]
theorem mem_targetRetainedDeletedClusters_iff
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (cluster : Definition57ExactCluster target) :
    cluster ∈ trace.targetRetainedDeletedClusters s_le_N ↔
      definition57ExactComponentOfCluster target cluster ∈
        trace.targetRetainedComponents s_le_N := by
  classical
  letI : Fintype (Definition57ExactCluster target) := Fintype.ofFinite _
  simp [targetRetainedDeletedClusters]

@[simp]
theorem mem_targetDiscardedDeletedClusters_iff
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (cluster : Definition57ExactCluster target) :
    cluster ∈ trace.targetDiscardedDeletedClusters s_le_N ↔
      cluster ∉ trace.targetRetainedDeletedClusters s_le_N := by
  classical
  simp [targetDiscardedDeletedClusters]

@[simp]
theorem mem_targetRetainedLines_iff
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (line : target.data.incidence.Line) :
    line ∈ trace.targetRetainedLines s_le_N ↔
      definition57ExactComponentOfLine target line ∈
        trace.targetRetainedComponents s_le_N := by
  classical
  simp [targetRetainedLines]

@[simp]
theorem mem_targetDiscardedLines_iff
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (line : target.data.incidence.Line) :
    line ∈ trace.targetDiscardedLines s_le_N ↔
      line ∉ trace.targetRetainedLines s_le_N := by
  classical
  simp [targetDiscardedLines]

theorem cluster_mem_targetRetainedDeletedClusters_or_targetDiscardedDeletedClusters
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (cluster : Definition57ExactCluster target) :
    cluster ∈ trace.targetRetainedDeletedClusters s_le_N ∨
      cluster ∈ trace.targetDiscardedDeletedClusters s_le_N := by
  classical
  by_cases hretained : cluster ∈
      trace.targetRetainedDeletedClusters s_le_N
  · exact Or.inl hretained
  · exact Or.inr ((trace.mem_targetDiscardedDeletedClusters_iff
      s_le_N cluster).mpr hretained)

theorem targetRetainedLines_union_targetDiscardedLines
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) :
    trace.targetRetainedLines s_le_N ∪
        trace.targetDiscardedLines s_le_N =
      target.data.incidence.lineFinset := by
  classical
  ext line
  simp [targetDiscardedLines]

/-! ## Exact transport to the static rooted carrier -/

/-- Cumulative reverse deletion preserves the particle-line owner of every
final edge. -/
@[simp]
theorem lineToStartEquiv_lineOfEdge
    {start final : LabeledMolecule}
    (chain : LabeledOCreationChain start final)
    (edge : final.data.incidence.Edge) :
    chain.lineToStartEquiv (final.data.incidence.lineOfEdge edge) =
      start.data.incidence.lineOfEdge (chain.edgeToStart edge) := by
  induction chain with
  | nil => rfl
  | @snoc current target prior created ih =>
      rw [LabeledOCreationChain.lineToStartEquiv_snoc_apply,
        LabeledOCreationChain.edgeToStart_snoc,
        ← created.creation.lineOfEdge_map]
      exact ih (created.creation.edgeMap edge)

/-- The target component of a deleted cluster maps to the static graph
component of its canonically transported base cluster. -/
@[simp]
theorem targetComponentEquivRootedGraphComponent_componentOfCluster
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (cluster : Definition57ExactCluster target) :
    trace.targetComponentEquivRootedGraphComponent s_le_N
        (definition57ExactComponentOfCluster target cluster) =
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G).componentOf
        (trace.baseClusterEquivTargetDeletedCluster.symm cluster) := by
  change (trace.deletedClusterGraphIsoRootedGraphAt s_le_N).componentEquiv
      (target.wellFormed.deletedClusterGraphComponentEquivMoleculeComponent.symm
        (definition57ExactComponentOfCluster target cluster)) = _
  unfold definition57ExactComponentOfCluster
  rw [target.wellFormed
    |>.deletedClusterGraphComponentEquiv_symm_deletedCluster]
  exact (trace.deletedClusterGraphIsoRootedGraphAt s_le_N)
    |>.componentEquiv_componentOf cluster

/-- The static base cluster underlying the exact target cluster of a line is
the complete base component of the corresponding line before all creations. -/
@[simp]
theorem baseClusterEquivTargetDeletedCluster_symm_clusterOfLine
    (trace : Definition510CreationTrace base G schedule target)
    (line : target.data.incidence.Line) :
    trace.baseClusterEquivTargetDeletedCluster.symm
        (definition57ExactClusterOfLine target line) =
      base.1.data.incidence.moleculeComponentOfLine
        base.1.wellFormed.lineEndWellFormed
        (trace.chain.lineToStartEquiv line) := by
  let edge := target.wellFormed.lineEndWellFormed.bottomEndOf line
  change definition510BaseDeletedClusterEquiv base
      (trace.chain.deletedClusterEquiv.symm
        (target.data.incidence.deletedClusterOfEdge edge.1)) = _
  rw [trace.chain.deletedClusterEquiv_symm_deletedClusterOfEdge]
  change definition510BaseDeletedClusterEquiv base
      (base.1.data.incidence.deletedClusterOfEdge
        (trace.chain.edgeToStart edge.1)) = _
  rw [definition510BaseDeletedClusterEquiv_apply_edge,
    definition510BaseClusterOfEdge_eq_clusterOfLine]
  congr 1
  have hline := lineToStartEquiv_lineOfEdge trace.chain edge.1
  rw [target.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at hline
  exact hline.symm

/-- Target line ownership commutes with the exact target/static component
equivalence. -/
@[simp]
theorem targetComponentEquivRootedGraphComponent_componentOfLine
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (line : target.data.incidence.Line) :
    trace.targetComponentEquivRootedGraphComponent s_le_N
        (definition57ExactComponentOfLine target line) =
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G).componentOf
        (base.1.data.incidence.moleculeComponentOfLine
          base.1.wellFormed.lineEndWellFormed
          (trace.chain.lineToStartEquiv line)) := by
  rw [← definition57ExactComponentOfCluster_clusterOfLine target line,
    trace.targetComponentEquivRootedGraphComponent_componentOfCluster,
    trace.baseClusterEquivTargetDeletedCluster_symm_clusterOfLine]

/-! ## External root lines in retained target components -/

/-- The final target line descending from the base line carrying one external
root label in `[s]`.  This is a physical-label construction; no intrinsic
`IsRootLine` assertion is made. -/
def targetExternalRootLine
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) (root : Definition510Root s) :
    target.data.incidence.Line :=
  trace.chain.lineToStartEquiv.symm
    (definition510RootLine base s_le_N root)

@[simp]
theorem lineToStartEquiv_targetExternalRootLine
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) (root : Definition510Root s) :
    trace.chain.lineToStartEquiv
        (trace.targetExternalRootLine s_le_N root) =
      definition510RootLine base s_le_N root := by
  exact trace.chain.lineToStartEquiv.apply_symm_apply _

/-- The transported target line has exactly the displayed external physical
label. -/
@[simp]
theorem targetExternalRootLine_label
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) (root : Definition510Root s) :
    target.labels (trace.targetExternalRootLine s_le_N root) = root.1 := by
  rw [trace.chain.label_lineToStartEquiv,
    trace.lineToStartEquiv_targetExternalRootLine]
  exact definition510RootLine_particleLabel base s_le_N root

/-- The transported external root line belongs to the target component that
corresponds to the static component of its root cluster. -/
@[simp]
theorem targetComponentEquiv_componentOf_targetExternalRootLine
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N) (root : Definition510Root s) :
    trace.targetComponentEquivRootedGraphComponent s_le_N
        (definition57ExactComponentOfLine target
          (trace.targetExternalRootLine s_le_N root)) =
      ((definition510RootedTruncatedPenroseData base s_le_N).graphAt G).componentOf
        ((definition510RootedTruncatedPenroseData base s_le_N).rootCluster
          root) := by
  rw [trace.targetComponentEquivRootedGraphComponent_componentOfLine,
    trace.lineToStartEquiv_targetExternalRootLine]
  rfl

/-- Source-facing external-root-line condition for one complete target
component.  It records a physical label in `[s]`, not intrinsic root-line
status in the molecule layer data. -/
def TargetComponentContainsExternalRootLine
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (component : Definition57ExactComponent target) : Prop :=
  ∃ root : Definition510Root s,
    definition57ExactComponentOfLine target
        (trace.targetExternalRootLine s_le_N root) = component ∧
      target.labels (trace.targetExternalRootLine s_le_N root) = root.1

/-- Every retained target component contains a concrete target line carrying
one external physical root label from `[s]`. -/
theorem targetComponentContainsExternalRootLine_of_mem_retained
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (component : Definition57ExactComponent target)
    (hcomponent : component ∈ trace.targetRetainedComponents s_le_N) :
    trace.TargetComponentContainsExternalRootLine s_le_N component := by
  rw [trace.mem_targetRetainedComponents_iff] at hcomponent
  rcases hcomponent with ⟨root, hroot⟩
  refine ⟨root, ?_, trace.targetExternalRootLine_label s_le_N root⟩
  apply (trace.targetComponentEquivRootedGraphComponent s_le_N).injective
  rw [trace.targetComponentEquiv_componentOf_targetExternalRootLine]
  exact (((definition510RootedTruncatedPenroseData base s_le_N).graphAt G)
    |>.mem_componentVertices_iff _ _).mp hroot

/-- The witness line in every retained component has a physical label in the
literal external root set `[s]`. -/
theorem exists_line_label_mem_Icc_of_mem_targetRetainedComponents
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (component : Definition57ExactComponent target)
    (hcomponent : component ∈ trace.targetRetainedComponents s_le_N) :
    ∃ line : target.data.incidence.Line,
      definition57ExactComponentOfLine target line = component ∧
        target.labels line ∈ Finset.Icc 1 s := by
  rcases trace.targetComponentContainsExternalRootLine_of_mem_retained
    s_le_N component hcomponent with ⟨root, howner, hlabel⟩
  refine ⟨trace.targetExternalRootLine s_le_N root, howner, ?_⟩
  rw [hlabel]
  exact root.2

/-- A target exact cluster is retained exactly when its canonical base
cluster belongs to the union of the `Cl_G` components containing `[s]`. -/
theorem mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion
    (trace : Definition510CreationTrace base G schedule target)
    {s : ℕ} (s_le_N : s ≤ N)
    (cluster : Definition57ExactCluster target) :
    cluster ∈ trace.targetRetainedDeletedClusters s_le_N ↔
      trace.baseClusterEquivTargetDeletedCluster.symm cluster ∈
        (definition510RootedTruncatedPenroseData base s_le_N
          ).rootedComponentUnion G := by
  rw [trace.mem_targetRetainedDeletedClusters_iff,
    trace.mem_targetRetainedComponents_iff]
  unfold TargetComponentContainsExternalRoot
  rw [(definition510RootedTruncatedPenroseData base s_le_N)
    |>.mem_rootedComponentUnion_iff]
  constructor
  · rintro ⟨root, hroot⟩
    refine ⟨root, ?_⟩
    rw [(definition510RootedTruncatedPenroseData base s_le_N)
      |>.mem_rootComponentVertices_iff]
    rw [((definition510RootedTruncatedPenroseData base s_le_N).graphAt G)
      |>.mem_componentVertices_iff] at hroot
    rw [trace.targetComponentEquivRootedGraphComponent_componentOfCluster]
      at hroot
    exact (((definition510RootedTruncatedPenroseData base s_le_N).graphAt G)
      |>.componentOf_eq_iff _ _).mp hroot
  · rintro ⟨root, hroot⟩
    refine ⟨root, ?_⟩
    rw [((definition510RootedTruncatedPenroseData base s_le_N).graphAt G)
      |>.mem_componentVertices_iff]
    rw [trace.targetComponentEquivRootedGraphComponent_componentOfCluster]
    rw [(definition510RootedTruncatedPenroseData base s_le_N)
      |>.mem_rootComponentVertices_iff] at hroot
    exact (((definition510RootedTruncatedPenroseData base s_le_N).graphAt G)
      |>.componentOf_eq_iff _ _).mpr hroot

/-! ## Every selected O-atom lies in the retained region -/

/-- Each deleted-cluster endpoint of a target O-atom transports to the
rooted-component union of the selected static graph. -/
theorem targetOAtom_endpoint_base_mem_rootedComponentUnion
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target)
    (atom : target.data.incidence.OAtom)
    (cluster : Definition57ExactCluster target)
    (hcluster : cluster ∈ target.data.incidence.deletedClusterEndpoints
      target.wellFormed.atomsHaveTwoBottomPorts atom) :
    trace.baseClusterEquivTargetDeletedCluster.symm cluster ∈
      (definition510RootedTruncatedPenroseData base s_le_N
        ).rootedComponentUnion F.1 := by
  let overlap := trace.canonicalTargetOAtomEquivSet atom
  have hstatic : trace.baseClusterEquivTargetDeletedCluster.symm cluster ∈
      (definition510PossibleOverlapGraphAt base F.1).endpoints overlap := by
    rw [trace.canonicalTargetOAtomEquivSet_endpoints_map]
    exact Sym2.mem_map.mpr ⟨cluster, hcluster, rfl⟩
  obtain ⟨first, second, hconnects⟩ :=
    (definition510RootedTruncatedPenroseData base s_le_N)
      |>.exists_edgeJoins overlap.1
  have hrooted :=
    (definition510RootedTruncatedPenroseData base s_le_N)
      |>.selectionForest_edge_endpoints_mem_rootedComponentUnion
        Lambda (definition510PossibleOverlapSet base) F overlap.2 hconnects
  change trace.baseClusterEquivTargetDeletedCluster.symm cluster ∈
    definition510PossibleOverlapEndpoints base overlap.1 at hstatic
  change definition510PossibleOverlapEndpoints base overlap.1 =
    Sym2.mk first second at hconnects
  rw [hconnects] at hstatic
  simp only [Sym2.mem_iff] at hstatic
  rcases hstatic with hfirst | hsecond
  · simpa [hfirst] using hrooted.1
  · simpa [hsecond] using hrooted.2

/-- Both exact deleted-cluster endpoints of every selected target O-atom are
members of the retained cluster carrier. -/
theorem targetOAtom_endpoint_mem_targetRetainedDeletedClusters
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target)
    (atom : target.data.incidence.OAtom)
    (cluster : Definition57ExactCluster target)
    (hcluster : cluster ∈ target.data.incidence.deletedClusterEndpoints
      target.wellFormed.atomsHaveTwoBottomPorts atom) :
    cluster ∈ trace.targetRetainedDeletedClusters s_le_N := by
  rw [trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion]
  exact trace.targetOAtom_endpoint_base_mem_rootedComponentUnion
    F atom cluster hcluster

/-- No selected target O-atom is incident to a discarded exact cluster. -/
theorem targetOAtom_not_endpoint_mem_targetDiscardedDeletedClusters
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target)
    (atom : target.data.incidence.OAtom)
    (cluster : Definition57ExactCluster target)
    (hcluster : cluster ∈ target.data.incidence.deletedClusterEndpoints
      target.wellFormed.atomsHaveTwoBottomPorts atom) :
    cluster ∉ trace.targetDiscardedDeletedClusters s_le_N := by
  intro hdiscarded
  exact (trace.mem_targetDiscardedDeletedClusters_iff s_le_N cluster).mp
    hdiscarded
      (trace.targetOAtom_endpoint_mem_targetRetainedDeletedClusters
        F atom cluster hcluster)

/-! ## Size classification on retained and discarded carriers -/

/-- Case 1 restricted to the exact retained-component subtype. -/
theorem targetRetainedComponentClusterNumber_lt_case1
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    (two_le_Lambda : 2 ≤ Lambda)
    (hall : (definition510RootedTruncatedPenroseData base s_le_N)
      |>.AllRootComponentsSmall Lambda F.1)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target)
    (component : {component : Definition57ExactComponent target //
      component ∈ trace.targetRetainedComponents s_le_N}) :
    definition57ExactComponentClusterNumber target component.1 < Lambda :=
  F.targetComponentClusterNumber_lt_case1
    two_le_Lambda hall trace component.1

/-- Case 2 restricted to the exact retained-component subtype. -/
theorem targetRetainedComponentClusterNumber_le_case2
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target)
    (component : {component : Definition57ExactComponent target //
      component ∈ trace.targetRetainedComponents s_le_N}) :
    definition57ExactComponentClusterNumber target component.1 ≤ Lambda :=
  F.targetComponentClusterNumber_le_case2 boundary trace component.1

/-- In Case 2, every target component attaining `Lambda` clusters is the
component of the boundary root and is therefore retained. -/
theorem targetComponent_mem_retained_of_clusterNumber_eq_case2
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target)
    (component : Definition57ExactComponent target)
    (hcard : definition57ExactComponentClusterNumber target component =
      Lambda) :
    component ∈ trace.targetRetainedComponents s_le_N := by
  let data := definition510RootedTruncatedPenroseData base s_le_N
  let graphComponent :=
    trace.targetComponentEquivRootedGraphComponent s_le_N component
  have hgraphCard :
      ((data.graphAt F.1).componentVertices graphComponent).card =
        Lambda := by
    rw [← trace.targetComponentClusterNumber_eq_rootedGraphComponentCard
      s_le_N component]
    exact hcard
  have hboundary : graphComponent =
      (data.graphAt F.1).componentOf (data.rootCluster boundary.r0) :=
    data.component_eq_boundary_of_card_eq_case2 Lambda
      (definition510PossibleOverlapSet base) F boundary graphComponent
        hgraphCard
  rw [trace.mem_targetRetainedComponents_iff]
  refine ⟨boundary.r0, ?_⟩
  rw [(data.graphAt F.1).mem_componentVertices_iff]
  simpa [data, graphComponent] using hboundary.symm

/-- Case 2 has a unique `Lambda`-cluster component even after restriction to
the retained-component carrier. -/
theorem existsUnique_targetRetainedComponentClusterNumber_eq_case2
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    (boundary : RootedTruncatedPenroseData.ForbiddenCase2Data
      (definition510RootedTruncatedPenroseData base s_le_N) Lambda F.1)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target) :
    ∃! component : {component : Definition57ExactComponent target //
        component ∈ trace.targetRetainedComponents s_le_N},
      definition57ExactComponentClusterNumber target component.1 =
        Lambda := by
  rcases F.existsUnique_targetComponentClusterNumber_eq_case2
      boundary trace with ⟨component, hcard, hunique⟩
  let retainedComponent : {component : Definition57ExactComponent target //
      component ∈ trace.targetRetainedComponents s_le_N} :=
    ⟨component,
      trace.targetComponent_mem_retained_of_clusterNumber_eq_case2
        F boundary component hcard⟩
  refine ⟨retainedComponent, hcard, ?_⟩
  intro other hother
  apply Subtype.ext
  exact hunique other.1 hother

/-- A discarded target component is a singleton at the exact deleted-cluster
level.  This includes components represented by atom-free lines or empty
ends. -/
theorem targetDiscardedComponentClusterNumber_eq_one
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target)
    (component : Definition57ExactComponent target)
    (hdiscarded : component ∈
      trace.targetDiscardedComponents s_le_N) :
    definition57ExactComponentClusterNumber target component = 1 := by
  let data := definition510RootedTruncatedPenroseData base s_le_N
  let graphComponent :=
    trace.targetComponentEquivRootedGraphComponent s_le_N component
  have hnotRetained : component ∉
      trace.targetRetainedComponents s_le_N :=
    (trace.mem_targetDiscardedComponents_iff s_le_N component).mp hdiscarded
  have houtside : (data.graphAt F.1).componentRepresentative graphComponent
      ∉ data.rootedComponentUnion F.1 := by
    intro hrooted
    rcases (data.mem_rootedComponentUnion_iff F.1 _).mp hrooted with
      ⟨root, hroot⟩
    apply hnotRetained
    rw [trace.mem_targetRetainedComponents_iff]
    refine ⟨root, ?_⟩
    rw [(data.graphAt F.1).mem_componentVertices_iff]
    have hrootRepresentative :
        (data.graphAt F.1).componentOf (data.rootCluster root) =
          (data.graphAt F.1).componentOf
            ((data.graphAt F.1).componentRepresentative graphComponent) :=
      ((data.graphAt F.1).componentOf_eq_iff _ _).mpr
        ((data.mem_rootComponentVertices_iff F.1 root _).mp hroot)
    exact hrootRepresentative.trans
      (((data.graphAt F.1).mem_componentVertices_iff graphComponent _).mp
        ((data.graphAt F.1)
          |>.componentRepresentative_mem_componentVertices graphComponent))
  rw [trace.targetComponentClusterNumber_eq_rootedGraphComponentCard s_le_N,
    data.componentVertices_eq_singleton_of_not_mem_rootedComponentUnion
      Lambda (definition510PossibleOverlapSet base) F graphComponent
        houtside,
    Finset.card_singleton]

/-- The exact deleted-cluster fiber of the component owned by a discarded
cluster is literally the singleton containing that cluster. -/
theorem exactClustersInComponent_eq_singleton_of_mem_targetDiscarded
    {s Lambda : ℕ} {s_le_N : s ≤ N}
    (F : Definition510SelectionForest base s_le_N Lambda)
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base F.1 schedule target)
    (cluster : Definition57ExactCluster target)
    (hdiscarded : cluster ∈
      trace.targetDiscardedDeletedClusters s_le_N) :
    definition57ExactClustersInComponent target
        (definition57ExactComponentOfCluster target cluster) =
      {cluster} := by
  have hnotRetained : cluster ∉
      trace.targetRetainedDeletedClusters s_le_N :=
    (trace.mem_targetDiscardedDeletedClusters_iff s_le_N cluster).mp
      hdiscarded
  have hcomponentDiscarded : definition57ExactComponentOfCluster target
      cluster ∈ trace.targetDiscardedComponents s_le_N := by
    rw [trace.mem_targetDiscardedComponents_iff]
    intro hcomponentRetained
    exact hnotRetained
      ((trace.mem_targetRetainedDeletedClusters_iff s_le_N cluster).mpr
        hcomponentRetained)
  have hcard := trace.targetDiscardedComponentClusterNumber_eq_one
    F (definition57ExactComponentOfCluster target cluster)
      hcomponentDiscarded
  change (definition57ExactClustersInComponent target
    (definition57ExactComponentOfCluster target cluster)).card = 1 at hcard
  rcases Finset.card_eq_one.mp hcard with ⟨unique, hsingleton⟩
  have hclusterMem : cluster ∈ definition57ExactClustersInComponent target
      (definition57ExactComponentOfCluster target cluster) := by
    rw [definition57_mem_exactClustersInComponent_iff]
    rfl
  rw [hsingleton, Finset.mem_singleton] at hclusterMem
  simpa [hclusterMem] using hsingleton

end Definition510CreationTrace

/-! ## Explicit carrier-level realization boundary -/

/-- Necessary carrier identifications for a standalone retained molecule.

This structure does not construct the candidate and is not a full
incidence-level isomorphism.  Atom, edge, port, edge-form, parent-order,
layer, and initial-link compatibility must still be supplied by a later
construction.  Its purpose is to prevent any theorem from silently setting
the retained candidate equal to the full creation target `M_F`. -/
structure Definition510RetainedMoleculeCarrierBoundary
    {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base G schedule target)
    (s_le_N : s ≤ N) where
  retained : LabeledMolecule
  componentEquiv : Definition57ExactComponent retained ≃
    {component : Definition57ExactComponent target //
      component ∈ trace.targetRetainedComponents s_le_N}
  clusterEquiv : Definition57ExactCluster retained ≃
    {cluster : Definition57ExactCluster target //
      cluster ∈ trace.targetRetainedDeletedClusters s_le_N}
  lineEquiv : retained.data.incidence.Line ≃
    {line : target.data.incidence.Line //
      line ∈ trace.targetRetainedLines s_le_N}
  clusterComponent_map : ∀ cluster,
    (componentEquiv
      (definition57ExactComponentOfCluster retained cluster)).1 =
        definition57ExactComponentOfCluster target (clusterEquiv cluster).1
  lineComponent_map : ∀ line,
    (componentEquiv
      (definition57ExactComponentOfLine retained line)).1 =
        definition57ExactComponentOfLine target (lineEquiv line).1
  label_map : ∀ line,
    retained.labels line = target.labels (lineEquiv line).1

/-- Named existence boundary for a carrier-faithful retained molecule. -/
def Definition510HasRetainedMoleculeCarrierBoundary
    {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base G schedule target)
    (s_le_N : s ≤ N) : Prop :=
  Nonempty (Definition510RetainedMoleculeCarrierBoundary trace s_le_N)

end

end Boltzmann.HardSphere
