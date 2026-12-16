module

public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalLayers
public import Boltzmann.Estimates.Section15QuantitativeLowerPrefixLayerCut
public import Boltzmann.HardSphere.LayerCutFQualification
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport
public import Boltzmann.Combinatorics.FiniteMultigraphForestReflection

/-!
# Section 15 tree, file 9: the layer cuts of `M°` below the top

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.18 and 3.20(1a), (1c)
(printed pages 25–32) and the removal on printed page 178.

The first part is generic. An isomorphism of the actual layer cuts of two
labeled molecules transports Definition 3.20(1a) without its root cap and the
cluster forest of (1c), through the existing Definition 5.7 bridges for
layer cuts (`clusterBounds_of_layerCutIso`, ...). This is the argument of the
Case 1 lower prefix, stated for an arbitrary pair.

The second part builds, for every layer of `M°` other than the top, the
existing layer-local `LayerCutCorrespondence` with the same layer of `M`. No
isolated top root occurs below the top, so the restriction maps give
equivalences of all literal carriers of the layer. Hence (1a) and (1c) below
the top transport from `M` to `M°`. The bottom initial-link multigraph is
compared through an injective line map and a complete link equivalence
(isolated roots are isolated vertices), so its forest property transports in
every case, including `ℓ = 1`.

Nonclaims: the top layer is not compared here, and no representative
predicate is assembled.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeRemoval

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.HardSphere Boltzmann.Combinatorics
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeLowerPrefix

noncomputable section

/-! ## Generic transport along an isomorphism of actual layer cuts -/

section Generic

variable (parameters : MoleculeData.Definition320Parameters) (A B : LabeledMolecule)
  (a : AtomLayer A.data.layers.bounds) (b : AtomLayer B.data.layers.bounds)

/-- Definition 3.20(1a), cluster part, along a layer-cut isomorphism. -/
theorem clusterBounds_of_layerCutIso (same : a.1 = b.1)
    (iso : MoleculeDataIso (A.data.layerCutMoleculeData A.wellFormed a)
      (B.data.layerCutMoleculeData B.wellFormed b))
    (clause : MoleculeData.ExactDefinition320ClauseAAt parameters B.data B.wellFormed b)
    (cluster : A.data.ExactLayerCluster a) :
    A.data.exactLayerClusterParticleNumber a cluster ≤ parameters.clusterCap a.1 ∧
      A.data.exactLayerClusterRecollisionNumber A.wellFormed a cluster ≤
        (parameters.recollisionCap : ℤ) := by
  have original := layerCut_clusterBounds_of_clauseA parameters B b clause
  have restricted := ((MoleculeDataIso.toPulledPhysicalIso (A.layerCut a)
    (B.layerCut b).wellFormed iso).exactEveryClusterWithinBounds_iff
      (layerCutDefinition57Parameters parameters b.1)).mp original
  have bound := restricted (layerCutDefinition57ClusterEquiv A a cluster)
  rw [← layerCutDefinition57ClusterParticleNumber_map,
    ← layerCutDefinition57ClusterRecollisionNumber_map] at bound
  rw [same]
  exact bound

/-- Definition 3.20(1a), component part, along a layer-cut isomorphism. -/
theorem componentClusterNumber_lt_of_layerCutIso (same : a.1 = b.1)
    (iso : MoleculeDataIso (A.data.layerCutMoleculeData A.wellFormed a)
      (B.data.layerCutMoleculeData B.wellFormed b))
    (clause : MoleculeData.ExactDefinition320ClauseAAt parameters B.data B.wellFormed b)
    (component : A.data.ExactLayerComponent a) :
    A.data.exactLayerComponentClusterNumber a component < parameters.clusterCap a.1 := by
  have original := layerCut_definition57ComponentClusterNumber_lt B b
    (parameters.clusterCap b.1) clause.2.1
  have restricted := ((MoleculeDataIso.toPulledPhysicalIso (A.layerCut a)
    (B.layerCut b).wellFormed iso).allExactComponentClusterNumber_lt_iff
      (parameters.clusterCap b.1)).mp original
  rw [layerCutDefinition57ComponentClusterNumber_map, same]
  exact restricted _

/-- Definition 3.20(1a) along a layer-cut isomorphism, given the root count. -/
theorem clauseA_of_layerCutIso (same : a.1 = b.1)
    (iso : MoleculeDataIso (A.data.layerCutMoleculeData A.wellFormed a)
      (B.data.layerCutMoleculeData B.wellFormed b))
    (crossing : (A.data.layers.linesCrossingAt a).card = (B.data.layers.linesCrossingAt b).card)
    (clause : MoleculeData.ExactDefinition320ClauseAAt parameters B.data B.wellFormed b) :
    MoleculeData.ExactDefinition320ClauseAAt parameters A.data A.wellFormed a := by
  refine ⟨?_, componentClusterNumber_lt_of_layerCutIso parameters A B a b same iso clause,
    clusterBounds_of_layerCutIso parameters A B a b same iso clause⟩
  rw [crossing, same]
  exact clause.1

/-- Definition 3.20(1c), cluster-forest part, along a layer-cut isomorphism. -/
theorem clusterGraphIsForest_of_layerCutIso
    (iso : MoleculeDataIso (A.data.layerCutMoleculeData A.wellFormed a)
      (B.data.layerCutMoleculeData B.wellFormed b))
    (forest : B.data.ExactLayerClusterGraphIsForest B.wellFormed b) :
    A.data.ExactLayerClusterGraphIsForest A.wellFormed a := by
  have original := (layerCut_definition57ClusterGraphForest_iff B b).mpr forest
  have restricted := (MoleculeDataIso.toPulledPhysicalIso (A.layerCut a)
    (B.layerCut b).wellFormed iso).exactClusterGraphIsForest_iff.mp original
  exact (layerCut_definition57ClusterGraphForest_iff A a).mp restricted

end Generic

/-! ## The carriers of one layer of `M°` below the top -/

variable (source : InitialGainMolecule)

/-- A line occurring below the top is not an isolated top root. -/
theorem not_isolated_of_occurs_ne_top {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    {line : source.molecule.data.incidence.Line}
    (occurs : source.molecule.data.layers.LineOccursAt line layer) :
    ¬ IsIsolatedTopRootLine source line :=
  fun isolated => notTop (isolated_eq_top_of_occurs isolated occurs)

/-- An edge meeting an atom lies on a line outside `J(M)`. -/
theorem not_isolated_of_edgeMeets {atoms : Finset source.molecule.data.incidence.Atom}
    {edge : source.molecule.data.incidence.Edge}
    (meets : EdgeMeetsAtomSubmolecule source.molecule.data atoms edge) :
    ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge) := by
  obtain ⟨port, onEdge, _⟩ := meets
  rw [← onEdge]
  exact IsIsolatedTopRootLine.not_of_atomOnLine (atomOnLine_portEdge port)

theorem removal_edgeMeets_iff (layer : AtomLayer source.molecule.data.layers.bounds)
    (edge : (removal source).molecule.data.incidence.Edge) :
    EdgeMeetsAtomSubmolecule (removal source).molecule.data
        ((removal source).molecule.data.layers.atomsAt layer) edge ↔
      EdgeMeetsAtomSubmolecule source.molecule.data
        (source.molecule.data.layers.atomsAt layer) (removalEdgeOf source edge) := by
  constructor
  · rintro ⟨port, onEdge, member⟩
    refine ⟨removalPortOf source port, ?_, ?_⟩
    · rw [← removalEdgeOf_portEdge, onEdge]
    · rw [← removalAtomOf_portAtom]
      exact (removal_mem_atomsAt_iff source _ layer).mp member
  · rintro ⟨port, onEdge, member⟩
    refine ⟨removalPortFor source port, ?_, ?_⟩
    · apply removalEdgeOf_injective source
      rw [removalEdgeOf_portEdge, removalPortOf_removalPortFor, onEdge]
    · rw [removal_mem_atomsAt_iff, removalAtomOf_portAtom, removalPortOf_removalPortFor]
      exact member

/-- Every port of a retained edge is the image of a port of that edge. -/
theorem removal_port_of_portEdge (edge : (removal source).molecule.data.incidence.Edge)
    {port : source.molecule.data.incidence.Port}
    (onEdge : source.molecule.data.incidence.portEdge port = removalEdgeOf source edge) :
    ∃ kept : (removal source).molecule.data.incidence.Port,
      (removal source).molecule.data.incidence.portEdge kept = edge ∧
        removalPortOf source kept = port := by
  refine ⟨removalPortFor source port, ?_, removalPortOf_removalPortFor source port⟩
  apply removalEdgeOf_injective source
  rw [removalEdgeOf_portEdge, removalPortOf_removalPortFor, onEdge]

/-- Definition 8.1(3)'s induced form of a retained edge is the original one. -/
theorem removal_inducedEdgeForm_map (layer : AtomLayer source.molecule.data.layers.bounds)
    (edge : (removal source).molecule.data.incidence.Edge) (form : EdgeForm)
    (specified : AtomSubmoleculeInducedEdgeForm (removal source).molecule.data
      ((removal source).molecule.data.layers.atomsAt layer) edge form) :
    AtomSubmoleculeInducedEdgeForm source.molecule.data
      (source.molecule.data.layers.atomsAt layer) (removalEdgeOf source edge) form := by
  cases specified with
  | internalBond internal =>
      apply AtomSubmoleculeInducedEdgeForm.internalBond
      refine ⟨internal.1, ?_⟩
      intro port onEdge
      obtain ⟨kept, keptEdge, rfl⟩ := removal_port_of_portEdge source edge
        ((source.molecule.data.incidence.mem_portsOfEdge _ _).mp onEdge)
      have retained := internal.2 kept
        (((removal source).molecule.data.incidence.mem_portsOfEdge _ _).mpr keptEdge)
      rw [← removalAtomOf_portAtom]
      exact (removal_mem_atomsAt_iff source _ layer).mp retained
  | crossingBond crossing =>
      apply AtomSubmoleculeInducedEdgeForm.crossingBond
      obtain ⟨form, ⟨kept, keptOn, keptMember⟩, ⟨omitted, omittedOn, omittedMember⟩⟩ := crossing
      refine ⟨form, ⟨removalPortOf source kept, ?_, ?_⟩,
        ⟨removalPortOf source omitted, ?_, ?_⟩⟩
      · rw [source.molecule.data.incidence.mem_portsOfEdge, ← removalEdgeOf_portEdge,
          ((removal source).molecule.data.incidence.mem_portsOfEdge _ _).mp keptOn]
      · rw [← removalAtomOf_portAtom]
        exact (removal_mem_atomsAt_iff source _ layer).mp keptMember
      · rw [source.molecule.data.incidence.mem_portsOfEdge, ← removalEdgeOf_portEdge,
          ((removal source).molecule.data.incidence.mem_portsOfEdge _ _).mp omittedOn]
      · rw [← removalAtomOf_portAtom]
        exact fun member => omittedMember ((removal_mem_atomsAt_iff source _ layer).mpr member)
  | inheritedEnd notBond meets =>
      exact AtomSubmoleculeInducedEdgeForm.inheritedEnd notBond
        ((removal_edgeMeets_iff source layer edge).mp meets)

section Correspondence

variable (layer : AtomLayer source.molecule.data.layers.bounds)

/-- Occurring lines of a layer below the top. -/
def removalExactLineEquiv (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    (removal source).molecule.data.ExactLayerLine layer ≃
      source.molecule.data.ExactLayerLine layer where
  toFun line := ⟨removalLineOf source line.1,
    (removal_mem_linesOccurringAt_iff source line.1 layer).mp line.2⟩
  invFun line := ⟨removalLineFor source line.1 (not_isolated_of_occurs_ne_top source notTop
      ((source.molecule.data.layers.mem_linesOccurringAt _ _).mp line.2)), by
    rw [removal_mem_linesOccurringAt_iff, removalLineOf_removalLineFor]
    exact line.2⟩
  left_inv line := by
    apply Subtype.ext
    apply removalLineOf_injective source
    simp only [removalLineOf_removalLineFor]
  right_inv line := by
    apply Subtype.ext
    simp only [removalLineOf_removalLineFor]

@[simp] theorem removalExactLineEquiv_val (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (line : (removal source).molecule.data.ExactLayerLine layer) :
    (removalExactLineEquiv source layer notTop line).1 = removalLineOf source line.1 := rfl

/-- Ports at the atoms of one layer. -/
def removalLayerPortEquiv :
    (removal source).molecule.data.LayerPort layer ≃ source.molecule.data.LayerPort layer where
  toFun port := ⟨removalPortOf source port.1, by
    rw [← removalAtomOf_portAtom]
    exact port.2⟩
  invFun port := ⟨removalPortFor source port.1, by
    change source.molecule.data.layers.atomLayer
      (removalAtomOf source ((removal source).molecule.data.incidence.portAtom
        (removalPortFor source port.1))) = layer
    rw [removalAtomOf_portAtom, removalPortOf_removalPortFor]
    exact port.2⟩
  left_inv port := Subtype.ext (removalPortFor_removalPortOf source port.1)
  right_inv port := Subtype.ext (removalPortOf_removalPortFor source port.1)

@[simp] theorem removalLayerPortEquiv_val (port : (removal source).molecule.data.LayerPort layer) :
    (removalLayerPortEquiv source layer port).1 = removalPortOf source port.1 := rfl

/-- Edges incident to the atoms of one layer. -/
def removalIncidentEdgeEquiv :
    (removal source).molecule.data.LayerIncidentEdge layer ≃
      source.molecule.data.LayerIncidentEdge layer where
  toFun edge := ⟨removalEdgeOf source edge.1, (removal_edgeMeets_iff source layer edge.1).mp edge.2⟩
  invFun edge := ⟨removalEdgeFor source edge.1 (not_isolated_of_edgeMeets source edge.2), by
    rw [removal_edgeMeets_iff, removalEdgeOf_removalEdgeFor]
    exact edge.2⟩
  left_inv edge := by
    apply Subtype.ext
    apply removalEdgeOf_injective source
    simp only [removalEdgeOf_removalEdgeFor]
  right_inv edge := by
    apply Subtype.ext
    simp only [removalEdgeOf_removalEdgeFor]

@[simp] theorem removalIncidentEdgeEquiv_val
    (edge : (removal source).molecule.data.LayerIncidentEdge layer) :
    (removalIncidentEdgeEquiv source layer edge).1 = removalEdgeOf source edge.1 := rfl

/-- Lines occurring in a layer below the top without an atom there. -/
def removalEmptyEdgeEquiv (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    (removal source).molecule.data.LayerEmptyEdge layer ≃
      source.molecule.data.LayerEmptyEdge layer where
  toFun line := ⟨removalLineOf source line.1,
    (removal_isInducedEmptyLineAt_iff source line.1 layer).mp line.2⟩
  invFun line := ⟨removalLineFor source line.1 (not_isolated_of_occurs_ne_top source notTop
      ((source.molecule.data.layers.mem_linesOccurringAt _ _).mp line.2.1)), by
    rw [removal_isInducedEmptyLineAt_iff, removalLineOf_removalLineFor]
    exact line.2⟩
  left_inv line := by
    apply Subtype.ext
    apply removalLineOf_injective source
    simp only [removalLineOf_removalLineFor]
  right_inv line := by
    apply Subtype.ext
    simp only [removalLineOf_removalLineFor]

@[simp] theorem removalEmptyEdgeEquiv_val (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (line : (removal source).molecule.data.LayerEmptyEdge layer) :
    (removalEmptyEdgeEquiv source layer notTop line).1 = removalLineOf source line.1 := rfl

/-- The initial links kept by the cut of one layer. -/
def removalCutLinkEquiv :
    (removal source).molecule.data.LayerCutInitialLink layer ≃
      source.molecule.data.LayerCutInitialLink layer where
  toFun link := ⟨removalLinkOf source link.1, link.2⟩
  invFun link := ⟨removalLinkFor source link.1, link.2⟩
  left_inv link := Subtype.ext (removalLinkFor_removalLinkOf source link.1)
  right_inv link := Subtype.ext (removalLinkOf_removalLinkFor source link.1)

@[simp] theorem removalCutLinkEquiv_val
    (link : (removal source).molecule.data.LayerCutInitialLink layer) :
    (removalCutLinkEquiv source layer link).1 = removalLinkOf source link.1 := rfl

/-- The layer-local correspondence between a layer of `M°` below the top and
the same layer of `M`. -/
def removalLayerCutCorrespondence (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    LayerCutCorrespondence (removal source).molecule.data source.molecule.data
      (removal source).molecule.wellFormed source.molecule.wellFormed layer layer where
  sameLayer := rfl
  atomEquiv := removalAtomInEquiv source layer
  portEquiv := removalLayerPortEquiv source layer
  lineEquiv := removalExactLineEquiv source layer notTop
  incidentEdgeEquiv := removalIncidentEdgeEquiv source layer
  emptyEdgeEquiv := removalEmptyEdgeEquiv source layer notTop
  linkEquiv := removalCutLinkEquiv source layer
  atomKind_map _ := rfl
  incidentEdgeForm_map edge := by
    apply (source.molecule.data.layerIncidentEdgeForm_eq_iff layer _ _).mpr
    exact removal_inducedEdgeForm_map source layer edge.1 _
      ((removal source).molecule.data.layerIncidentEdgeForm_spec layer edge)
  portEdge_map port := by
    rw [removalLayerPortEquiv_val, removalIncidentEdgeEquiv_val]
    exact (removalEdgeOf_portEdge source port.1).symm
  portAtom_map port := by
    rw [removalLayerPortEquiv_val, removalAtomInEquiv_val]
    exact (removalAtomOf_portAtom source port.1).symm
  portSide_map port := by
    rw [removalLayerPortEquiv_val]
    rfl
  incidentLine_map edge := by
    rw [removalIncidentEdgeEquiv_val, removalExactLineEquiv_val]
    exact (removalLineOf_lineOfEdge source edge.1).symm
  emptyLine_map line := by
    rw [removalEmptyEdgeEquiv_val, removalExactLineEquiv_val]
  crosses_iff line := by
    rw [removalExactLineEquiv_val]
    exact (removal_lineCrossesAt_iff source line.1 layer).symm
  linkLinePair_map link := by
    apply Sym2.map.injective (fun first second equal => Subtype.ext equal)
      (f := (Subtype.val : source.molecule.data.ExactLayerLine layer →
        source.molecule.data.incidence.Line))
    rw [source.molecule.data.layerCutInitialLinkLinePair_forget, Sym2.map_map,
      removalCutLinkEquiv_val]
    have compose : (Subtype.val : source.molecule.data.ExactLayerLine layer →
          source.molecule.data.incidence.Line) ∘ removalExactLineEquiv source layer notTop =
        removalLineOf source ∘ (Subtype.val : (removal source).molecule.data.ExactLayerLine layer →
          (removal source).molecule.data.incidence.Line) := by
      funext line
      exact removalExactLineEquiv_val source layer notTop line
    rw [compose, ← Sym2.map_map, (removal source).molecule.data.layerCutInitialLinkLinePair_forget]
    exact (removal_linkLines source link.1).symm

/-- Every layer cut of `M°` below the top is isomorphic to that of `M`. -/
def removalLayerCutIso (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    MoleculeDataIso
      ((removal source).molecule.data.layerCutMoleculeData (removal source).molecule.wellFormed layer)
      (source.molecule.data.layerCutMoleculeData source.molecule.wellFormed layer) :=
  (removalLayerCutCorrespondence source layer notTop).dataIso

end Correspondence

/-! ## Clauses (1a) and (1c) below the top -/

theorem removal_clauseA_of_ne_top (parameters : MoleculeData.Definition320Parameters)
    {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (clause : MoleculeData.ExactDefinition320ClauseAAt parameters source.molecule.data
      source.molecule.wellFormed layer) :
    MoleculeData.ExactDefinition320ClauseAAt parameters (removal source).molecule.data
      (removal source).molecule.wellFormed layer :=
  clauseA_of_layerCutIso parameters (removal source).molecule source.molecule layer layer rfl
    (removalLayerCutIso source layer notTop) (card_removal_linesCrossingAt_of_ne_top source notTop) clause

theorem removal_clusterGraphIsForest_of_ne_top {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer) :
    (removal source).molecule.data.ExactLayerClusterGraphIsForest
      (removal source).molecule.wellFormed layer :=
  clusterGraphIsForest_of_layerCutIso (removal source).molecule source.molecule layer layer
    (removalLayerCutIso source layer notTop) forest

/-! ## The bottom initial-link forest -/

/-- The bottom-layer lines of `M°` embed into those of `M`. -/
def removalBottomLineEmbedding :
    (removal source).molecule.data.BottomLayerLine ↪ source.molecule.data.BottomLayerLine where
  toFun line := ⟨removalLineOf source line.1,
    (removal_mem_linesOccurringAt_iff source line.1 _).mp line.2⟩
  inj' first second equal := by
    apply Subtype.ext
    apply removalLineOf_injective source
    have values := congrArg Subtype.val equal
    exact values

/-- With `ellLo = 1` every link is a bottom-graph edge on both sides. -/
def removalBottomLinkEquiv (lowest : source.molecule.data.layers.bounds.ellLo = 1) :
    (removal source).molecule.data.BottomInitialLinkEdge (removal source).molecule.wellFormed ≃
      source.molecule.data.BottomInitialLinkEdge source.molecule.wellFormed where
  toFun link := ⟨removalLinkOf source link.1,
    source.molecule.data.isBottomInitialLinkEdge_of_ellLo_eq_one source.molecule.wellFormed lowest _⟩
  invFun link := ⟨removalLinkFor source link.1,
    (removal source).molecule.data.isBottomInitialLinkEdge_of_ellLo_eq_one
      (removal source).molecule.wellFormed lowest _⟩
  left_inv link := Subtype.ext (removalLinkFor_removalLinkOf source link.1)
  right_inv link := Subtype.ext (removalLinkOf_removalLinkFor source link.1)

theorem removal_bottomInitialLinkGraphIsForest_iff
    (lowest : source.molecule.data.layers.bounds.ellLo = 1) :
    (removal source).molecule.data.BottomInitialLinkGraphIsForest
        (removal source).molecule.wellFormed ↔
      source.molecule.data.BottomInitialLinkGraphIsForest source.molecule.wellFormed := by
  unfold MoleculeData.BottomInitialLinkGraphIsForest
  apply FiniteUndirectedMultigraph.isForest_iff_of_vertexEmbedding_edgeEquiv _ _
    (removalBottomLineEmbedding source) (removalBottomLinkEquiv source lowest)
  intro link
  obtain ⟨first, second, joins, endpoints⟩ :=
    (removal source).molecule.data.bottomInitialLinkEndpoints_spec
      (removal source).molecule.wellFormed link
  change source.molecule.data.bottomInitialLinkEndpoints source.molecule.wellFormed
      (removalBottomLinkEquiv source lowest link) =
    Sym2.map (removalBottomLineEmbedding source)
      ((removal source).molecule.data.bottomInitialLinkEndpoints
        (removal source).molecule.wellFormed link)
  rw [endpoints, Sym2.map_mk]
  apply (source.molecule.data.bottomInitialLinkEndpoints_eq_iff source.molecule.wellFormed _ _ _).mpr
  change source.molecule.data.links.linkLines source.molecule.wellFormed.lineEndWellFormed
      (removalLinkOf source link.1) =
    Sym2.mk (removalLineOf source first.1) (removalLineOf source second.1)
  rw [← removal_linkLines source link.1, joins, Sym2.map_mk]

end

end Boltzmann.Estimates.Section15QuantitativeTreeRemoval
