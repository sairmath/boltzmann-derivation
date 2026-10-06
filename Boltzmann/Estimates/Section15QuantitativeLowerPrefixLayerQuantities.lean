module

public import Boltzmann.Estimates.Section15QuantitativeLowerPrefixCorrespondence
public import Boltzmann.HardSphere.LayerCutFQualification
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Section 15, Case 1: the layer quantities of `M<ℓ` are those of `M`

Locked source: arXiv:2408.07818v3, Definitions 3.6, 3.11--3.13 and 3.18
(printed pages 27--31), Definition 3.20(1a) and (1c) (printed page 31), and the
proof of Proposition 6.3, Case 1 (printed page 178).

Every layer `k` of `M<ℓ` has the same layer quantities as the layer `k₀` of
`M` with the same number:
* the root count `s_k = |r(Mk)|`;
* the recollision number `R_k = ρ(Mk)` of Definition 3.13, through a literal
  isomorphism of the induced bond multigraphs (parallel bonds retained);
* the exact clusters and components of Definition 3.20. These are compared
  through the isomorphism of the actual layer cuts (`lowerLayerCutIso`), the
  existing Definition 5.7 bridges for layer cuts, and the existing
  physical-isomorphism invariance of Definition 5.7. This gives clause (1a)
  without its root cap and the cluster forest of clause (1c).

The initial-link multigraph of Definition 3.20(1c) is literally isomorphic,
since every initial link and every line of the bottom layer is retained.

Nonclaims: clauses (1b) and (1d) and the representative predicate itself are
assembled in the qualification module, not here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLowerPrefix

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.HardSphere Boltzmann.Combinatorics

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {input : LowerInput data}

/-! ## Root counts -/

/-- The roots of a layer of `M<ℓ` are the original roots of the same layer. -/
theorem lower_linesCrossingAt_map (layer : AtomLayer (lowerData wf input).layers.bounds) :
    ((lowerData wf input).layers.linesCrossingAt layer).map
        ⟨lowerLineOf wf, lowerLineOf_injective wf⟩ =
      data.layers.linesCrossingAt (originalLayer input layer) := by
  ext line
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨restricted, member, rfl⟩
    exact (lower_mem_linesCrossingAt_iff restricted layer _ rfl).mp member
  · intro member
    obtain ⟨restricted, rfl⟩ := lower_line_surjective layer (originalLayer input layer) rfl
      (data.layers.lineCrossesAt_imp_lineOccursAt
        ((data.layers.mem_linesCrossingAt _ _).mp member))
    exact ⟨restricted, (lower_mem_linesCrossingAt_iff restricted layer _ rfl).mpr member, rfl⟩

theorem card_lower_linesCrossingAt (layer : AtomLayer (lowerData wf input).layers.bounds) :
    ((lowerData wf input).layers.linesCrossingAt layer).card =
      (data.layers.linesCrossingAt (originalLayer input layer)).card := by
  rw [← lower_linesCrossingAt_map layer, Finset.card_map]

/-! ## Recollision numbers -/

variable (wf) in
/-- Read a restricted bond back as an original bond. -/
def lowerBondEdge (bond : (lowerIncidence wf).BondEdge) : data.incidence.BondEdge :=
  ⟨lowerEdgeOf wf bond.1, bond.2⟩

theorem lower_parentVia (separated : TopSeparated data) {edge : (lowerIncidence wf).Edge}
    {parent child : (lowerIncidence wf).Atom} (via : (lowerIncidence wf).ParentVia edge parent child) :
    data.incidence.ParentVia (lowerEdgeOf wf edge) (lowerAtomOf wf parent) (lowerAtomOf wf child) :=
  ⟨via.1, (lower_edgeAtAtomOnSide_iff separated parent .bottom edge).mp via.2.1,
    (lower_edgeAtAtomOnSide_iff separated child .top edge).mp via.2.2⟩

theorem lower_parentAtom (separated : TopSeparated data)
    (orientation : (lowerIncidence wf).BondOrientationWellFormed) (bond : (lowerIncidence wf).BondEdge) :
    wf.bondOrientation.parentAtom (lowerBondEdge wf bond) =
      lowerAtomOf wf (orientation.parentAtom bond) :=
  (wf.bondOrientation.eq_parentAtom_of_parentVia
    (lower_parentVia separated (orientation.parentVia_endpoints bond))).symm

theorem lower_childAtom (separated : TopSeparated data)
    (orientation : (lowerIncidence wf).BondOrientationWellFormed) (bond : (lowerIncidence wf).BondEdge) :
    wf.bondOrientation.childAtom (lowerBondEdge wf bond) =
      lowerAtomOf wf (orientation.childAtom bond) :=
  (wf.bondOrientation.eq_childAtom_of_parentVia
    (lower_parentVia separated (orientation.parentVia_endpoints bond))).symm

/-- A bond between atoms of a layer below the top is an edge of a lower line. -/
theorem lower_bondIn_lower (layer : AtomLayer (lowerData wf input).layers.bounds)
    (bond : data.incidence.BondIn wf.bondOrientation (data.layers.atomsAt (originalLayer input layer))) :
    IsLowerLine data (data.incidence.lineOfEdge bond.1.1) := by
  have within := (data.incidence.mem_bondsWithin _ _ _).mp bond.2
  have via := wf.bondOrientation.parentVia_endpoints bond.1
  obtain ⟨port, atAtom, _, atEdge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp via.2.1
  have on : data.incidence.AtomOnLine (wf.bondOrientation.parentAtom bond.1)
      (data.incidence.lineOfEdge bond.1.1) := ⟨port, atAtom, by rw [atEdge]⟩
  apply (isLowerLine_iff_of_atomOnLine wf input.separated on).mpr
  rw [(data.layers.mem_atomsAt _ _).mp within.1]
  exact lowerLayer_lt input layer

/-- Bonds between atoms of one layer, as an equivalence of literal carriers. -/
def lowerBondInEquiv (layer : AtomLayer (lowerData wf input).layers.bounds) :
    (lowerIncidence wf).BondIn (lowerData_wellFormed wf input).bondOrientation
        ((lowerData wf input).layers.atomsAt layer) ≃
      data.incidence.BondIn wf.bondOrientation (data.layers.atomsAt (originalLayer input layer)) where
  toFun bond := ⟨lowerBondEdge wf bond.1, by
    have within := ((lowerIncidence wf).mem_bondsWithin _ _ _).mp bond.2
    rw [data.incidence.mem_bondsWithin,
      lower_parentAtom input.separated (lowerData_wellFormed wf input).bondOrientation,
      lower_childAtom input.separated (lowerData_wellFormed wf input).bondOrientation]
    exact ⟨(lower_mem_atomsAt_iff _ layer (originalLayer input layer) rfl).mp within.1,
      (lower_mem_atomsAt_iff _ layer (originalLayer input layer) rfl).mp within.2⟩⟩
  invFun bond :=
    ⟨⟨lowerEdgeFor wf input.separated bond.1.1 (lower_bondIn_lower layer bond), by
      rw [lowerIncidence_edgeForm, lowerEdgeOf_lowerEdgeFor]
      exact bond.1.2⟩, by
      rw [(lowerIncidence wf).mem_bondsWithin]
      have within := (data.incidence.mem_bondsWithin _ _ _).mp bond.2
      rw [lower_mem_atomsAt_iff _ layer (originalLayer input layer) rfl,
        lower_mem_atomsAt_iff _ layer (originalLayer input layer) rfl,
        ← lower_parentAtom input.separated, ← lower_childAtom input.separated]
      simp only [lowerBondEdge, lowerEdgeOf_lowerEdgeFor]
      exact within⟩
  left_inv bond := by
    apply Subtype.ext
    apply Subtype.ext
    apply lowerEdgeOf_injective wf
    simp only [lowerBondEdge, lowerEdgeOf_lowerEdgeFor]
  right_inv bond := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [lowerBondEdge, lowerEdgeOf_lowerEdgeFor]

/-- The induced bond multigraphs of one layer are literally isomorphic. -/
def lowerInducedBondMultigraphIso (layer : AtomLayer (lowerData wf input).layers.bounds) :
    FiniteUndirectedMultigraphIso
      ((lowerIncidence wf).inducedBondMultigraph (lowerData_wellFormed wf input).bondOrientation
        ((lowerData wf input).layers.atomsAt layer))
      (data.incidence.inducedBondMultigraph wf.bondOrientation
        (data.layers.atomsAt (originalLayer input layer))) where
  vertexEquiv := lowerAtomInEquiv layer (originalLayer input layer) rfl
  edgeEquiv := lowerBondInEquiv layer
  endpoints_map bond := by
    change Sym2.mk _ _ = Sym2.map _ (Sym2.mk _ _)
    rw [Sym2.map_mk]
    congr 1
    · apply Subtype.ext
      exact lower_parentAtom input.separated _ bond.1
    · apply Subtype.ext
      exact lower_childAtom input.separated _ bond.1

/-- Definition 3.13: `R_k` of a layer of `M<ℓ` is `R_k` of the same layer of `M`. -/
theorem lower_recollisionNumber_eq (layer : AtomLayer (lowerData wf input).layers.bounds) :
    (lowerIncidence wf).recollisionNumber (lowerData_wellFormed wf input).bondOrientation
        ((lowerData wf input).layers.atomsAt layer) =
      data.incidence.recollisionNumber wf.bondOrientation
        (data.layers.atomsAt (originalLayer input layer)) := by
  rw [← RawIncidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber,
    ← RawIncidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  exact (lowerInducedBondMultigraphIso layer).circuitRank_eq

/-! ## The initial-link multigraph -/

/-- The bottom layer of `M<ℓ` has the number of the bottom layer of `M`. -/
theorem lower_bottom_val :
    ((lowerData wf input).layers.bounds.bottom).1 = (data.layers.bounds.bottom).1 := rfl

theorem lower_isBottomInitialLinkEdge (lowest : data.layers.bounds.ellLo = 1)
    (link : (lowerIncidence wf).Link) :
    (lowerData wf input).IsBottomInitialLinkEdge (lowerData_wellFormed wf input) link :=
  (lowerData wf input).isBottomInitialLinkEdge_of_ellLo_eq_one _ lowest link

/-- The initial-link edges, as an equivalence of literal carriers. -/
def lowerBottomLinkEquiv (lowest : data.layers.bounds.ellLo = 1) :
    (lowerData wf input).BottomInitialLinkEdge (lowerData_wellFormed wf input) ≃
      data.BottomInitialLinkEdge wf where
  toFun link := ⟨lowerLinkOf wf link.1, data.isBottomInitialLinkEdge_of_ellLo_eq_one wf lowest _⟩
  invFun link := ⟨lowerLinkFor wf input.separated input.below link.1,
    lower_isBottomInitialLinkEdge lowest _⟩
  left_inv link := by
    apply Subtype.ext
    apply lowerLinkOf_injective wf
    simp only [lowerLinkOf_lowerLinkFor]
  right_inv link := by
    apply Subtype.ext
    simp only [lowerLinkOf_lowerLinkFor]

/-- The initial-link multigraphs on the bottom layers are literally isomorphic. -/
def lowerBottomInitialLinkMultigraphIso (lowest : data.layers.bounds.ellLo = 1) :
    FiniteUndirectedMultigraphIso
      ((lowerData wf input).bottomInitialLinkMultigraph (lowerData_wellFormed wf input))
      (data.bottomInitialLinkMultigraph wf) where
  vertexEquiv := lowerExactLineEquiv input _ _ lower_bottom_val
  edgeEquiv := lowerBottomLinkEquiv lowest
  endpoints_map link := by
    obtain ⟨first, second, joins, endpoints⟩ :=
      (lowerData wf input).bottomInitialLinkEndpoints_spec (lowerData_wellFormed wf input) link
    change data.bottomInitialLinkEndpoints wf (lowerBottomLinkEquiv lowest link) =
      Sym2.map (lowerExactLineEquiv input _ _ lower_bottom_val)
        ((lowerData wf input).bottomInitialLinkEndpoints (lowerData_wellFormed wf input) link)
    rw [endpoints, Sym2.map_mk]
    apply (data.bottomInitialLinkEndpoints_eq_iff wf _ _ _).mpr
    change data.links.linkLines wf.lineEndWellFormed (lowerLinkOf wf link.1) =
      Sym2.mk (lowerLineOf wf first.1) (lowerLineOf wf second.1)
    rw [← lower_linkLines (input := input) wf link.1, joins, Sym2.map_mk]

/-- Definition 3.20(1c): the initial-link forest of `M<ℓ` is that of `M`. -/
theorem lower_bottomInitialLinkGraphIsForest_iff (lowest : data.layers.bounds.ellLo = 1) :
    (lowerData wf input).BottomInitialLinkGraphIsForest (lowerData_wellFormed wf input) ↔
      data.BottomInitialLinkGraphIsForest wf :=
  (lowerBottomInitialLinkMultigraphIso lowest).isForest_iff

end

/-! ## Exact clusters and components through the actual layer cuts -/

noncomputable section

variable (M : LabeledMolecule) (input : LowerInput M.data)

/-- The isomorphism of the actual labeled layer cuts, with the original
cut's data read through pulled-back labels. -/
abbrev lowerCutPhysicalIso (layer : AtomLayer (lowerMolecule M input).data.layers.bounds) :=
  MoleculeDataIso.toPulledPhysicalIso ((lowerMolecule M input).layerCut layer)
    (M.layerCut (originalLayer input layer)).wellFormed (lowerLayerCutIso input layer)

/-- Definition 3.20(1a), cluster part: every exact cluster of a layer of `M<ℓ`
satisfies the original particle and recollision caps of the same layer of `M`. -/
theorem lower_clusterBounds (parameters : MoleculeData.Definition320Parameters)
    (layer : AtomLayer (lowerMolecule M input).data.layers.bounds)
    (clause : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed
      (originalLayer input layer))
    (cluster : (lowerMolecule M input).data.ExactLayerCluster layer) :
    (lowerMolecule M input).data.exactLayerClusterParticleNumber layer cluster ≤
        parameters.clusterCap layer.1 ∧
      (lowerMolecule M input).data.exactLayerClusterRecollisionNumber
          (lowerMolecule M input).wellFormed layer cluster ≤ (parameters.recollisionCap : ℤ) := by
  have original := layerCut_clusterBounds_of_clauseA parameters M (originalLayer input layer) clause
  have restricted := ((lowerCutPhysicalIso M input layer).exactEveryClusterWithinBounds_iff
    (layerCutDefinition57Parameters parameters (originalLayer input layer).1)).mp original
  have bound := restricted (layerCutDefinition57ClusterEquiv (lowerMolecule M input) layer cluster)
  rw [← layerCutDefinition57ClusterParticleNumber_map,
    ← layerCutDefinition57ClusterRecollisionNumber_map] at bound
  exact bound

/-- Definition 3.20(1a), component part. -/
theorem lower_componentClusterNumber_lt (parameters : MoleculeData.Definition320Parameters)
    (layer : AtomLayer (lowerMolecule M input).data.layers.bounds)
    (clause : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed
      (originalLayer input layer))
    (component : (lowerMolecule M input).data.ExactLayerComponent layer) :
    (lowerMolecule M input).data.exactLayerComponentClusterNumber layer component <
      parameters.clusterCap layer.1 := by
  have original := layerCut_definition57ComponentClusterNumber_lt M (originalLayer input layer)
    (parameters.clusterCap (originalLayer input layer).1) clause.2.1
  have restricted := ((lowerCutPhysicalIso M input layer).allExactComponentClusterNumber_lt_iff
    (parameters.clusterCap (originalLayer input layer).1)).mp original
  rw [layerCutDefinition57ComponentClusterNumber_map]
  exact restricted _

/-- Definition 3.20(1c), cluster-forest part. -/
theorem lower_clusterGraphIsForest (layer : AtomLayer (lowerMolecule M input).data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed (originalLayer input layer)) :
    (lowerMolecule M input).data.ExactLayerClusterGraphIsForest (lowerMolecule M input).wellFormed
      layer := by
  have original := (layerCut_definition57ClusterGraphForest_iff M (originalLayer input layer)).mpr
    forest
  have restricted := (lowerCutPhysicalIso M input layer).exactClusterGraphIsForest_iff.mp original
  exact (layerCut_definition57ClusterGraphForest_iff (lowerMolecule M input) layer).mp restricted

end

end Boltzmann.Estimates.Section15QuantitativeLowerPrefix
