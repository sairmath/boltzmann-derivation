module

public import Boltzmann.Molecule.DisjointUnionAtomFreeSummandCSkeleton

/-!
# Layer clusters under the atom-free coproduct

This file restricts the exact global C-skeleton-bond equivalence to each
physical layer.  Layer-restricted O-serial adjacency and same-layer
ov-segment connectivity are preserved and reflected.  Endpoint membership
then identifies the literal layer C-skeleton-bond carriers and gives an exact
edge-identity-preserving isomorphism of their finite multigraphs.

The multigraph isomorphism induces an explicit equivalence of layer-cluster
component quotients and exact equivalences on the C-atom and bond fibers of
corresponding clusters.  It preserves the induced bond multigraph and hence
the recollision number.  The source-line injection identifies every target
cluster line with a unique source line, so particle numbers agree.  Finally,
the pre-existing atom-component equivalence and the cluster equivalence give
componentwise equality of cluster counts.

These are the three numerical fields of
`AtomFreeSummandPreservesClusterData`.  The auxiliary cluster graph and its
forest field are deliberately left to the next module, so this file does not
yet construct that record or remove any premise from the Definition-3.20
representative results.

Paper map: Definition 3.10, printed page 28 (with Figure 6 on printed page
29), deletes O-atoms without breaking particle lines or ov-segments;
Definition 3.11, printed page 29,
defines clusters as the connected components after deletion; Definition
3.13 and Remark 3.14, printed page 29, identify the recollision number with
the circuit rank; and Definition 3.20(1a), printed page 31, uses the
component cluster count, cluster particle count, and cluster recollision
number.  The ordered ov-segment, literal multigraph, and quotient-component
carriers below are explicit implementation representations and are connected
by named equivalences rather than silently identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open RawIncidence
open Boltzmann.Combinatorics

variable (M : MoleculeData)

/-- Exact left naming map from source lines into the atom-free coproduct. -/
abbrev sourceLineMap_withAtomFreeLine :
    M.incidence.Line → M.withAtomFreeLine.incidence.Line :=
  inlLine M.incidence (emptyLineData M.layers.bounds).incidence

/-- The exact source-line naming map is injective. -/
theorem sourceLineMap_withAtomFreeLine_injective :
    Function.Injective (sourceLineMap_withAtomFreeLine M) :=
  (inlLine M.incidence
    (emptyLineData M.layers.bounds).incidence).injective

/-! Exact layer-restricted segment connectivity. -/

/-- A layer-restricted serial adjacency in the coproduct has two left-named
edges and comes from one source adjacency. -/
theorem layerOSerialAdjacent_withAtomFreeLine_cases
    (layer : AtomLayer M.layers.bounds)
    (first second : M.withAtomFreeLine.incidence.Edge)
    (hadj : M.withAtomFreeLine.LayerOSerialAdjacent layer first second) :
    ∃ sourceFirst sourceSecond : M.incidence.Edge,
      first = sourceEdgeMap_withAtomFreeLine M sourceFirst ∧
        second = sourceEdgeMap_withAtomFreeLine M sourceSecond ∧
          M.LayerOSerialAdjacent layer sourceFirst sourceSecond := by
  rcases hadj with ⟨targetAtom, htargetLayer, htargetKind,
    hserial | hserial⟩
  · let sourceAtom := (atomEquiv M).symm targetAtom
    have hatom : atomEquiv M sourceAtom = targetAtom :=
      (atomEquiv M).apply_symm_apply targetAtom
    have hserial' : M.withAtomFreeLine.incidence.SerialAt
        (atomEquiv M sourceAtom) first second := by
      simpa [hatom] using hserial
    obtain ⟨sourceFirst, hfirstName, hfirstIncidence⟩ :=
      edgeAtAtomOnSide_withAtomFreeLine_cases M sourceAtom .bottom first
        hserial'.1
    obtain ⟨sourceSecond, hsecondName, hsecondIncidence⟩ :=
      edgeAtAtomOnSide_withAtomFreeLine_cases M sourceAtom .top second
        hserial'.2.1
    have hsourceLine : M.incidence.lineOfEdge sourceFirst =
        M.incidence.lineOfEdge sourceSecond := by
      apply sourceLineMap_withAtomFreeLine_injective M
      calc
        inlLine M.incidence (emptyLineData M.layers.bounds).incidence
            (M.incidence.lineOfEdge sourceFirst) =
            (disjointUnion M.incidence
              (emptyLineData M.layers.bounds).incidence).lineOfEdge
              (sourceEdgeMap_withAtomFreeLine M sourceFirst) :=
          (disjointUnion_lineOfEdge_inl M.incidence
            (emptyLineData M.layers.bounds).incidence sourceFirst).symm
        _ = (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge first :=
          congrArg (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge
              hfirstName.symm
        _ = (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge second :=
          hserial'.2.2
        _ = (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge
            (sourceEdgeMap_withAtomFreeLine M sourceSecond) :=
          congrArg (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge hsecondName
        _ = inlLine M.incidence (emptyLineData M.layers.bounds).incidence
            (M.incidence.lineOfEdge sourceSecond) :=
          disjointUnion_lineOfEdge_inl M.incidence
            (emptyLineData M.layers.bounds).incidence sourceSecond
    have hsourceLayer : M.layers.atomLayer sourceAtom = layer := by
      have htargetLayer' : M.withAtomFreeLine.layers.atomLayer
          (atomEquiv M sourceAtom) = layer := by
        rw [hatom]
        exact htargetLayer
      exact (disjointUnionLayers_atomLayer_inl M
        (emptyLineData M.layers.bounds) rfl sourceAtom).symm.trans
          htargetLayer'
    have hsourceKind : M.incidence.atomKind sourceAtom = .O := by
      calc
        M.incidence.atomKind sourceAtom =
            M.withAtomFreeLine.incidence.atomKind (atomEquiv M sourceAtom) :=
          (disjointUnion_atomKind_inl M.incidence
            (emptyLineData M.layers.bounds).incidence sourceAtom).symm
        _ = M.withAtomFreeLine.incidence.atomKind targetAtom :=
          congrArg M.withAtomFreeLine.incidence.atomKind hatom
        _ = .O := htargetKind
    exact ⟨sourceFirst, sourceSecond, hfirstName, hsecondName,
      sourceAtom, hsourceLayer, hsourceKind,
      Or.inl ⟨hfirstIncidence, hsecondIncidence, hsourceLine⟩⟩
  · let sourceAtom := (atomEquiv M).symm targetAtom
    have hatom : atomEquiv M sourceAtom = targetAtom :=
      (atomEquiv M).apply_symm_apply targetAtom
    have hserial' : M.withAtomFreeLine.incidence.SerialAt
        (atomEquiv M sourceAtom) second first := by
      simpa [hatom] using hserial
    obtain ⟨sourceSecond, hsecondName, hsecondIncidence⟩ :=
      edgeAtAtomOnSide_withAtomFreeLine_cases M sourceAtom .bottom second
        hserial'.1
    obtain ⟨sourceFirst, hfirstName, hfirstIncidence⟩ :=
      edgeAtAtomOnSide_withAtomFreeLine_cases M sourceAtom .top first
        hserial'.2.1
    have hsourceLine : M.incidence.lineOfEdge sourceSecond =
        M.incidence.lineOfEdge sourceFirst := by
      apply sourceLineMap_withAtomFreeLine_injective M
      calc
        inlLine M.incidence (emptyLineData M.layers.bounds).incidence
            (M.incidence.lineOfEdge sourceSecond) =
            (disjointUnion M.incidence
              (emptyLineData M.layers.bounds).incidence).lineOfEdge
              (sourceEdgeMap_withAtomFreeLine M sourceSecond) :=
          (disjointUnion_lineOfEdge_inl M.incidence
            (emptyLineData M.layers.bounds).incidence sourceSecond).symm
        _ = (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge second :=
          congrArg (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge
              hsecondName.symm
        _ = (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge first :=
          hserial'.2.2
        _ = (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge
            (sourceEdgeMap_withAtomFreeLine M sourceFirst) :=
          congrArg (disjointUnion M.incidence
            (emptyLineData M.layers.bounds).incidence).lineOfEdge hfirstName
        _ = inlLine M.incidence (emptyLineData M.layers.bounds).incidence
            (M.incidence.lineOfEdge sourceFirst) :=
          disjointUnion_lineOfEdge_inl M.incidence
            (emptyLineData M.layers.bounds).incidence sourceFirst
    have hsourceLayer : M.layers.atomLayer sourceAtom = layer := by
      have htargetLayer' : M.withAtomFreeLine.layers.atomLayer
          (atomEquiv M sourceAtom) = layer := by
        rw [hatom]
        exact htargetLayer
      exact (disjointUnionLayers_atomLayer_inl M
        (emptyLineData M.layers.bounds) rfl sourceAtom).symm.trans
          htargetLayer'
    have hsourceKind : M.incidence.atomKind sourceAtom = .O := by
      calc
        M.incidence.atomKind sourceAtom =
            M.withAtomFreeLine.incidence.atomKind (atomEquiv M sourceAtom) :=
          (disjointUnion_atomKind_inl M.incidence
            (emptyLineData M.layers.bounds).incidence sourceAtom).symm
        _ = M.withAtomFreeLine.incidence.atomKind targetAtom :=
          congrArg M.withAtomFreeLine.incidence.atomKind hatom
        _ = .O := htargetKind
    exact ⟨sourceFirst, sourceSecond, hfirstName, hsecondName,
      sourceAtom, hsourceLayer, hsourceKind,
      Or.inr ⟨hsecondIncidence, hfirstIncidence, hsourceLine⟩⟩

/-- A source layer-restricted adjacency maps into the coproduct. -/
theorem layerOSerialAdjacent_withAtomFreeLine
    (layer : AtomLayer M.layers.bounds) (first second : M.incidence.Edge)
    (hadj : M.LayerOSerialAdjacent layer first second) :
    M.withAtomFreeLine.LayerOSerialAdjacent layer
      (sourceEdgeMap_withAtomFreeLine M first) (sourceEdgeMap_withAtomFreeLine M second) := by
  rcases hadj with ⟨atom, hatomLayer, hatomKind, hserial | hserial⟩
  · exact ⟨atomEquiv M atom,
      (disjointUnionLayers_atomLayer_inl M
        (emptyLineData M.layers.bounds) rfl atom).trans hatomLayer,
      (disjointUnion_atomKind_inl M.incidence
        (emptyLineData M.layers.bounds).incidence atom).trans hatomKind,
      Or.inl (disjointUnion_serialAt_inl M.incidence
        (emptyLineData M.layers.bounds).incidence hserial)⟩
  · exact ⟨atomEquiv M atom,
      (disjointUnionLayers_atomLayer_inl M
        (emptyLineData M.layers.bounds) rfl atom).trans hatomLayer,
      (disjointUnion_atomKind_inl M.incidence
        (emptyLineData M.layers.bounds).incidence atom).trans hatomKind,
      Or.inr (disjointUnion_serialAt_inl M.incidence
        (emptyLineData M.layers.bounds).incidence hserial)⟩

private theorem reflTransGen_symm_of_symmetric
    {A : Type*} {R : A → A → Prop}
    (hsymm : ∀ {first second}, R first second → R second first)
    {first second : A} (h : Relation.ReflTransGen R first second) :
    Relation.ReflTransGen R second first := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hbefore hstep ih =>
      exact (Relation.ReflTransGen.single (hsymm hstep)).trans ih

private theorem eqvGen_to_reflTransGen_of_symmetric
    {A : Type*} {R : A → A → Prop}
    (hsymm : ∀ {first second}, R first second → R second first)
    {first second : A} (h : Relation.EqvGen R first second) :
    Relation.ReflTransGen R first second := by
  induction h with
  | rel _ _ hrel => exact Relation.ReflTransGen.single hrel
  | refl => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact reflTransGen_symm_of_symmetric hsymm ih
  | trans _ _ _ _ _ ihfirst ihsecond => exact ihfirst.trans ihsecond

/-- A target layer-segment path starting at a source-named edge stays in the
source carrier and pulls back to a source layer-segment path. -/
theorem exists_eq_sourceEdgeMap_of_sameLayerOvSegment
    (layer : AtomLayer M.layers.bounds) (first : M.incidence.Edge)
    (target : M.withAtomFreeLine.incidence.Edge)
    (hsame : M.withAtomFreeLine.SameLayerOvSegment layer
      (sourceEdgeMap_withAtomFreeLine M first) target) :
    ∃ second : M.incidence.Edge,
      target = sourceEdgeMap_withAtomFreeLine M second ∧
        M.SameLayerOvSegment layer first second := by
  have hpath : Relation.ReflTransGen
      (M.withAtomFreeLine.LayerOSerialAdjacent layer)
      (sourceEdgeMap_withAtomFreeLine M first) target :=
    eqvGen_to_reflTransGen_of_symmetric
      (M.withAtomFreeLine.layerOSerialAdjacent_symm layer) hsame
  clear hsame
  induction hpath with
  | refl => exact ⟨first, rfl, Relation.EqvGen.refl _⟩
  | @tail middle last hbefore hstep ih =>
      obtain ⟨sourceMiddle, hmiddleName, hsourceBefore⟩ := ih
      obtain ⟨sourceStepFirst, sourceLast, hstepFirstName, hlastName,
        hsourceStep⟩ :=
        layerOSerialAdjacent_withAtomFreeLine_cases M layer middle last hstep
      have hmiddle : sourceMiddle = sourceStepFirst :=
        (inlEdge M.incidence
          (emptyLineData M.layers.bounds).incidence).injective
            (hmiddleName.symm.trans hstepFirstName)
      subst sourceStepFirst
      exact ⟨sourceLast, hlastName,
        Relation.EqvGen.trans _ _ _ hsourceBefore
          (Relation.EqvGen.rel _ _ hsourceStep)⟩

/-- Layer-restricted maximal-segment connectivity is unchanged on source
edges. -/
theorem sameLayerOvSegment_withAtomFreeLine_iff
    (layer : AtomLayer M.layers.bounds) (first second : M.incidence.Edge) :
    M.withAtomFreeLine.SameLayerOvSegment layer
        (sourceEdgeMap_withAtomFreeLine M first) (sourceEdgeMap_withAtomFreeLine M second) ↔
      M.SameLayerOvSegment layer first second := by
  constructor
  · intro hsame
    obtain ⟨sourceSecond, hname, hpulled⟩ :=
      exists_eq_sourceEdgeMap_of_sameLayerOvSegment M layer first _ hsame
    have hsecond : second = sourceSecond :=
      (inlEdge M.incidence
        (emptyLineData M.layers.bounds).incidence).injective hname
    rwa [hsecond]
  · intro hsame
    induction hsame with
    | rel first second hrel =>
        exact Relation.EqvGen.rel _ _
          (layerOSerialAdjacent_withAtomFreeLine M layer first second hrel)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ihfirst ihsecond =>
        exact Relation.EqvGen.trans _ _ _ ihfirst ihsecond

/-! ## Layer C-skeleton bonds and their multigraph -/

theorem mem_cSkeletonEndpoints_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (segment : M.incidence.CSkeletonEdge) (atom : M.incidence.CAtom) :
    cAtomEquiv M atom ∈ M.withAtomFreeLine.incidence.cSkeletonEndpoints
        hunion.linePathWellFormed
        (cSkeletonEdgeMap_withAtomFreeLine M segment) ↔
      atom ∈ M.incidence.cSkeletonEndpoints h.linePathWellFormed segment := by
  rw [M.withAtomFreeLine.incidence.mem_cSkeletonEndpoints,
    M.incidence.mem_cSkeletonEndpoints,
    orientedCSkeletonEdge_withAtomFreeLine M h hunion,
    ovSegmentMap_withAtomFreeLine_firstEdge,
    ovSegmentMap_withAtomFreeLine_lastEdge]
  exact or_congr
    (edgeAtAtomOnSide_cAtom_withAtomFreeLine_iff M atom .top _)
    (edgeAtAtomOnSide_cAtom_withAtomFreeLine_iff M atom .bottom _)

@[simp]
theorem atomLayer_cAtomEquiv_withAtomFreeLine
    (atom : M.incidence.CAtom) :
    M.withAtomFreeLine.layers.atomLayer (cAtomEquiv M atom).1 =
      M.layers.atomLayer atom.1 :=
  disjointUnionLayers_atomLayer_inl M
    (emptyLineData M.layers.bounds) rfl atom.1

theorem isLayerCSkeletonEdge_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (segment : M.incidence.CSkeletonEdge) :
    M.withAtomFreeLine.IsLayerCSkeletonEdge hunion layer
        (cSkeletonEdgeMap_withAtomFreeLine M segment) ↔
      M.IsLayerCSkeletonEdge h layer segment := by
  constructor
  · rintro ⟨htargetEndpoints, htargetSegment⟩
    constructor
    · intro atom hatom
      have hmapped := (mem_cSkeletonEndpoints_withAtomFreeLine_iff
        M h hunion segment atom).mpr hatom
      have htarget := htargetEndpoints (cAtomEquiv M atom) hmapped
      rw [atomLayer_cAtomEquiv_withAtomFreeLine] at htarget
      exact htarget
    · rw [orientedCSkeletonEdge_withAtomFreeLine M h hunion,
        ovSegmentMap_withAtomFreeLine_firstEdge,
        ovSegmentMap_withAtomFreeLine_lastEdge] at htargetSegment
      exact (sameLayerOvSegment_withAtomFreeLine_iff M layer _ _).mp
        htargetSegment
  · rintro ⟨hsourceEndpoints, hsourceSegment⟩
    constructor
    · intro targetAtom htargetAtom
      let sourceAtom := (cAtomEquiv M).symm targetAtom
      have hatom : cAtomEquiv M sourceAtom = targetAtom :=
        (cAtomEquiv M).apply_symm_apply targetAtom
      have hmapped : cAtomEquiv M sourceAtom ∈
          M.withAtomFreeLine.incidence.cSkeletonEndpoints
            hunion.linePathWellFormed
            (cSkeletonEdgeMap_withAtomFreeLine M segment) := by
        rwa [hatom]
      have hsourceMem := (mem_cSkeletonEndpoints_withAtomFreeLine_iff
        M h hunion segment sourceAtom).mp hmapped
      have hsourceLayer := hsourceEndpoints sourceAtom hsourceMem
      rw [← atomLayer_cAtomEquiv_withAtomFreeLine M sourceAtom,
        hatom] at hsourceLayer
      exact hsourceLayer
    · rw [orientedCSkeletonEdge_withAtomFreeLine M h hunion,
        ovSegmentMap_withAtomFreeLine_firstEdge,
        ovSegmentMap_withAtomFreeLine_lastEdge]
      exact (sameLayerOvSegment_withAtomFreeLine_iff M layer _ _).mpr
        hsourceSegment

theorem isLayerCSkeletonBond_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (bond : M.incidence.CSkeletonBond h.linePathWellFormed) :
    M.withAtomFreeLine.IsLayerCSkeletonBond hunion layer
        (cSkeletonBondEquiv_withAtomFreeLine M h hunion bond) ↔
      M.IsLayerCSkeletonBond h layer bond := by
  exact isLayerCSkeletonEdge_withAtomFreeLine_iff M h hunion layer bond.1

/-- Exact equivalence of layer C-skeleton bond identities. -/
noncomputable def layerCSkeletonBondEquiv_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) :
    M.LayerCSkeletonBond h layer ≃
      M.withAtomFreeLine.LayerCSkeletonBond hunion layer :=
  Equiv.subtypeEquiv (cSkeletonBondEquiv_withAtomFreeLine M h hunion)
    fun bond ↦
      (isLayerCSkeletonBond_withAtomFreeLine_iff M h hunion layer bond).symm

@[simp]
theorem layerCSkeletonBondEquiv_withAtomFreeLine_val
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (bond : M.LayerCSkeletonBond h layer) :
    (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond).1.1 =
      cSkeletonEdgeMap_withAtomFreeLine M bond.1.1 :=
  rfl

theorem layerCSkeletonBondLowerCAtom_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (bond : M.LayerCSkeletonBond h layer) :
    cAtomEquiv M (M.layerCSkeletonBondLowerCAtom h layer bond) =
      M.withAtomFreeLine.layerCSkeletonBondLowerCAtom hunion layer
        (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond) := by
  apply Subtype.ext
  apply hunion.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
  · apply (M.withAtomFreeLine.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
    apply (mem_lowerBoundary_withAtomFreeLine_iff M h hunion bond.1.1
      (M.layerCSkeletonBondLowerCAtom h layer bond)).mpr
    exact M.layerCSkeletonBondLowerCAtom_mem h layer bond
  · exact (M.withAtomFreeLine.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.withAtomFreeLine.layerCSkeletonBondLowerCAtom_mem hunion layer
        (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond))

theorem layerCSkeletonBondUpperCAtom_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (bond : M.LayerCSkeletonBond h layer) :
    cAtomEquiv M (M.layerCSkeletonBondUpperCAtom h layer bond) =
      M.withAtomFreeLine.layerCSkeletonBondUpperCAtom hunion layer
        (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond) := by
  apply Subtype.ext
  apply hunion.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
  · apply (M.withAtomFreeLine.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
    apply (mem_upperBoundary_withAtomFreeLine_iff M h hunion bond.1.1
      (M.layerCSkeletonBondUpperCAtom h layer bond)).mpr
    exact M.layerCSkeletonBondUpperCAtom_mem h layer bond
  · exact (M.withAtomFreeLine.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.withAtomFreeLine.layerCSkeletonBondUpperCAtom_mem hunion layer
        (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond))

theorem layerCSkeletonBondLowerEndpoint_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (bond : M.LayerCSkeletonBond h layer) :
    layerCAtomEquiv M layer
        (M.layerCSkeletonBondLowerEndpoint h layer bond) =
      M.withAtomFreeLine.layerCSkeletonBondLowerEndpoint hunion layer
        (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond) := by
  apply Subtype.ext
  exact layerCSkeletonBondLowerCAtom_withAtomFreeLine M h hunion layer bond

theorem layerCSkeletonBondUpperEndpoint_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (bond : M.LayerCSkeletonBond h layer) :
    layerCAtomEquiv M layer
        (M.layerCSkeletonBondUpperEndpoint h layer bond) =
      M.withAtomFreeLine.layerCSkeletonBondUpperEndpoint hunion layer
        (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond) := by
  apply Subtype.ext
  exact layerCSkeletonBondUpperCAtom_withAtomFreeLine M h hunion layer bond

/-- Carrier-exact isomorphism of the complete layer C-skeleton multigraphs. -/
noncomputable def layerCSkeletonMultigraphIso_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) :
    FiniteUndirectedMultigraphIso
      (M.layerCSkeletonMultigraph h layer)
      (M.withAtomFreeLine.layerCSkeletonMultigraph hunion layer) where
  vertexEquiv := layerCAtomEquiv M layer
  edgeEquiv := layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer
  endpoints_map bond := by
    change Sym2.mk
        (M.withAtomFreeLine.layerCSkeletonBondLowerEndpoint hunion layer
          (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond))
        (M.withAtomFreeLine.layerCSkeletonBondUpperEndpoint hunion layer
          (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond)) =
      Sym2.map (layerCAtomEquiv M layer)
        (Sym2.mk (M.layerCSkeletonBondLowerEndpoint h layer bond)
          (M.layerCSkeletonBondUpperEndpoint h layer bond))
    rw [Sym2.map_mk,
      layerCSkeletonBondLowerEndpoint_withAtomFreeLine M h hunion layer,
      layerCSkeletonBondUpperEndpoint_withAtomFreeLine M h hunion layer]

/-! ## Cluster fibers and their induced bond graphs -/

/-- Exact equivalence of layer-cluster identities. -/
noncomputable def layerClusterEquiv_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) :
    M.LayerCluster h layer ≃ M.withAtomFreeLine.LayerCluster hunion layer :=
  (layerCSkeletonMultigraphIso_withAtomFreeLine M h hunion layer).componentEquiv

@[simp]
theorem layerClusterEquiv_withAtomFreeLine_layerClusterOf
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (atom : M.LayerCAtom layer) :
    layerClusterEquiv_withAtomFreeLine M h hunion layer
        (M.layerClusterOf h layer atom) =
      M.withAtomFreeLine.layerClusterOf hunion layer
        (layerCAtomEquiv M layer atom) :=
  (layerCSkeletonMultigraphIso_withAtomFreeLine M h hunion layer
    ).componentEquiv_componentOf atom

/-- Exact retained-C-atom fiber equivalence inside corresponding clusters. -/
noncomputable def layerClusterCAtomEquiv_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (cluster : M.LayerCluster h layer) :
    M.LayerClusterCAtom h layer cluster ≃
      M.withAtomFreeLine.LayerClusterCAtom hunion layer
        (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster) :=
  Equiv.subtypeEquiv (layerCAtomEquiv M layer) fun atom ↦ by
    constructor
    · intro hsource
      exact (layerClusterEquiv_withAtomFreeLine_layerClusterOf
        M h hunion layer atom).symm.trans
          (congrArg (layerClusterEquiv_withAtomFreeLine M h hunion layer)
            hsource)
    · intro htarget
      apply (layerClusterEquiv_withAtomFreeLine M h hunion layer).injective
      exact (layerClusterEquiv_withAtomFreeLine_layerClusterOf
        M h hunion layer atom).trans htarget

theorem layerClusterOf_lowerEndpoint_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (bond : M.LayerCSkeletonBond h layer) :
    M.withAtomFreeLine.layerClusterOf hunion layer
        (M.withAtomFreeLine.layerCSkeletonBondLowerEndpoint hunion layer
          (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond)) =
      layerClusterEquiv_withAtomFreeLine M h hunion layer
        (M.layerClusterOf h layer
          (M.layerCSkeletonBondLowerEndpoint h layer bond)) := by
  calc
    _ = M.withAtomFreeLine.layerClusterOf hunion layer
        (layerCAtomEquiv M layer
          (M.layerCSkeletonBondLowerEndpoint h layer bond)) :=
      congrArg (M.withAtomFreeLine.layerClusterOf hunion layer)
        (layerCSkeletonBondLowerEndpoint_withAtomFreeLine
          M h hunion layer bond).symm
    _ = _ := (layerClusterEquiv_withAtomFreeLine_layerClusterOf
      M h hunion layer _).symm

/-- Exact layer-bond fiber equivalence inside corresponding clusters. -/
noncomputable def layerClusterBondEquiv_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (cluster : M.LayerCluster h layer) :
    M.LayerClusterBond h layer cluster ≃
      M.withAtomFreeLine.LayerClusterBond hunion layer
        (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster) :=
  Equiv.subtypeEquiv
    (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer) fun bond ↦ by
      rw [layerClusterOf_lowerEndpoint_withAtomFreeLine M h hunion layer bond]
      constructor
      · exact congrArg (layerClusterEquiv_withAtomFreeLine M h hunion layer)
      · intro heq
        exact (layerClusterEquiv_withAtomFreeLine M h hunion layer).injective
          heq

/-- Carrier-exact isomorphism of the literal bond multigraphs inside
corresponding layer clusters. -/
noncomputable def layerClusterBondMultigraphIso_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (cluster : M.LayerCluster h layer) :
    FiniteUndirectedMultigraphIso
      (M.layerClusterBondMultigraph h layer cluster)
      (M.withAtomFreeLine.layerClusterBondMultigraph hunion layer
        (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster)) where
  vertexEquiv := layerClusterCAtomEquiv_withAtomFreeLine
    M h hunion layer cluster
  edgeEquiv := layerClusterBondEquiv_withAtomFreeLine
    M h hunion layer cluster
  endpoints_map bond := by
    have hlower :
        (⟨M.withAtomFreeLine.layerCSkeletonBondLowerEndpoint hunion layer
            (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond.1),
          (layerClusterOf_lowerEndpoint_withAtomFreeLine
            M h hunion layer bond.1).trans
              (congrArg (layerClusterEquiv_withAtomFreeLine
                M h hunion layer) bond.2)⟩ :
          M.withAtomFreeLine.LayerClusterCAtom hunion layer
            (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster)) =
        layerClusterCAtomEquiv_withAtomFreeLine M h hunion layer cluster
          ⟨M.layerCSkeletonBondLowerEndpoint h layer bond.1, bond.2⟩ := by
      apply Subtype.ext
      exact (layerCSkeletonBondLowerEndpoint_withAtomFreeLine
        M h hunion layer bond.1).symm
    have hupper :
        (⟨M.withAtomFreeLine.layerCSkeletonBondUpperEndpoint hunion layer
            (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond.1),
          (M.withAtomFreeLine.layerCSkeletonBond_endpoints_sameCluster
            hunion layer
              (layerCSkeletonBondEquiv_withAtomFreeLine
                M h hunion layer bond.1)).symm.trans
            ((layerClusterOf_lowerEndpoint_withAtomFreeLine
              M h hunion layer bond.1).trans
                (congrArg (layerClusterEquiv_withAtomFreeLine
                  M h hunion layer) bond.2))⟩ :
          M.withAtomFreeLine.LayerClusterCAtom hunion layer
            (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster)) =
        layerClusterCAtomEquiv_withAtomFreeLine M h hunion layer cluster
          ⟨M.layerCSkeletonBondUpperEndpoint h layer bond.1,
            (M.layerCSkeletonBond_endpoints_sameCluster
              h layer bond.1).symm.trans bond.2⟩ := by
      apply Subtype.ext
      exact (layerCSkeletonBondUpperEndpoint_withAtomFreeLine
        M h hunion layer bond.1).symm
    change Sym2.mk
        (⟨M.withAtomFreeLine.layerCSkeletonBondLowerEndpoint hunion layer
            (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond.1),
          _⟩ : M.withAtomFreeLine.LayerClusterCAtom hunion layer
            (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster))
        (⟨M.withAtomFreeLine.layerCSkeletonBondUpperEndpoint hunion layer
            (layerCSkeletonBondEquiv_withAtomFreeLine M h hunion layer bond.1),
          _⟩ : M.withAtomFreeLine.LayerClusterCAtom hunion layer
            (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster)) =
      Sym2.mk
        (layerClusterCAtomEquiv_withAtomFreeLine M h hunion layer cluster
          ⟨M.layerCSkeletonBondLowerEndpoint h layer bond.1, bond.2⟩)
        (layerClusterCAtomEquiv_withAtomFreeLine M h hunion layer cluster
          ⟨M.layerCSkeletonBondUpperEndpoint h layer bond.1,
            (M.layerCSkeletonBond_endpoints_sameCluster
              h layer bond.1).symm.trans bond.2⟩)
    rw [hlower, hupper]

/-- Exact recollision-number preservation for corresponding clusters. -/
theorem layerClusterRecollisionNumber_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (cluster : M.LayerCluster h layer) :
    M.withAtomFreeLine.layerClusterRecollisionNumber hunion layer
        (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster) =
      M.layerClusterRecollisionNumber h layer cluster := by
  exact (layerClusterBondMultigraphIso_withAtomFreeLine
    M h hunion layer cluster).circuitRank_eq.symm

/-! ## Exact particle-line fibers of clusters -/

/-- Any target line incident to a named source atom is itself left named. -/
theorem atomOnLine_withAtomFreeLine_cases
    (atom : M.incidence.Atom)
    (targetLine : M.withAtomFreeLine.incidence.Line)
    (hon : M.withAtomFreeLine.incidence.AtomOnLine
      (atomEquiv M atom) targetLine) :
    ∃ sourceLine : M.incidence.Line,
      targetLine = sourceLineMap_withAtomFreeLine M sourceLine ∧
        M.incidence.AtomOnLine atom sourceLine := by
  rcases atomOnLine_disjointUnion_cases M.incidence
    (emptyLineData M.layers.bounds).incidence hon with
    ⟨sourceAtom, sourceLine, hatomName, hlineName, hsource⟩ |
    ⟨sourceAtom, _, _, _, _⟩
  · have hatom : atom = sourceAtom :=
      (inlAtom M.incidence
        (emptyLineData M.layers.bounds).incidence).injective hatomName
    subst sourceAtom
    exact ⟨sourceLine, hlineName, hsource⟩
  · exact ((atomFreeSummandAtomIsEmpty M).false sourceAtom).elim

/-- The line finset of a corresponding layer cluster is the exact injective
image of the source finset; the added atom-free line cannot enter it. -/
theorem layerClusterLines_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (cluster : M.LayerCluster h layer) :
    M.withAtomFreeLine.layerClusterLines hunion layer
        (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster) =
      (M.layerClusterLines h layer cluster).image (sourceLineMap_withAtomFreeLine M) := by
  classical
  ext targetLine
  constructor
  · intro htarget
    rw [layerClusterLines] at htarget
    simp only [Finset.mem_filter,
      M.withAtomFreeLine.incidence.mem_lineFinset, true_and] at htarget
    obtain ⟨targetAtom, htargetAtom, htargetOn⟩ := htarget
    let sourceAtom := (layerCAtomEquiv M layer).symm targetAtom
    have hatom : layerCAtomEquiv M layer sourceAtom = targetAtom :=
      (layerCAtomEquiv M layer).apply_symm_apply targetAtom
    have htargetOwner : M.withAtomFreeLine.layerClusterOf hunion layer
        targetAtom = layerClusterEquiv_withAtomFreeLine
          M h hunion layer cluster :=
      (M.withAtomFreeLine.mem_layerClusterCAtoms hunion layer _ _).mp
        htargetAtom
    have hsourceOwner : M.layerClusterOf h layer sourceAtom = cluster := by
      apply (layerClusterEquiv_withAtomFreeLine M h hunion layer).injective
      calc
        layerClusterEquiv_withAtomFreeLine M h hunion layer
            (M.layerClusterOf h layer sourceAtom) =
            M.withAtomFreeLine.layerClusterOf hunion layer
              (layerCAtomEquiv M layer sourceAtom) :=
          layerClusterEquiv_withAtomFreeLine_layerClusterOf
            M h hunion layer sourceAtom
        _ = M.withAtomFreeLine.layerClusterOf hunion layer targetAtom :=
          congrArg (M.withAtomFreeLine.layerClusterOf hunion layer) hatom
        _ = layerClusterEquiv_withAtomFreeLine
            M h hunion layer cluster := htargetOwner
    have hatomRaw : atomEquiv M sourceAtom.1.1 = targetAtom.1.1 := by
      change (layerCAtomEquiv M layer sourceAtom).1.1 = targetAtom.1.1
      exact congrArg (fun atom : M.withAtomFreeLine.LayerCAtom layer ↦ atom.1.1)
        hatom
    have htargetOn' : M.withAtomFreeLine.incidence.AtomOnLine
        (atomEquiv M sourceAtom.1.1) targetLine := by
      rwa [hatomRaw]
    obtain ⟨sourceLine, hlineName, hsourceOn⟩ :=
      atomOnLine_withAtomFreeLine_cases M sourceAtom.1.1 targetLine htargetOn'
    refine Finset.mem_image.mpr ⟨sourceLine, ?_, hlineName.symm⟩
    rw [layerClusterLines]
    simp only [Finset.mem_filter, M.incidence.mem_lineFinset, true_and]
    exact ⟨sourceAtom,
      (M.mem_layerClusterCAtoms h layer cluster sourceAtom).mpr hsourceOwner,
      hsourceOn⟩
  · intro htarget
    obtain ⟨sourceLine, hsource, hlineName⟩ := Finset.mem_image.mp htarget
    rw [layerClusterLines] at hsource
    simp only [Finset.mem_filter, M.incidence.mem_lineFinset, true_and] at hsource
    obtain ⟨sourceAtom, hsourceAtom, hsourceOn⟩ := hsource
    have hsourceOwner : M.layerClusterOf h layer sourceAtom = cluster :=
      (M.mem_layerClusterCAtoms h layer cluster sourceAtom).mp hsourceAtom
    rw [← hlineName, layerClusterLines]
    simp only [Finset.mem_filter,
      M.withAtomFreeLine.incidence.mem_lineFinset, true_and]
    refine ⟨layerCAtomEquiv M layer sourceAtom, ?_, ?_⟩
    · apply (M.withAtomFreeLine.mem_layerClusterCAtoms hunion layer _ _).mpr
      rw [← layerClusterEquiv_withAtomFreeLine_layerClusterOf,
        hsourceOwner]
    · exact (atomOnLine_withAtomFreeLine M sourceAtom.1.1 sourceLine).mpr
        hsourceOn

/-- Exact particle-number preservation for corresponding clusters. -/
theorem layerClusterParticleNumber_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (cluster : M.LayerCluster h layer) :
    M.withAtomFreeLine.layerClusterParticleNumber hunion layer
        (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster) =
      M.layerClusterParticleNumber h layer cluster := by
  unfold layerClusterParticleNumber
  calc
    _ = ((M.layerClusterLines h layer cluster).image
        (sourceLineMap_withAtomFreeLine M)).card := congrArg Finset.card
          (layerClusterLines_withAtomFreeLine M h hunion layer cluster)
    _ = (M.layerClusterLines h layer cluster).card :=
      Finset.card_image_of_injective _
        (sourceLineMap_withAtomFreeLine_injective M)

/-! ## Componentwise cluster counts -/

theorem atomBelongsToLayerComponent_withAtomFreeLine_iff
    (layer : AtomLayer M.layers.bounds)
    (component : M.LayerComponent layer) (atom : M.incidence.Atom) :
    M.withAtomFreeLine.AtomBelongsToLayerComponent layer
        (layerComponentEquiv M layer component) (atomEquiv M atom) ↔
      M.AtomBelongsToLayerComponent layer component atom := by
  constructor
  · rintro ⟨htargetMem, htargetComponent⟩
    have hsourceMem : atom ∈ M.layers.atomsAt layer :=
      (mem_atomsAt_withAtomFreeLine M layer atom _ rfl).mp htargetMem
    refine ⟨hsourceMem, ?_⟩
    apply (layerComponentEquiv M layer).injective
    calc
      layerComponentEquiv M layer
          (M.incidence.atomBondComponent (M.layers.atomsAt layer)
            ⟨atom, hsourceMem⟩) =
          M.withAtomFreeLine.incidence.atomBondComponent
            (M.withAtomFreeLine.layers.atomsAt layer)
            (atomInLayerEquiv M layer ⟨atom, hsourceMem⟩) :=
        layerComponentEquiv_atomBondComponent M layer ⟨atom, hsourceMem⟩
      _ = M.withAtomFreeLine.incidence.atomBondComponent
          (M.withAtomFreeLine.layers.atomsAt layer)
          ⟨atomEquiv M atom, htargetMem⟩ := by rfl
      _ = layerComponentEquiv M layer component := htargetComponent
  · rintro ⟨hsourceMem, hsourceComponent⟩
    have htargetMem : atomEquiv M atom ∈
        M.withAtomFreeLine.layers.atomsAt layer :=
      (mem_atomsAt_withAtomFreeLine M layer atom _ rfl).mpr hsourceMem
    refine ⟨htargetMem, ?_⟩
    calc
      M.withAtomFreeLine.incidence.atomBondComponent
          (M.withAtomFreeLine.layers.atomsAt layer)
          ⟨atomEquiv M atom, htargetMem⟩ =
          M.withAtomFreeLine.incidence.atomBondComponent
            (M.withAtomFreeLine.layers.atomsAt layer)
            (atomInLayerEquiv M layer ⟨atom, hsourceMem⟩) := by rfl
      _ = layerComponentEquiv M layer
          (M.incidence.atomBondComponent (M.layers.atomsAt layer)
            ⟨atom, hsourceMem⟩) :=
        (layerComponentEquiv_atomBondComponent
          M layer ⟨atom, hsourceMem⟩).symm
      _ = layerComponentEquiv M layer component :=
        congrArg (layerComponentEquiv M layer) hsourceComponent

theorem layerClusterMeetsComponent_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (cluster : M.LayerCluster h layer)
    (component : M.LayerComponent layer) :
    M.withAtomFreeLine.LayerClusterMeetsComponent hunion layer
        (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster)
        (layerComponentEquiv M layer component) ↔
      M.LayerClusterMeetsComponent h layer cluster component := by
  constructor
  · rintro ⟨targetAtom, htargetCluster, htargetComponent⟩
    let sourceAtom := (layerCAtomEquiv M layer).symm targetAtom
    have hatom : layerCAtomEquiv M layer sourceAtom = targetAtom :=
      (layerCAtomEquiv M layer).apply_symm_apply targetAtom
    have htargetOwner : M.withAtomFreeLine.layerClusterOf hunion layer
        targetAtom = layerClusterEquiv_withAtomFreeLine
          M h hunion layer cluster :=
      (M.withAtomFreeLine.mem_layerClusterCAtoms hunion layer _ _).mp
        htargetCluster
    have hsourceOwner : M.layerClusterOf h layer sourceAtom = cluster := by
      apply (layerClusterEquiv_withAtomFreeLine M h hunion layer).injective
      calc
        layerClusterEquiv_withAtomFreeLine M h hunion layer
            (M.layerClusterOf h layer sourceAtom) =
            M.withAtomFreeLine.layerClusterOf hunion layer
              (layerCAtomEquiv M layer sourceAtom) :=
          layerClusterEquiv_withAtomFreeLine_layerClusterOf
            M h hunion layer sourceAtom
        _ = M.withAtomFreeLine.layerClusterOf hunion layer targetAtom :=
          congrArg (M.withAtomFreeLine.layerClusterOf hunion layer) hatom
        _ = layerClusterEquiv_withAtomFreeLine M h hunion layer cluster :=
          htargetOwner
    refine ⟨sourceAtom,
      (M.mem_layerClusterCAtoms h layer cluster sourceAtom).mpr hsourceOwner,
      ?_⟩
    have hatomRaw : atomEquiv M sourceAtom.1.1 = targetAtom.1.1 := by
      change (layerCAtomEquiv M layer sourceAtom).1.1 = targetAtom.1.1
      exact congrArg (fun atom : M.withAtomFreeLine.LayerCAtom layer ↦ atom.1.1)
        hatom
    rw [← hatomRaw] at htargetComponent
    exact (atomBelongsToLayerComponent_withAtomFreeLine_iff
      M layer component sourceAtom.1.1).mp htargetComponent
  · rintro ⟨sourceAtom, hsourceCluster, hsourceComponent⟩
    refine ⟨layerCAtomEquiv M layer sourceAtom, ?_, ?_⟩
    · apply (M.withAtomFreeLine.mem_layerClusterCAtoms hunion layer _ _).mpr
      have hsourceOwner : M.layerClusterOf h layer sourceAtom = cluster :=
        (M.mem_layerClusterCAtoms h layer cluster sourceAtom).mp hsourceCluster
      rw [← layerClusterEquiv_withAtomFreeLine_layerClusterOf,
        hsourceOwner]
    · exact (atomBelongsToLayerComponent_withAtomFreeLine_iff
        M layer component sourceAtom.1.1).mpr hsourceComponent

/-- Exact componentwise cluster-count preservation. -/
theorem layerComponentClusterNumber_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (component : M.LayerComponent layer) :
    M.withAtomFreeLine.layerComponentClusterNumber hunion layer
        (layerComponentEquiv M layer component) =
      M.layerComponentClusterNumber h layer component := by
  classical
  let sourceClusters := (M.layerClusterFinset h layer).filter fun cluster ↦
    M.LayerClusterMeetsComponent h layer cluster component
  let targetClusters :=
    (M.withAtomFreeLine.layerClusterFinset hunion layer).filter fun cluster ↦
      M.withAtomFreeLine.LayerClusterMeetsComponent hunion layer cluster
        (layerComponentEquiv M layer component)
  have hfinsets : targetClusters = sourceClusters.image
      (layerClusterEquiv_withAtomFreeLine M h hunion layer) := by
    ext targetCluster
    constructor
    · intro htarget
      have htargetMeets : M.withAtomFreeLine.LayerClusterMeetsComponent
          hunion layer targetCluster (layerComponentEquiv M layer component) :=
        (Finset.mem_filter.mp htarget).2
      let sourceCluster :=
        (layerClusterEquiv_withAtomFreeLine M h hunion layer).symm targetCluster
      have hname : layerClusterEquiv_withAtomFreeLine M h hunion layer
          sourceCluster = targetCluster :=
        (layerClusterEquiv_withAtomFreeLine M h hunion layer
          ).apply_symm_apply targetCluster
      refine Finset.mem_image.mpr ⟨sourceCluster, ?_, hname⟩
      apply Finset.mem_filter.mpr
      constructor
      · simp [layerClusterFinset]
      · apply (layerClusterMeetsComponent_withAtomFreeLine_iff
          M h hunion layer sourceCluster component).mp
        rwa [hname]
    · intro htarget
      obtain ⟨sourceCluster, hsource, hname⟩ := Finset.mem_image.mp htarget
      apply Finset.mem_filter.mpr
      constructor
      · simp [layerClusterFinset]
      · have hsourceMeets : M.LayerClusterMeetsComponent h layer
            sourceCluster component := (Finset.mem_filter.mp hsource).2
        rw [← hname]
        exact (layerClusterMeetsComponent_withAtomFreeLine_iff
          M h hunion layer sourceCluster component).mpr hsourceMeets
  change targetClusters.card = sourceClusters.card
  calc
    targetClusters.card = (sourceClusters.image
        (layerClusterEquiv_withAtomFreeLine M h hunion layer)).card :=
      congrArg Finset.card hfinsets
    _ = sourceClusters.card := Finset.card_image_of_injective _
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).injective

end Boltzmann.Molecule.MoleculeData
