module

public import Boltzmann.Molecule.ODeletionExactLayerClusterRank
public import Boltzmann.Molecule.ActualOffLayerRecollision
public import Boltzmann.Molecule.LayerCutCSkeletonAnchors
public import Boltzmann.Molecule.Cutting.OvOrder

/-!
# Individual exact cluster ranks under an actual off-layer O-deletion

Definition 12.8 and Proposition 12.9, printed pages 137--139 of the locked
arXiv:2408.07818v3. Only original edges incident to the queried physical
layer are used in the reflection step. On that carrier, parent-layer
monotonicity prevents the two halves of a deleted off-layer strand from
both occurring, so the actual replacement map is injective. The actual
retained incidence lifts then reflect layer-restricted O-serial paths.
This is not an arbitrary-edge reflection theorem.

The resulting literal C-skeleton bond equivalence is restricted to each
SAME original occurring-line cluster. Vertex, bond and endpoint-slot
correspondence proves its integer rank equality, including C-empty fibers.
No whole-layer sum is used to infer a termwise equality; no forest, cap,
fullness, target-source-family or graph-correspondence premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Boltzmann.Combinatorics

noncomputable section

variable {source target : MoleculeData}

private theorem c2649_layer_le_bottom
    (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (atom : data.incidence.Atom)
    (incident : data.incidence.EdgeAtAtomOnSide atom .bottom edge.val) :
    layer.val ≤ (data.layers.atomLayer atom).val := by
  obtain ⟨port, atEdge, inLayer⟩ := edge.property
  have portLayer := (data.layers.mem_atomsAt layer _).mp inLayer
  cases side : data.incidence.portSide port with
  | bottom =>
      have portAt : data.incidence.EdgeAtAtomOnSide
          (data.incidence.portAtom port) .bottom edge.val :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, atEdge⟩
      have same := wf.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide portAt incident
      rw [same] at portLayer
      exact le_of_eq (congrArg Subtype.val portLayer.symm)
  | top =>
      have portAt : data.incidence.EdgeAtAtomOnSide
          (data.incidence.portAtom port) .top edge.val :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, atEdge⟩
      have bound := wf.parentLayersMonotone
        ⟨edge.val, data.incidence.parentVia_of_edgeAtAtomOnSide
          wf.linePathWellFormed incident portAt⟩
      simpa only [portLayer] using bound

private theorem c2649_top_le_layer
    (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (edge : data.LayerIncidentEdge layer)
    (atom : data.incidence.Atom)
    (incident : data.incidence.EdgeAtAtomOnSide atom .top edge.val) :
    (data.layers.atomLayer atom).val ≤ layer.val := by
  obtain ⟨port, atEdge, inLayer⟩ := edge.property
  have portLayer := (data.layers.mem_atomsAt layer _).mp inLayer
  cases side : data.incidence.portSide port with
  | top =>
      have portAt : data.incidence.EdgeAtAtomOnSide
          (data.incidence.portAtom port) .top edge.val :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, atEdge⟩
      have same := wf.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide portAt incident
      rw [same] at portLayer
      exact le_of_eq (congrArg Subtype.val portLayer)
  | bottom =>
      have portAt : data.incidence.EdgeAtAtomOnSide
          (data.incidence.portAtom port) .bottom edge.val :=
        (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, atEdge⟩
      have bound := wf.parentLayersMonotone
        ⟨edge.val, data.incidence.parentVia_of_edgeAtAtomOnSide
          wf.linePathWellFormed portAt incident⟩
      simpa only [portLayer] using bound

private theorem c2649_strand_not_both
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (strand : OStrandAt source.incidence deletion.site.atom)
    (lower : ∃ edge : source.LayerIncidentEdge layer, edge.val = strand.lower)
    (upper : ∃ edge : source.LayerIncidentEdge layer, edge.val = strand.upper) : False := by
  obtain ⟨lowerEdge, lowerName⟩ := lower
  obtain ⟨upperEdge, upperName⟩ := upper
  have lowerBound := c2649_layer_le_bottom source deletion.sourceWellFormed layer
    lowerEdge deletion.site.atom (lowerName.symm ▸ strand.serial.1)
  have upperBound := c2649_top_le_layer source deletion.sourceWellFormed layer
    upperEdge deletion.site.atom (upperName.symm ▸ strand.serial.2.1)
  exact outside (Subtype.ext (Nat.le_antisymm upperBound lowerBound))

private theorem c2649_edgeMap_injective_on_layer
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (first second : source.LayerIncidentEdge layer)
    (equal : deletion.edgeMap first.val = deletion.edgeMap second.val) : first = second := by
  have fiber (strand : OStrandAt source.incidence deletion.site.atom)
      (firstMember : first.val ∈ strand.edges) (secondMember : second.val ∈ strand.edges) :
      first = second := by
    simp only [OStrandAt.edges, Finset.mem_insert, Finset.mem_singleton] at firstMember secondMember
    rcases firstMember with firstName | firstName <;>
      rcases secondMember with secondName | secondName
    · exact Subtype.ext (firstName.trans secondName.symm)
    · exact False.elim (c2649_strand_not_both deletion layer outside strand
        ⟨first, firstName⟩ ⟨second, secondName⟩)
    · exact False.elim (c2649_strand_not_both deletion layer outside strand
        ⟨second, secondName⟩ ⟨first, firstName⟩)
    · exact Subtype.ext (firstName.trans secondName.symm)
  rcases (deletion.edgeMap_eq_iff first.val second.val).mp equal with
    same | firstFiber | secondFiber
  · exact Subtype.ext same
  · exact fiber deletion.site.first firstFiber.1 firstFiber.2
  · exact fiber deletion.site.second secondFiber.1 secondFiber.2

private theorem c2649_layer_inverse
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (atom : target.incidence.Atom)
    (inLayer : target.layers.atomLayer atom = AtomLayer.cast deletion.bounds_eq layer) :
    source.layers.atomLayer (deletion.atomEquiv.symm atom).val = layer := by
  apply Subtype.ext
  have mapped := congrArg Subtype.val (deletion.atomLayer_map (deletion.atomEquiv.symm atom))
  have chosen := congrArg Subtype.val inLayer
  simp only [Equiv.apply_symm_apply, AtomLayer.val_cast] at mapped
  simp only [AtomLayer.val_cast] at chosen
  exact mapped.symm.trans chosen

private theorem c2649_target_incident_lift
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (edge : target.LayerIncidentEdge (AtomLayer.cast deletion.bounds_eq layer)) :
    ∃ original : source.LayerIncidentEdge layer, deletion.edgeMap original.val = edge.val := by
  obtain ⟨port, atEdge, inLayer⟩ := edge.property
  let atom := target.incidence.portAtom port
  have incident : target.incidence.EdgeAtAtomOnSide atom
      (target.incidence.portSide port) edge.val :=
    (target.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, atEdge⟩
  obtain ⟨originalEdge, originalAt, mapped⟩ :=
    deletion.exists_edgeAtAtomOnSide_of_target atom _ edge.val incident
  obtain ⟨original, originalName⟩ := source.layerIncidentEdge_exists_of_edgeAtAtomOnSide
    layer (deletion.atomEquiv.symm atom).val
    (c2649_layer_inverse deletion layer atom
      ((target.layers.mem_atomsAt _ atom).mp inLayer)) _ originalEdge originalAt
  exact ⟨original, (congrArg deletion.edgeMap originalName).trans mapped⟩

private theorem c2649_original_incident_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (edge : source.LayerIncidentEdge layer) :
    ∃ mapped : target.LayerIncidentEdge (AtomLayer.cast deletion.bounds_eq layer),
      mapped.val = deletion.edgeMap edge.val := by
  obtain ⟨port, atEdge, inLayer⟩ := edge.property
  have atomLayer := (source.layers.mem_atomsAt layer _).mp inLayer
  have notSite : source.incidence.portAtom port ≠ deletion.site.atom := by
    intro equal
    exact outside (equal ▸ atomLayer)
  exact target.layerIncidentEdge_exists_of_edgeAtAtomOnSide _
    (deletion.atomEquiv ⟨source.incidence.portAtom port, notSite⟩)
    ((deletion.atomLayer_map _).trans (congrArg (AtomLayer.cast deletion.bounds_eq) atomLayer))
    _ _ (deletion.edgeAtAtomOnSide_map _ notSite
      ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, atEdge⟩))

private theorem c2649_reflect_serial
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (atom : target.incidence.Atom)
    (inLayer : target.layers.atomLayer atom = AtomLayer.cast deletion.bounds_eq layer)
    (kind : target.incidence.atomKind atom = .O)
    (first second : source.LayerIncidentEdge layer)
    (serial : target.incidence.SerialAt atom
      (deletion.edgeMap first.val) (deletion.edgeMap second.val)) :
    source.SameLayerOvSegment layer first.val second.val := by
  obtain ⟨lowerLift, lowerIncidence, lowerMap⟩ :=
    deletion.exists_edgeAtAtomOnSide_of_target atom .bottom
      (deletion.edgeMap first.val) serial.1
  obtain ⟨upperLift, upperIncidence, upperMap⟩ :=
    deletion.exists_edgeAtAtomOnSide_of_target atom .top
      (deletion.edgeMap second.val) serial.2.1
  have sourceLayer := c2649_layer_inverse deletion layer atom inLayer
  obtain ⟨lower, lowerName⟩ := source.layerIncidentEdge_exists_of_edgeAtAtomOnSide
    layer (deletion.atomEquiv.symm atom).val sourceLayer .bottom lowerLift lowerIncidence
  obtain ⟨upper, upperName⟩ := source.layerIncidentEdge_exists_of_edgeAtAtomOnSide
    layer (deletion.atomEquiv.symm atom).val sourceLayer .top upperLift upperIncidence
  have lowerEqual := c2649_edgeMap_injective_on_layer deletion layer outside lower first
    ((congrArg deletion.edgeMap lowerName).trans lowerMap)
  have upperEqual := c2649_edgeMap_injective_on_layer deletion layer outside upper second
    ((congrArg deletion.edgeMap upperName).trans upperMap)
  have sourceKind : source.incidence.atomKind (deletion.atomEquiv.symm atom).val = .O := by
    have mapped := deletion.atomKind_map (deletion.atomEquiv.symm atom)
    rw [Equiv.apply_symm_apply] at mapped
    exact mapped.symm.trans kind
  have sourceLine : source.incidence.lineOfEdge first.val =
      source.incidence.lineOfEdge second.val := by
    apply deletion.lineEquiv.injective
    rw [← deletion.lineOfEdge_map first.val, ← deletion.lineOfEdge_map second.val]
    exact serial.2.2
  refine Relation.EqvGen.rel _ _
    ⟨(deletion.atomEquiv.symm atom).val, sourceLayer, sourceKind, Or.inl ⟨?_, ?_, sourceLine⟩⟩
  · simpa only [← lowerName, lowerEqual] using lowerIncidence
  · simpa only [← upperName, upperEqual] using upperIncidence

private theorem c2649_target_retained_iff
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    {first second : target.incidence.Edge}
    (connected : target.SameLayerOvSegment (AtomLayer.cast deletion.bounds_eq layer) first second) :
    (∃ edge : target.LayerIncidentEdge (AtomLayer.cast deletion.bounds_eq layer), edge.val = first) ↔
      (∃ edge : target.LayerIncidentEdge (AtomLayer.cast deletion.bounds_eq layer),
        edge.val = second) := by
  induction connected with
  | rel first second adjacent =>
      have support := target.layerOSerialAdjacent_retained _ adjacent
      exact ⟨fun _ => support.2, fun _ => support.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

private theorem c2649_reflect_path
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    {targetFirst targetSecond : target.incidence.Edge}
    (connected : target.SameLayerOvSegment (AtomLayer.cast deletion.bounds_eq layer)
      targetFirst targetSecond) :
    ∀ first second : source.LayerIncidentEdge layer,
      deletion.edgeMap first.val = targetFirst → deletion.edgeMap second.val = targetSecond →
      source.SameLayerOvSegment layer first.val second.val := by
  induction connected with
  | rel a b adjacent =>
      intro first second firstMap secondMap
      obtain ⟨atom, inLayer, kind, serial | serial⟩ := adjacent
      · exact c2649_reflect_serial deletion layer outside atom inLayer kind first second
          (by simpa only [firstMap, secondMap] using serial)
      · exact Relation.EqvGen.symm _ _
          (c2649_reflect_serial deletion layer outside atom inLayer kind second first
            (by simpa only [firstMap, secondMap] using serial))
  | refl edge =>
      intro first second firstMap secondMap
      have equal := c2649_edgeMap_injective_on_layer deletion layer outside first second
        (firstMap.trans secondMap.symm)
      exact equal ▸ Relation.EqvGen.refl first.val
  | symm a b _ ih =>
      intro first second firstMap secondMap
      exact Relation.EqvGen.symm _ _ (ih second first secondMap firstMap)
  | trans a b c firstPath _ firstIH secondIH =>
      intro first third firstMap thirdMap
      have firstRetained := c2649_original_incident_map deletion layer outside first
      obtain ⟨middleTarget, middleTargetName⟩ :=
        (c2649_target_retained_iff deletion layer firstPath).mp
          (by simpa only [firstMap] using firstRetained)
      obtain ⟨middle, middleMap⟩ := c2649_target_incident_lift deletion layer middleTarget
      exact Relation.EqvGen.trans _ _ _
        (firstIH first middle firstMap (middleMap.trans middleTargetName))
        (secondIH middle third (middleMap.trans middleTargetName) thirdMap)

private theorem c2649_map_path
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    {first second : source.incidence.Edge}
    (connected : source.SameLayerOvSegment layer first second) :
    target.SameLayerOvSegment (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.edgeMap first) (deletion.edgeMap second) := by
  have step {lower upper : source.incidence.Edge}
      (atom : source.incidence.Atom) (inLayer : source.layers.atomLayer atom = layer)
      (kind : source.incidence.atomKind atom = .O)
      (serial : source.incidence.SerialAt atom lower upper) :
      target.SameLayerOvSegment (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.edgeMap lower) (deletion.edgeMap upper) := by
    have notSite : atom ≠ deletion.site.atom := by
      intro equal
      exact outside (equal ▸ inLayer)
    exact Relation.EqvGen.rel _ _
      ⟨deletion.atomEquiv ⟨atom, notSite⟩,
        (deletion.atomLayer_map _).trans (congrArg (AtomLayer.cast deletion.bounds_eq) inLayer),
        (deletion.atomKind_map _).trans kind,
        Or.inl (deletion.serialAt_map atom notSite serial)⟩
  induction connected with
  | rel a b adjacent =>
      obtain ⟨atom, inLayer, kind, serial | serial⟩ := adjacent
      · exact step atom inLayer kind serial
      · exact Relation.EqvGen.symm _ _ (step atom inLayer kind serial)
  | refl edge => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ left right => exact Relation.EqvGen.trans _ _ _ left right

private theorem c2649_mem_mapped_oriented
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (edge : source.incidence.Edge) (member : edge ∈ segment.val) :
    deletion.edgeMap edge ∈
      (target.incidence.orientedCSkeletonEdge deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment)).edges := by
  rw [← List.mem_toFinset, target.incidence.orientedCSkeletonEdge_toFinset]
  change deletion.edgeMap edge ∈ (deletion.cSkeletonEdgeMap segment).val
  rw [deletion.cSkeletonEdgeMap_eq_maximalOvSegmentOf_of_mem segment member]
  exact target.incidence.mem_maximalOvSegmentOf _

private theorem c2649_bond_boundary_edges_map
    (deletion : ODeletion source target)
    (bond : source.incidence.CSkeletonBond deletion.sourceWellFormed.linePathWellFormed) :
    let original := source.incidence.orientedCSkeletonEdge
      deletion.sourceWellFormed.linePathWellFormed bond.val
    let mapped := target.incidence.orientedCSkeletonEdge
      deletion.targetWellFormed.linePathWellFormed (deletion.cSkeletonEdgeEquiv bond.val)
    mapped.firstEdge = deletion.edgeMap original.firstEdge ∧
      mapped.lastEdge = deletion.edgeMap original.lastEdge := by
  let original := source.incidence.orientedCSkeletonEdge
    deletion.sourceWellFormed.linePathWellFormed bond.val
  let mapped := target.incidence.orientedCSkeletonEdge
    deletion.targetWellFormed.linePathWellFormed (deletion.cSkeletonEdgeEquiv bond.val)
  let lower := source.incidence.cSkeletonBondLowerCAtom
    deletion.sourceWellFormed.linePathWellFormed bond
  let upper := source.incidence.cSkeletonBondUpperCAtom
    deletion.sourceWellFormed.linePathWellFormed bond
  have firstMember : original.firstEdge ∈ bond.val.val := by
    have member : original.firstEdge ∈ original.edges.toFinset :=
      List.mem_toFinset.mpr original.firstEdge_mem
    simpa only [original, source.incidence.orientedCSkeletonEdge_toFinset] using member
  have lastMember : original.lastEdge ∈ bond.val.val := by
    have member : original.lastEdge ∈ original.edges.toFinset :=
      List.mem_toFinset.mpr original.lastEdge_mem
    simpa only [original, source.incidence.orientedCSkeletonEdge_toFinset] using member
  have lowerSource : source.incidence.EdgeAtAtomOnSide lower.val .top original.firstEdge :=
    (source.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (source.incidence.cSkeletonBondLowerCAtom_mem
        deletion.sourceWellFormed.linePathWellFormed bond)
  have upperSource : source.incidence.EdgeAtAtomOnSide upper.val .bottom original.lastEdge :=
    (source.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (source.incidence.cSkeletonBondUpperCAtom_mem
        deletion.sourceWellFormed.linePathWellFormed bond)
  have lowerTarget : target.incidence.EdgeAtAtomOnSide
      (deletion.cAtomEquiv lower).val .top (deletion.edgeMap original.firstEdge) :=
    deletion.edgeAtAtomOnSide_map lower.val (deletion.cAtom_ne_site lower) lowerSource
  have upperTarget : target.incidence.EdgeAtAtomOnSide
      (deletion.cAtomEquiv upper).val .bottom (deletion.edgeMap original.lastEdge) :=
    deletion.edgeAtAtomOnSide_map upper.val (deletion.cAtom_ne_site upper) upperSource
  constructor
  · exact (mapped.eq_firstEdge_of_cAtom_top_incidence
      deletion.targetWellFormed.linePathWellFormed (deletion.cAtomEquiv lower)
      (c2649_mem_mapped_oriented deletion bond.val original.firstEdge firstMember)
      lowerTarget).symm
  · exact (mapped.eq_lastEdge_of_cAtom_bottom_incidence
      deletion.targetWellFormed.linePathWellFormed (deletion.cAtomEquiv upper)
      (c2649_mem_mapped_oriented deletion bond.val original.lastEdge lastMember)
      upperTarget).symm

private theorem c2649_isLayerBond_map_iff
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (bond : source.incidence.CSkeletonBond deletion.sourceWellFormed.linePathWellFormed) :
    target.IsLayerCSkeletonBond deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.cSkeletonBondEquiv bond) ↔
      source.IsLayerCSkeletonBond deletion.sourceWellFormed layer bond := by
  have layerRead (atom : source.incidence.CAtom) :
      target.layers.atomLayer (deletion.cAtomEquiv atom).val =
          AtomLayer.cast deletion.bounds_eq layer ↔
        source.layers.atomLayer atom.val = layer := by
    change target.layers.atomLayer
        (deletion.atomEquiv ⟨atom.val, deletion.cAtom_ne_site atom⟩) = _ ↔ _
    rw [deletion.atomLayer_map]
    constructor
    · intro equal
      apply Subtype.ext
      have values := congrArg Subtype.val equal
      simpa only [AtomLayer.val_cast] using values
    · exact congrArg (AtomLayer.cast deletion.bounds_eq)
  have boundaries := c2649_bond_boundary_edges_map deletion bond
  change target.IsLayerCSkeletonEdge deletion.targetWellFormed
      (AtomLayer.cast deletion.bounds_eq layer) (deletion.cSkeletonEdgeEquiv bond.val) ↔
    source.IsLayerCSkeletonEdge deletion.sourceWellFormed layer bond.val
  constructor
  · rintro ⟨targetEndpoints, targetPassage⟩
    have sourceEndpoints : ∀ atom ∈ source.incidence.cSkeletonEndpoints
        deletion.sourceWellFormed.linePathWellFormed bond.val,
        source.layers.atomLayer atom.val = layer := by
      intro atom member
      exact (layerRead atom).mp (targetEndpoints (deletion.cAtomEquiv atom)
        ((deletion.mem_cSkeletonEndpoints_map_iff bond.val atom).mpr member))
    refine ⟨sourceEndpoints, ?_⟩
    let lower := source.incidence.cSkeletonBondLowerCAtom
      deletion.sourceWellFormed.linePathWellFormed bond
    let upper := source.incidence.cSkeletonBondUpperCAtom
      deletion.sourceWellFormed.linePathWellFormed bond
    have lowerAt := (source.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (source.incidence.cSkeletonBondLowerCAtom_mem
        deletion.sourceWellFormed.linePathWellFormed bond)
    have upperAt := (source.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (source.incidence.cSkeletonBondUpperCAtom_mem
        deletion.sourceWellFormed.linePathWellFormed bond)
    have lowerLayer := sourceEndpoints lower
      ((source.incidence.mem_cSkeletonEndpoints _ _ _).mpr (Or.inl lowerAt))
    have upperLayer := sourceEndpoints upper
      ((source.incidence.mem_cSkeletonEndpoints _ _ _).mpr (Or.inr upperAt))
    obtain ⟨first, firstName⟩ := source.layerIncidentEdge_exists_of_edgeAtAtomOnSide
      layer lower.val lowerLayer .top _ lowerAt
    obtain ⟨last, lastName⟩ := source.layerIncidentEdge_exists_of_edgeAtAtomOnSide
      layer upper.val upperLayer .bottom _ upperAt
    rw [boundaries.1, boundaries.2] at targetPassage
    have lifted := c2649_reflect_path deletion layer outside targetPassage first last
      (congrArg deletion.edgeMap firstName) (congrArg deletion.edgeMap lastName)
    simpa only [firstName, lastName] using lifted
  · rintro ⟨sourceEndpoints, sourcePassage⟩
    constructor
    · intro targetAtom member
      let sourceAtom := deletion.cAtomEquiv.symm targetAtom
      have atomMap : deletion.cAtomEquiv sourceAtom = targetAtom :=
        deletion.cAtomEquiv.apply_symm_apply targetAtom
      have sourceMember := (deletion.mem_cSkeletonEndpoints_map_iff bond.val sourceAtom).mp
        (by simpa only [atomMap] using member)
      have mappedLayer := (layerRead sourceAtom).mpr (sourceEndpoints sourceAtom sourceMember)
      simpa only [atomMap] using mappedLayer
    · rw [boundaries.1, boundaries.2]
      exact c2649_map_path deletion layer outside sourcePassage

private def c2649_layerBondEquiv
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer) :
    source.LayerCSkeletonBond deletion.sourceWellFormed layer ≃
      target.LayerCSkeletonBond deletion.targetWellFormed (AtomLayer.cast deletion.bounds_eq layer) :=
  Equiv.subtypeEquiv deletion.cSkeletonBondEquiv fun bond =>
    (c2649_isLayerBond_map_iff deletion layer outside bond).symm

private def c2649_layerCAtomEquiv
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds) :
    source.LayerCAtom layer ≃ target.LayerCAtom (AtomLayer.cast deletion.bounds_eq layer) :=
  Equiv.subtypeEquiv deletion.cAtomEquiv fun atom => by
    constructor
    · intro inLayer
      change target.layers.atomLayer
        (deletion.atomEquiv ⟨atom.val, deletion.cAtom_ne_site atom⟩) = _
      exact (deletion.atomLayer_map ⟨atom.val, deletion.cAtom_ne_site atom⟩).trans
        (congrArg (AtomLayer.cast deletion.bounds_eq) inLayer)
    · intro inLayer
      change target.layers.atomLayer
        (deletion.atomEquiv ⟨atom.val, deletion.cAtom_ne_site atom⟩) = _ at inLayer
      rw [deletion.atomLayer_map] at inLayer
      apply Subtype.ext
      have values := congrArg Subtype.val inLayer
      simpa only [AtomLayer.val_cast] using values

private theorem c2649_clusterOfCAtom_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (atom : source.LayerCAtom layer) :
    target.exactLayerClusterOfCAtom deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (c2649_layerCAtomEquiv deletion layer atom) =
      deletion.exactLayerClusterEquiv layer
        (source.exactLayerClusterOfCAtom deletion.sourceWellFormed layer atom) := by
  let line := source.exactLayerCAtomLine deletion.sourceWellFormed layer atom
  let mappedAtom := c2649_layerCAtomEquiv deletion layer atom
  have sourceOn : source.incidence.AtomOnLine atom.val.val line.val :=
    source.atomOnLine_exactLayerCAtomLine deletion.sourceWellFormed layer atom
  have mappedOn : target.incidence.AtomOnLine mappedAtom.val.val
      (deletion.exactLayerLineEquiv layer line).val :=
    (deletion.atomOnLine_atomEquiv_iff
      ⟨atom.val.val, deletion.cAtom_ne_site atom.val⟩ line.val).mpr sourceOn
  have owner := target.exactLayerClusterOfLine_eq_clusterOfCAtom
    deletion.targetWellFormed (AtomLayer.cast deletion.bounds_eq layer) mappedAtom
    (deletion.exactLayerLineEquiv layer line).val mappedOn
  have sameLine :
      target.exactLayerLineOfAtomOnLine deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer) mappedAtom.val.val mappedAtom.property
          (deletion.exactLayerLineEquiv layer line).val mappedOn =
        deletion.exactLayerLineEquiv layer line := Subtype.ext rfl
  rw [sameLine] at owner
  exact owner.symm.trans (deletion.exactLayerClusterEquiv_clusterOfLine layer line).symm

private theorem c2649_lowerEndpoint_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (bond : source.LayerCSkeletonBond deletion.sourceWellFormed layer) :
    target.layerCSkeletonBondLowerEndpoint deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (c2649_layerBondEquiv deletion layer outside bond) =
      c2649_layerCAtomEquiv deletion layer
        (source.layerCSkeletonBondLowerEndpoint deletion.sourceWellFormed layer bond) := by
  have sourceMember := source.layerCSkeletonBondLowerCAtom_mem
    deletion.sourceWellFormed layer bond
  have mappedMember := (deletion.mem_lowerBoundary_map_iff bond.val.val
    (source.layerCSkeletonBondLowerCAtom deletion.sourceWellFormed layer bond)).mpr sourceMember
  have targetMember :
      target.layerCSkeletonBondLowerCAtom deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)
          (c2649_layerBondEquiv deletion layer outside bond) ∈
        target.incidence.cAtomsAtEdgeSide
          (target.incidence.orientedCSkeletonEdge deletion.targetWellFormed.linePathWellFormed
            (deletion.cSkeletonEdgeEquiv bond.val.val)).firstEdge .top :=
    target.layerCSkeletonBondLowerCAtom_mem deletion.targetWellFormed
      (AtomLayer.cast deletion.bounds_eq layer) (c2649_layerBondEquiv deletion layer outside bond)
  apply Subtype.ext
  apply Subtype.ext
  exact deletion.targetWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    ((target.incidence.mem_cAtomsAtEdgeSide _ _ _).mp targetMember)
    ((target.incidence.mem_cAtomsAtEdgeSide _ _ _).mp mappedMember)

private theorem c2649_upperEndpoint_map
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (bond : source.LayerCSkeletonBond deletion.sourceWellFormed layer) :
    target.layerCSkeletonBondUpperEndpoint deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (c2649_layerBondEquiv deletion layer outside bond) =
      c2649_layerCAtomEquiv deletion layer
        (source.layerCSkeletonBondUpperEndpoint deletion.sourceWellFormed layer bond) := by
  have sourceMember := source.layerCSkeletonBondUpperCAtom_mem
    deletion.sourceWellFormed layer bond
  have mappedMember := (deletion.mem_upperBoundary_map_iff bond.val.val
    (source.layerCSkeletonBondUpperCAtom deletion.sourceWellFormed layer bond)).mpr sourceMember
  have targetMember :
      target.layerCSkeletonBondUpperCAtom deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)
          (c2649_layerBondEquiv deletion layer outside bond) ∈
        target.incidence.cAtomsAtEdgeSide
          (target.incidence.orientedCSkeletonEdge deletion.targetWellFormed.linePathWellFormed
            (deletion.cSkeletonEdgeEquiv bond.val.val)).lastEdge .bottom :=
    target.layerCSkeletonBondUpperCAtom_mem deletion.targetWellFormed
      (AtomLayer.cast deletion.bounds_eq layer) (c2649_layerBondEquiv deletion layer outside bond)
  apply Subtype.ext
  apply Subtype.ext
  exact deletion.targetWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    ((target.incidence.mem_cAtomsAtEdgeSide _ _ _).mp targetMember)
    ((target.incidence.mem_cAtomsAtEdgeSide _ _ _).mp mappedMember)

private def c2649_clusterCAtomEquiv
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (cluster : source.ExactLayerCluster layer) :
    source.ExactLayerClusterCAtom deletion.sourceWellFormed layer cluster ≃
      target.ExactLayerClusterCAtom deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster) :=
  Equiv.subtypeEquiv (c2649_layerCAtomEquiv deletion layer) fun atom => by
    rw [c2649_clusterOfCAtom_map]
    exact ⟨congrArg (deletion.exactLayerClusterEquiv layer),
      fun h => (deletion.exactLayerClusterEquiv layer).injective h⟩

private def c2649_clusterBondEquiv
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (cluster : source.ExactLayerCluster layer) :
    source.ExactLayerClusterBond deletion.sourceWellFormed layer cluster ≃
      target.ExactLayerClusterBond deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster) :=
  Equiv.subtypeEquiv (c2649_layerBondEquiv deletion layer outside) fun bond => by
    rw [c2649_lowerEndpoint_map, c2649_clusterOfCAtom_map]
    exact ⟨congrArg (deletion.exactLayerClusterEquiv layer),
      fun h => (deletion.exactLayerClusterEquiv layer).injective h⟩

private def c2649_clusterBondGraphIso
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (cluster : source.ExactLayerCluster layer) :
    FiniteUndirectedMultigraphIso
      (source.exactLayerClusterBondMultigraph deletion.sourceWellFormed layer cluster)
      (target.exactLayerClusterBondMultigraph deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster)) where
  vertexEquiv := c2649_clusterCAtomEquiv deletion layer cluster
  edgeEquiv := c2649_clusterBondEquiv deletion layer outside cluster
  endpoints_map bond := by
    change Sym2.mk _ _ = Sym2.map (c2649_clusterCAtomEquiv deletion layer cluster) (Sym2.mk _ _)
    rw [Sym2.map_mk]
    apply congrArg₂ Sym2.mk
    · apply Subtype.ext
      change target.layerCSkeletonBondLowerEndpoint deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)
          (c2649_layerBondEquiv deletion layer outside bond.val) =
        c2649_layerCAtomEquiv deletion layer
          (source.layerCSkeletonBondLowerEndpoint deletion.sourceWellFormed layer bond.val)
      exact c2649_lowerEndpoint_map deletion layer outside bond.val
    · apply Subtype.ext
      change target.layerCSkeletonBondUpperEndpoint deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)
          (c2649_layerBondEquiv deletion layer outside bond.val) =
        c2649_layerCAtomEquiv deletion layer
          (source.layerCSkeletonBondUpperEndpoint deletion.sourceWellFormed layer bond.val)
      exact c2649_upperEndpoint_map deletion layer outside bond.val

/-- An actual O-deletion outside the queried physical layer preserves
each corresponding exact cluster's integer recollision number. This is
the SAME occurring-line cluster equivalence and the complete literal
C-atom/bond fiber, including C-empty and atom-free-line clusters. -/
theorem exactLayerClusterRecollisionNumber_map_of_site_ne
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (cluster : source.ExactLayerCluster layer) :
    target.exactLayerClusterRecollisionNumber deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster) =
      source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer cluster :=
  (c2649_clusterBondGraphIso deletion layer outside cluster).circuitRank_eq.symm

end

end Boltzmann.Molecule.ODeletion
