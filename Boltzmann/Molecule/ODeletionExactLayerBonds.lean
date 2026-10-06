module

public import Boltzmann.Molecule.ODeletionExactLayerOvSegments
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# The actual physical-layer C-skeleton bond carrier after O-deletion

The existing global `cSkeletonBondEquiv` restricts to the SAME selected
physical layer when the actual deleted site lies there. Actual C-boundary
incidences identify the mapped first and last edges separately, and the
layer-local ov-connectivity theorem preserves and reflects the intervening
same-layer passage. Thus no ambient connectivity is used as a substitute
for the induced-layer bond condition.

The equivalence retains literal maximal-segment identities and both slots
of loops. No fullness, forest, positive-rank or nonempty-component premise
is imposed. Exact cluster fibers, their rank invariance, refinement counts
and thin layers are subsequent consumers, not conclusions of this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

noncomputable section

variable {source target : MoleculeData}

private theorem c2607_mem_mapped_oriented
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (edge : source.incidence.Edge) (member : edge ∈ segment.val) :
    deletion.edgeMap edge ∈
      (target.incidence.orientedCSkeletonEdge deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment)).edges := by
  rw [← List.mem_toFinset, target.incidence.orientedCSkeletonEdge_toFinset]
  change deletion.edgeMap edge ∈ (deletion.cSkeletonEdgeMap segment).val
  rw [deletion.cSkeletonEdgeMap_eq_maximalOvSegmentOf_of_mem segment member]
  exact target.incidence.mem_maximalOvSegmentOf _

private theorem c2607_bond_boundary_edges_map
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
      (c2607_mem_mapped_oriented deletion bond.val original.firstEdge firstMember)
      lowerTarget).symm
  · exact (mapped.eq_lastEdge_of_cAtom_bottom_incidence
      deletion.targetWellFormed.linePathWellFormed (deletion.cAtomEquiv upper)
      (c2607_mem_mapped_oriented deletion bond.val original.lastEdge lastMember)
      upperTarget).symm

private theorem c2607_isLayerCSkeletonBond_map_iff
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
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
  have boundaries := c2607_bond_boundary_edges_map deletion bond
  change target.IsLayerCSkeletonEdge deletion.targetWellFormed
      (AtomLayer.cast deletion.bounds_eq layer) (deletion.cSkeletonEdgeEquiv bond.val) ↔
    source.IsLayerCSkeletonEdge deletion.sourceWellFormed layer bond.val
  constructor
  · rintro ⟨targetEndpoints, targetPassage⟩
    constructor
    · intro atom member
      exact (layerRead atom).mp (targetEndpoints (deletion.cAtomEquiv atom)
        ((deletion.mem_cSkeletonEndpoints_map_iff bond.val atom).mpr member))
    · rw [boundaries.1, boundaries.2] at targetPassage
      exact (deletion.sameLayerOvSegment_edgeMap_iff layer siteInLayer _ _).mp targetPassage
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
      exact (deletion.sameLayerOvSegment_edgeMap_iff layer siteInLayer _ _).mpr sourcePassage

/-- The existing actual global bond equivalence restricts to the SAME
physical-layer bond carrier. Original maximal-segment identities, parallel
bonds and the two possible coincident endpoint slots are retained literally. -/
def layerCSkeletonBondEquiv
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer) :
    source.LayerCSkeletonBond deletion.sourceWellFormed layer ≃
      target.LayerCSkeletonBond deletion.targetWellFormed (AtomLayer.cast deletion.bounds_eq layer) :=
  Equiv.subtypeEquiv deletion.cSkeletonBondEquiv fun bond =>
    (c2607_isLayerCSkeletonBond_map_iff deletion layer siteInLayer bond).symm

/-- The restricted equivalence uses exactly the original actual global
segment map; it does not choose a fresh bond representative or endpoint pair. -/
@[simp] theorem layerCSkeletonBondEquiv_segment
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (bond : source.LayerCSkeletonBond deletion.sourceWellFormed layer) :
    (deletion.layerCSkeletonBondEquiv layer siteInLayer bond).val.val =
      deletion.cSkeletonEdgeEquiv bond.val.val :=
  rfl

end

end Boltzmann.Molecule.ODeletion
