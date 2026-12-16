module

public import Boltzmann.Molecule.DisjointUnionPhysicalCanonicalRecovery
public import Boltzmann.Molecule.CanonicalComponentRestrictionFlatteningPhysical
public import Boltzmann.Molecule.ComponentRestrictionNaturality

/-!
# Actual subcomponent recovery inside a disjoint union

The complete-component reconstruction used in Proposition 5.16,
(5.61)--(5.64), locked paper pp. 52--53, must also recover a previously
assembled subcollection inside a larger union.  Restriction naturality and
actual nested restriction flattening give that recovery here.  The flattened
selection is proved to be the literal left or right component injection by
induction on the original component quotient and exact edge naming.

All five carriers, layers, unordered initial links and physical labels are
transported.  The original selections may be empty and may contain atom-free
components.  No forest, root, component-count or alignment premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical ComponentRestrictionConstruction

noncomputable section

namespace LabeledMolecule

private theorem left_component_decode
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (component : left.data.incidence.MoleculeComponent) :
    ((canonicalComponentRestrictionRealization
      (disjointUnion left right boundsEq labelDisjoint).wellFormed
      (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)
        ).moleculeComponentEquivSelectedSource
      ((disjointUnionLeftCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
        ).exactComponentEquiv component)).1 =
      RawIncidence.disjointUnionComponentInl left.data.incidence right.data.incidence component := by
  refine Quotient.inductionOn component ?_
  intro edge
  change (RawIncidence.disjointUnion left.data.incidence right.data.incidence
      ).moleculeComponentOfEdge
      (((componentRestrictionEdgeNaming
        (MoleculeData.disjointUnionData left.data right.data boundsEq)
        (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)).symm
        (componentRestrictionEdgeNaming
          (MoleculeData.disjointUnionData left.data right.data boundsEq)
          (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)
          (MoleculeData.disjointUnionLeftRestrictionEdgeEquiv
            left.data right.data boundsEq edge))).1) =
    RawIncidence.disjointUnionComponentInl left.data.incidence right.data.incidence
      (left.data.incidence.moleculeComponentOfEdge edge)
  rw [Equiv.symm_apply_apply]
  exact (RawIncidence.disjointUnionComponentInl_componentOfEdge
      left.data.incidence right.data.incidence edge).symm

private theorem right_component_decode
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (component : right.data.incidence.MoleculeComponent) :
    ((canonicalComponentRestrictionRealization
      (disjointUnion left right boundsEq labelDisjoint).wellFormed
      (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)
        ).moleculeComponentEquivSelectedSource
      ((disjointUnionRightCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
        ).exactComponentEquiv component)).1 =
      RawIncidence.disjointUnionComponentInr left.data.incidence right.data.incidence component := by
  refine Quotient.inductionOn component ?_
  intro edge
  change (RawIncidence.disjointUnion left.data.incidence right.data.incidence
      ).moleculeComponentOfEdge
      (((componentRestrictionEdgeNaming
        (MoleculeData.disjointUnionData left.data right.data boundsEq)
        (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)).symm
        (componentRestrictionEdgeNaming
          (MoleculeData.disjointUnionData left.data right.data boundsEq)
          (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)
          (MoleculeData.disjointUnionRightRestrictionEdgeEquiv
            left.data right.data boundsEq edge))).1) =
    RawIncidence.disjointUnionComponentInr left.data.incidence right.data.incidence
      (right.data.incidence.moleculeComponentOfEdge edge)
  rw [Equiv.symm_apply_apply]
  exact (RawIncidence.disjointUnionComponentInr_componentOfEdge
      left.data.incidence right.data.incidence edge).symm

private theorem left_flattened_components
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (components : Finset left.data.incidence.MoleculeComponent) :
    canonicalComponentRestrictionFlatteningComponents
      (disjointUnion left right boundsEq labelDisjoint).wellFormed
      (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)
      (components.map
        (disjointUnionLeftCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
          ).exactComponentEquiv.toEmbedding) =
      components.map
        (RawIncidence.disjointUnionComponentInlEmbedding left.data.incidence right.data.incidence) := by
  unfold canonicalComponentRestrictionFlatteningComponents
  ext component
  constructor
  · intro member
    obtain ⟨mapped, selected, equal⟩ := Finset.mem_map.mp member
    obtain ⟨original, originalSelected, rfl⟩ := Finset.mem_map.mp selected
    exact Finset.mem_map.mpr ⟨original, originalSelected,
      (left_component_decode left right boundsEq labelDisjoint original).symm.trans equal⟩
  · intro member
    obtain ⟨original, selected, equal⟩ := Finset.mem_map.mp member
    exact Finset.mem_map.mpr
      ⟨(disjointUnionLeftCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
          ).exactComponentEquiv original,
        Finset.mem_map.mpr ⟨original, selected, rfl⟩,
        (left_component_decode left right boundsEq labelDisjoint original).trans equal⟩

private theorem right_flattened_components
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (components : Finset right.data.incidence.MoleculeComponent) :
    canonicalComponentRestrictionFlatteningComponents
      (disjointUnion left right boundsEq labelDisjoint).wellFormed
      (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)
      (components.map
        (disjointUnionRightCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
          ).exactComponentEquiv.toEmbedding) =
      components.map
        (RawIncidence.disjointUnionComponentInrEmbedding left.data.incidence right.data.incidence) := by
  unfold canonicalComponentRestrictionFlatteningComponents
  ext component
  constructor
  · intro member
    obtain ⟨mapped, selected, equal⟩ := Finset.mem_map.mp member
    obtain ⟨original, originalSelected, rfl⟩ := Finset.mem_map.mp selected
    exact Finset.mem_map.mpr ⟨original, originalSelected,
      (right_component_decode left right boundsEq labelDisjoint original).symm.trans equal⟩
  · intro member
    obtain ⟨original, selected, equal⟩ := Finset.mem_map.mp member
    exact Finset.mem_map.mpr
      ⟨(disjointUnionRightCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
          ).exactComponentEquiv original,
        Finset.mem_map.mpr ⟨original, selected, rfl⟩,
        (right_component_decode left right boundsEq labelDisjoint original).trans equal⟩

/-- Any actual left component selection is recovered inside the union at
its literal left component image, with every physical label unchanged. -/
def disjointUnionLeftRestrictedPhysicalIso
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (components : Finset left.data.incidence.MoleculeComponent) :
    PhysicalLabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule left components)
      (canonicalComponentRestrictionLabeledMolecule
        (disjointUnion left right boundsEq labelDisjoint)
        (components.map
          (RawIncidence.disjointUnionComponentInlEmbedding left.data.incidence right.data.incidence))) := by
  let recovery := disjointUnionLeftCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
  have lifted := recovery.canonicalComponentRestrictionPhysicalIso components
  have flattening := canonicalComponentRestrictionFlatteningPhysicalIso
    (disjointUnion left right boundsEq labelDisjoint)
    (MoleculeData.disjointUnionDataLeftComponents left.data right.data boundsEq)
    (components.map recovery.exactComponentEquiv.toEmbedding)
  have complete := lifted.trans flattening
  dsimp only [recovery] at complete
  rw [left_flattened_components left right boundsEq labelDisjoint components] at complete
  exact complete

/-- Any actual right component selection is recovered inside the union at
its literal right component image, with every physical label unchanged. -/
def disjointUnionRightRestrictedPhysicalIso
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (components : Finset right.data.incidence.MoleculeComponent) :
    PhysicalLabeledMoleculeIso
      (canonicalComponentRestrictionLabeledMolecule right components)
      (canonicalComponentRestrictionLabeledMolecule
        (disjointUnion left right boundsEq labelDisjoint)
        (components.map
          (RawIncidence.disjointUnionComponentInrEmbedding left.data.incidence right.data.incidence))) := by
  let recovery := disjointUnionRightCanonicalRestrictionPhysicalIso left right boundsEq labelDisjoint
  have lifted := recovery.canonicalComponentRestrictionPhysicalIso components
  have flattening := canonicalComponentRestrictionFlatteningPhysicalIso
    (disjointUnion left right boundsEq labelDisjoint)
    (MoleculeData.disjointUnionDataRightComponents left.data right.data boundsEq)
    (components.map recovery.exactComponentEquiv.toEmbedding)
  have complete := lifted.trans flattening
  dsimp only [recovery] at complete
  rw [right_flattened_components left right boundsEq labelDisjoint components] at complete
  exact complete

/-- The left restricted physical recovery has the literal decoded line
injection, independently of the canonical names used for either restriction. -/
theorem disjointUnionLeftRestrictedPhysicalIso_line_source
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (components : Finset left.data.incidence.MoleculeComponent)
    (line : (canonicalComponentRestrictionLabeledMolecule left components).data.incidence.Line) :
    ((componentRestrictionLineNaming
      (disjointUnion left right boundsEq labelDisjoint).data
      (disjointUnion left right boundsEq labelDisjoint).wellFormed
      (components.map
        (RawIncidence.disjointUnionComponentInlEmbedding left.data.incidence right.data.incidence))
      ).symm
      ((disjointUnionLeftRestrictedPhysicalIso left right boundsEq labelDisjoint components
        ).dataIso.incidenceIso.lineEquiv line)).1 =
      RawIncidence.inlLine left.data.incidence right.data.incidence
        ((componentRestrictionLineNaming left.data left.wellFormed components).symm line).1 := by
  apply (disjointUnion left right boundsEq labelDisjoint).labels.injective
  change (canonicalComponentRestrictionLabeledMolecule
      (disjointUnion left right boundsEq labelDisjoint)
      (components.map
        (RawIncidence.disjointUnionComponentInlEmbedding left.data.incidence right.data.incidence))
      ).labels
      ((disjointUnionLeftRestrictedPhysicalIso left right boundsEq labelDisjoint components
        ).dataIso.incidenceIso.lineEquiv line) = _
  exact ((disjointUnionLeftRestrictedPhysicalIso left right boundsEq labelDisjoint components
    ).label_map line).trans
    (disjointUnion_label_inl left right boundsEq labelDisjoint
      ((componentRestrictionLineNaming left.data left.wellFormed components).symm line).1).symm

/-- The right restricted physical recovery has the literal decoded line
injection, independently of the canonical names used for either restriction. -/
theorem disjointUnionRightRestrictedPhysicalIso_line_source
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (components : Finset right.data.incidence.MoleculeComponent)
    (line : (canonicalComponentRestrictionLabeledMolecule right components).data.incidence.Line) :
    ((componentRestrictionLineNaming
      (disjointUnion left right boundsEq labelDisjoint).data
      (disjointUnion left right boundsEq labelDisjoint).wellFormed
      (components.map
        (RawIncidence.disjointUnionComponentInrEmbedding left.data.incidence right.data.incidence))
      ).symm
      ((disjointUnionRightRestrictedPhysicalIso left right boundsEq labelDisjoint components
        ).dataIso.incidenceIso.lineEquiv line)).1 =
      RawIncidence.inrLine left.data.incidence right.data.incidence
        ((componentRestrictionLineNaming right.data right.wellFormed components).symm line).1 := by
  apply (disjointUnion left right boundsEq labelDisjoint).labels.injective
  change (canonicalComponentRestrictionLabeledMolecule
      (disjointUnion left right boundsEq labelDisjoint)
      (components.map
        (RawIncidence.disjointUnionComponentInrEmbedding left.data.incidence right.data.incidence))
      ).labels
      ((disjointUnionRightRestrictedPhysicalIso left right boundsEq labelDisjoint components
        ).dataIso.incidenceIso.lineEquiv line) = _
  exact ((disjointUnionRightRestrictedPhysicalIso left right boundsEq labelDisjoint components
    ).label_map line).trans
    (disjointUnion_label_inr left right boundsEq labelDisjoint
      ((componentRestrictionLineNaming right.data right.wellFormed components).symm line).1).symm

end LabeledMolecule

end

end Boltzmann.Molecule
