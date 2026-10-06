module

public import Boltzmann.Molecule.LayerCutOvAdjacency

/-!
# Exact layer-restricted ov connectivity through retained cut edges

Every nontrivial O-serial step has both endpoints in the retained branch.
Consequently the generated equivalence relation on that branch is exactly
the restriction of the full generated relation, not an assumed converse
between ambient and layer connectivity. Applying this argument to BOTH
the original layer and the actual cut proves the exact naming iff.
The statement concerns connectivity only; ordered skeleton data are a
separate obligation and are not replaced by edge membership.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

private theorem layerCutEqvGen_range_iff
    {source target : Type*} (naming : source → target)
    (relation : target → target → Prop)
    (support : ∀ left right, relation left right →
      (∃ original, naming original = left) ∧ (∃ original, naming original = right))
    {left right : target} (connected : Relation.EqvGen relation left right) :
    (∃ original, naming original = left) ↔ (∃ original, naming original = right) := by
  induction connected with
  | rel left right adjacent =>
      exact ⟨fun _ => (support left right adjacent).2,
        fun _ => (support left right adjacent).1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

private theorem layerCutEqvGen_pullback_iff
    {source target : Type*} (naming : source → target)
    (injective : Function.Injective naming)
    (relation : target → target → Prop)
    (support : ∀ left right, relation left right →
      (∃ original, naming original = left) ∧ (∃ original, naming original = right))
    (first second : source) :
    Relation.EqvGen relation (naming first) (naming second) ↔
      Relation.EqvGen (fun left right => relation (naming left) (naming right))
        first second := by
  have reflects : ∀ {left right}, Relation.EqvGen relation left right →
      ∀ originalLeft originalRight, naming originalLeft = left →
        naming originalRight = right →
          Relation.EqvGen (fun a b => relation (naming a) (naming b))
            originalLeft originalRight := by
    intro left right connected
    induction connected with
    | rel left right adjacent =>
        intro originalLeft originalRight leftName rightName
        exact Relation.EqvGen.rel _ _ (by simpa only [leftName, rightName] using adjacent)
    | refl value =>
        intro originalLeft originalRight leftName rightName
        have equal := injective (leftName.trans rightName.symm)
        subst originalRight
        exact Relation.EqvGen.refl _
    | symm _ _ _ ih =>
        intro originalLeft originalRight leftName rightName
        exact Relation.EqvGen.symm _ _ (ih originalRight originalLeft rightName leftName)
    | trans left middle right firstPath _ firstIH secondIH =>
        intro originalLeft originalRight leftName rightName
        obtain ⟨originalMiddle, middleName⟩ :=
          (layerCutEqvGen_range_iff naming relation support firstPath).mp
            ⟨originalLeft, leftName⟩
        exact Relation.EqvGen.trans _ _ _
          (firstIH originalLeft originalMiddle leftName middleName)
          (secondIH originalMiddle originalRight middleName rightName)
  constructor
  · intro connected
    exact reflects connected first second rfl rfl
  · intro connected
    induction connected with
    | rel _ _ adjacent => exact Relation.EqvGen.rel _ _ adjacent
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ firstIH secondIH => exact Relation.EqvGen.trans _ _ _ firstIH secondIH

/-- Connectivity in the actual cut cannot enter or leave the retained
original-edge image, even through a chain of intermediate cut edges. -/
theorem layerCutMoleculeData_sameLayerOvSegment_retained_iff
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    {first second : (data.layerCutMoleculeData h layer).incidence.Edge}
    (connected : (data.layerCutMoleculeData h layer).SameLayerOvSegment
      (data.layerCutSoleLayer layer) first second) :
    (∃ retained : data.LayerIncidentEdge layer,
      data.layerCutEdgeEquivIdentity layer (Sum.inl retained) = first) ↔
    (∃ retained : data.LayerIncidentEdge layer,
      data.layerCutEdgeEquivIdentity layer (Sum.inl retained) = second) :=
  layerCutEqvGen_range_iff
    (fun retained => data.layerCutEdgeEquivIdentity layer (Sum.inl retained))
    ((data.layerCutMoleculeData h layer).LayerOSerialAdjacent (data.layerCutSoleLayer layer))
    (fun _ _ adjacent => data.layerCutMoleculeData_layerOSerialAdjacent_retained
      h layer adjacent) connected

/-- The full actual cut relation on named retained edges is exactly
the original layer-restricted ov relation, in both directions. -/
theorem layerCutMoleculeData_sameLayerOvSegment_naming_iff
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (first second : data.LayerIncidentEdge layer) :
    (data.layerCutMoleculeData h layer).SameLayerOvSegment
        (data.layerCutSoleLayer layer)
        (data.layerCutEdgeEquivIdentity layer (Sum.inl first))
        (data.layerCutEdgeEquivIdentity layer (Sum.inl second)) ↔
      data.SameLayerOvSegment layer first.1 second.1 := by
  let naming : data.LayerIncidentEdge layer →
      (data.layerCutMoleculeData h layer).incidence.Edge :=
    fun retained => data.layerCutEdgeEquivIdentity layer (Sum.inl retained)
  have namingInjective : Function.Injective naming := by
    intro left right sameName
    exact Sum.inl.inj ((data.layerCutEdgeEquivIdentity layer).injective sameName)
  have cutIff := layerCutEqvGen_pullback_iff naming namingInjective
    ((data.layerCutMoleculeData h layer).LayerOSerialAdjacent (data.layerCutSoleLayer layer))
    (fun _ _ adjacent => data.layerCutMoleculeData_layerOSerialAdjacent_retained
      h layer adjacent) first second
  have originalIff := layerCutEqvGen_pullback_iff
    (fun retained : data.LayerIncidentEdge layer => retained.1) Subtype.val_injective
    (data.LayerOSerialAdjacent layer)
    (fun _ _ adjacent => data.layerOSerialAdjacent_retained layer adjacent) first second
  have relations :
      (fun left right : data.LayerIncidentEdge layer =>
        (data.layerCutMoleculeData h layer).LayerOSerialAdjacent
          (data.layerCutSoleLayer layer) (naming left) (naming right)) =
      (fun left right : data.LayerIncidentEdge layer =>
        data.LayerOSerialAdjacent layer left.1 right.1) := by
    funext left right
    exact propext (data.layerCutMoleculeData_layerOSerialAdjacent_naming_iff
      h layer left right)
  exact cutIff.trans (by rw [relations]; exact originalIff.symm)

end Boltzmann.Molecule.MoleculeData
