module

public import Boltzmann.HardSphere.Definition514AssociatedStructuralGluing
public import Boltzmann.HardSphere.Definition514AssociatedEventGluing

/-!
# Cover-free associated event and order gluing for Definition 5.14

A genuine family of local labeled associated reductions automatically covers
every ambient collision occurrence once the ambient trajectory is admissible
on the common associated window.  Consequently the complete atom--event
correspondence needs no independent collision-cover premise.

This file also transports the two event-time structure fields that depend
only on the canonical atom partition: parent order and the shifted physical
layer window.  The ambient incidence fields remain separate.  All statements
retain general Definition-5.7 overlap atoms and arbitrary positive physical
layers; no equation (5.59), equation (5.60), or Proposition 5.16 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

variable {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part))

/-- The collision equivalence assembled from genuine component reductions;
their local collision laws discharge the exact occurrence-cover premise. -/
def definition514GlueLabeledAssociatedCollisionEquiv_of_componentReductions
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1)) :
    M.1.data.incidence.CollisionAtom ≃
      CollisionOccurrenceOn epsilon trajectory
        (associatedTransportTime M.1.data layerWidth.1) :=
  definition514GlueLabeledAssociatedCollisionEquiv M Hprev layerWidth
    ambientLabels componentLabels trajectory componentReductions
      ambientAdmissible
      (definition514ProjectedCollisionOccurrenceCover_of_componentReductions
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions)

@[simp]
theorem definition514GlueLabeledAssociatedCollisionEquiv_of_componentReductions_apply_time
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom) :
    (definition514GlueLabeledAssociatedCollisionEquiv_of_componentReductions
      M Hprev layerWidth ambientLabels componentLabels trajectory
        componentReductions ambientAdmissible
          (definition514ComponentCollisionAtomFamilyEquiv M Hprev entry)).time =
      ((componentReductions entry.1).reduction.events.collisionEquiv
        entry.2).time := by
  exact definition514GlueLabeledAssociatedCollisionEquiv_apply_time M Hprev
    layerWidth ambientLabels componentLabels trajectory componentReductions
      ambientAdmissible
      (definition514ProjectedCollisionOccurrenceCover_of_componentReductions
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions) entry

/-- Complete ambient atom--event correspondence with the collision cover
derived internally from the supplied component reductions. -/
def definition514GlueLabeledAssociatedAtomEventCorrespondence_of_componentReductions
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1)) :
    AssociatedAtomEventCorrespondence M.1.data epsilon trajectory
      layerWidth.1 :=
  definition514GlueLabeledAssociatedAtomEventCorrespondence M Hprev layerWidth
    ambientLabels componentLabels trajectory componentReductions
      ambientAdmissible
      (definition514ProjectedCollisionOccurrenceCover_of_componentReductions
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions)

/-! ## Parent transport for the total atom partition -/

/-- Atoms related by an ambient parent bond have the same complete-component
owner. -/
theorem definition514AmbientAtomOwnerComponent_eq_of_parent
    {parent child : M.1.data.incidence.Atom}
    (hparent : M.1.data.incidence.Parent parent child) :
    definition514AmbientAtomOwnerComponent M parent =
      definition514AmbientAtomOwnerComponent M child := by
  rcases hparent with ⟨edge, hedge⟩
  have hparentOwner :=
    M.1.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      M.1.wellFormed.atomsHaveTwoBottomPorts parent .bottom edge hedge.2.1
  have hchildOwner :=
    M.1.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      M.1.wellFormed.atomsHaveTwoBottomPorts child .top edge hedge.2.2
  exact hparentOwner.symm.trans hchildOwner

/-- Parent order for two atoms presented through the exact dependent-sum
component partition. -/
theorem definition514ComponentEventTime_parent_order
    (parentEntry childEntry :
      Σ part : Option (Definition514SingleRoot M Hprev),
        (definition514ComponentPart M Hprev part).data.incidence.Atom)
    (hparent : M.1.data.incidence.Parent
      (definition514ComponentAtomFamilyEquiv M Hprev parentEntry)
      (definition514ComponentAtomFamilyEquiv M Hprev childEntry)) :
    (componentReductions childEntry.1).reduction.events.eventTime childEntry.2 <
      (componentReductions parentEntry.1).reduction.events.eventTime
        parentEntry.2 := by
  rcases parentEntry with ⟨parentPart, parent⟩
  rcases childEntry with ⟨childPart, child⟩
  have hparentMem := definition514ComponentAtomEmbedding_owner_mem M Hprev
    parentPart parent
  have hchildMem := definition514ComponentAtomEmbedding_owner_mem M Hprev
    childPart child
  have howner := definition514AmbientAtomOwnerComponent_eq_of_parent M hparent
  have hchildMem' :
      definition514AmbientAtomOwnerComponent M
          (definition514ComponentAtomFamilyEquiv M Hprev
            ⟨parentPart, parent⟩) ∈
        definition514ActualComponentSet M Hprev childPart := by
    rw [howner]
    exact hchildMem
  have hparts : parentPart = childPart :=
    definition514ActualComponentSet_owner_unique M Hprev hparentMem hchildMem'
  subst childPart
  have hlocalParent :
      (definition514ComponentPart M Hprev parentPart).data.incidence.Parent
        parent child :=
    (definition514ActualComponentRestriction_parent_iff M Hprev parentPart
      parent child).mpr hparent
  exact (componentReductions parentPart).reduction.parent_time_order
    hlocalParent

/-- The glued ambient event time strictly decreases along every source
parent-to-child bond. -/
theorem definition514GlueLabeledAssociatedEventTime_parent_order
    {parent child : M.1.data.incidence.Atom}
    (hparent : M.1.data.incidence.Parent parent child) :
    definition514GlueLabeledAssociatedEventTime M Hprev layerWidth
        ambientLabels componentLabels trajectory componentReductions child <
      definition514GlueLabeledAssociatedEventTime M Hprev layerWidth
        ambientLabels componentLabels trajectory componentReductions parent := by
  let parentEntry := (definition514ComponentAtomFamilyEquiv M Hprev).symm parent
  let childEntry := (definition514ComponentAtomFamilyEquiv M Hprev).symm child
  rw [← (definition514ComponentAtomFamilyEquiv M Hprev).apply_symm_apply
      parent,
    ← (definition514ComponentAtomFamilyEquiv M Hprev).apply_symm_apply
      child]
  rw [definition514GlueLabeledAssociatedEventTime_apply,
    definition514GlueLabeledAssociatedEventTime_apply]
  exact definition514ComponentEventTime_parent_order M Hprev layerWidth
    ambientLabels componentLabels trajectory componentReductions parentEntry
      childEntry (by
        simpa [parentEntry, childEntry] using hparent)

/-- The glued event time of every ambient atom lies in its exact shifted
physical layer window. -/
theorem definition514GlueLabeledAssociatedEventTime_layer
    (atom : M.1.data.incidence.Atom) :
    definition514GlueLabeledAssociatedEventTime M Hprev layerWidth
        ambientLabels componentLabels trajectory componentReductions atom ∈
      associatedLayerTimeWindow M.1.data layerWidth.1
        (M.1.data.layers.atomLayer atom) := by
  let entry := (definition514ComponentAtomFamilyEquiv M Hprev).symm atom
  rw [← (definition514ComponentAtomFamilyEquiv M Hprev).apply_symm_apply
    atom]
  rw [definition514GlueLabeledAssociatedEventTime_apply]
  exact definition514ComponentEventTime_mem_ambientAssociatedLayerWindow
    M Hprev layerWidth ambientLabels componentLabels trajectory
      componentReductions entry

end

end Boltzmann.HardSphere
