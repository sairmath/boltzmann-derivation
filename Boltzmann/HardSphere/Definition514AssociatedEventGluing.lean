module

public import Boltzmann.HardSphere.Definition514ProjectedOverlapOccurrenceEmbedding
public import Boltzmann.HardSphere.Definition514ProjectedCollisionOccurrenceEmbedding
public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Associated atom--event correspondence gluing for Definition 5.14

This file assembles the event correspondences of genuine labeled
associated reductions on the canonical residual and single-root components.
The construction retains the complete Definition-5.7 atom carrier: collision
atoms are sent through an exact occurrence-family equivalence, while overlap
atoms are sent through the corresponding occurrence-family embedding.

The only extra collision hypothesis is the exact ambient collision cover
isolated by the general C577 occurrence theorem.  No C-molecule assumption is
made, so overlap atoms are not discarded.  This file constructs only the
`AssociatedAtomEventCorrespondence`; incidence, parent order, layer windows,
and the complete ambient reduction remain separate obligations.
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

/-! ## Event time -/

/-- The ambient event time is the local event time in the unique canonical
component containing the atom. -/
def definition514GlueLabeledAssociatedEventTime
    (atom : M.1.data.incidence.Atom) : ℝ≥0 :=
  let entry := (definition514ComponentAtomFamilyEquiv M Hprev).symm atom
  (componentReductions entry.1).reduction.events.eventTime entry.2

/-- Event-time gluing reads literally the component event time on a glued
atom. -/
@[simp]
theorem definition514GlueLabeledAssociatedEventTime_apply
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    definition514GlueLabeledAssociatedEventTime M Hprev layerWidth
        ambientLabels componentLabels trajectory componentReductions
        (definition514ComponentAtomFamilyEquiv M Hprev entry) =
      (componentReductions entry.1).reduction.events.eventTime entry.2 := by
  unfold definition514GlueLabeledAssociatedEventTime
  rw [Equiv.symm_apply_apply]

/-! ## Collision events -/

/-- Component collision correspondences, with every local occurrence carrier
cast to the common ambient associated horizon. -/
def definition514ComponentCollisionEventFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom) ≃
    (Σ part : Option (Definition514SingleRoot M Hprev),
      CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory)
        (associatedTransportTime M.1.data layerWidth.1)) :=
  Equiv.sigmaCongrRight fun part =>
    (componentReductions part).reduction.events.collisionEquiv.trans
      (collisionOccurrenceHorizonCast
        (definition514Ambient_component_associatedTransportTime_eq M Hprev
          layerWidth.1 part).symm)

/-- Exact ambient collision correspondence, conditional only on the exact
no-cross-component collision cover. -/
def definition514GlueLabeledAssociatedCollisionEquiv
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 (associatedTransportTime M.1.data layerWidth.1)))
    (collisionCover : Definition514ProjectedCollisionOccurrenceCover
      (epsilon := epsilon) M Hprev ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1)) :
    M.1.data.incidence.CollisionAtom ≃
      CollisionOccurrenceOn epsilon trajectory
        (associatedTransportTime M.1.data layerWidth.1) :=
  (definition514ComponentCollisionAtomFamilyEquiv M Hprev).symm.trans
    ((definition514ComponentCollisionEventFamilyEquiv M Hprev layerWidth
      ambientLabels componentLabels trajectory componentReductions).trans
    (definition514ProjectedCollisionOccurrenceFamilyEquiv M Hprev
      ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1) ambientAdmissible
          collisionCover))

/-- Collision gluing preserves the event time supplied by the local
correspondence. -/
@[simp]
theorem definition514GlueLabeledAssociatedCollisionEquiv_apply_time
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 (associatedTransportTime M.1.data layerWidth.1)))
    (collisionCover : Definition514ProjectedCollisionOccurrenceCover
      (epsilon := epsilon) M Hprev ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1))
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom) :
    (definition514GlueLabeledAssociatedCollisionEquiv M Hprev layerWidth
      ambientLabels componentLabels trajectory componentReductions
        ambientAdmissible collisionCover
          (definition514ComponentCollisionAtomFamilyEquiv M Hprev entry)).time =
      ((componentReductions entry.1).reduction.events.collisionEquiv
        entry.2).time := by
  simp only [definition514GlueLabeledAssociatedCollisionEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply,
    definition514ComponentCollisionEventFamilyEquiv,
    Equiv.sigmaCongrRight_apply]
  rfl

/-! ## Overlap events -/

/-- Component overlap embeddings, with every local occurrence carrier cast to
the common ambient associated horizon. -/
def definition514ComponentOverlapEventFamilyEmbedding :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) ↪
    (Σ part : Option (Definition514SingleRoot M Hprev),
      OverlapOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory)
        (associatedTransportTime M.1.data layerWidth.1)) :=
  Function.Embedding.sigmaMap
    (Equiv.refl (Option (Definition514SingleRoot M Hprev))).toEmbedding
    (fun part =>
      (componentReductions part).reduction.events.overlapEmbedding.trans
        (overlapOccurrenceHorizonCast
          (definition514Ambient_component_associatedTransportTime_eq M Hprev
            layerWidth.1 part).symm).toEmbedding)

/-- Ambient overlap embedding obtained from the exact atom partition and the
general projected-occurrence family embedding. -/
def definition514GlueLabeledAssociatedOverlapEmbedding :
    M.1.data.incidence.OverlapAtom ↪
      OverlapOccurrenceOn epsilon trajectory
        (associatedTransportTime M.1.data layerWidth.1) :=
  (definition514ComponentOverlapAtomFamilyEquiv M Hprev).symm.toEmbedding.trans
    ((definition514ComponentOverlapEventFamilyEmbedding M Hprev layerWidth
      ambientLabels componentLabels trajectory componentReductions).trans
    (definition514ProjectedOverlapOccurrenceFamilyEmbedding M Hprev
      ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1)))

/-- Overlap gluing preserves the event time supplied by the local
correspondence. -/
@[simp]
theorem definition514GlueLabeledAssociatedOverlapEmbedding_apply_time
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) :
    (definition514GlueLabeledAssociatedOverlapEmbedding M Hprev layerWidth
      ambientLabels componentLabels trajectory componentReductions
        (definition514ComponentOverlapAtomFamilyEquiv M Hprev entry)).time =
      ((componentReductions entry.1).reduction.events.overlapEmbedding
        entry.2).time := by
  simp only [definition514GlueLabeledAssociatedOverlapEmbedding,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply,
    definition514ComponentOverlapEventFamilyEmbedding,
    Function.Embedding.sigmaMap_apply]
  rfl

/-! ## Complete atom--event correspondence -/

/-- Assemble the complete associated atom--event correspondence on the
ambient Definition-5.7 molecule.  The construction is exact for both atom
kinds and uses the common associated horizon at every stage. -/
def definition514GlueLabeledAssociatedAtomEventCorrespondence
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 (associatedTransportTime M.1.data layerWidth.1)))
    (collisionCover : Definition514ProjectedCollisionOccurrenceCover
      (epsilon := epsilon) M Hprev ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1)) :
    AssociatedAtomEventCorrespondence M.1.data epsilon trajectory
      layerWidth.1 where
  eventTime := definition514GlueLabeledAssociatedEventTime M Hprev layerWidth
    ambientLabels componentLabels trajectory componentReductions
  collisionEquiv := definition514GlueLabeledAssociatedCollisionEquiv M Hprev
    layerWidth ambientLabels componentLabels trajectory componentReductions
      ambientAdmissible collisionCover
  overlapEmbedding := definition514GlueLabeledAssociatedOverlapEmbedding
    M Hprev layerWidth ambientLabels componentLabels trajectory
      componentReductions
  collision_time atom := by
    let entry := (definition514ComponentCollisionAtomFamilyEquiv M Hprev).symm
      atom
    rw [← (definition514ComponentCollisionAtomFamilyEquiv M Hprev
      ).apply_symm_apply atom]
    rw [definition514ComponentCollisionAtomFamilyEquiv_apply_val]
    rw [definition514GlueLabeledAssociatedEventTime_apply]
    rw [definition514GlueLabeledAssociatedCollisionEquiv_apply_time]
    exact (componentReductions entry.1).reduction.events.collision_time entry.2
  overlap_time atom := by
    let entry := (definition514ComponentOverlapAtomFamilyEquiv M Hprev).symm
      atom
    rw [← (definition514ComponentOverlapAtomFamilyEquiv M Hprev
      ).apply_symm_apply atom]
    rw [definition514ComponentOverlapAtomFamilyEquiv_apply_val]
    rw [definition514GlueLabeledAssociatedEventTime_apply]
    rw [definition514GlueLabeledAssociatedOverlapEmbedding_apply_time]
    exact (componentReductions entry.1).reduction.events.overlap_time entry.2

end

end Boltzmann.HardSphere
