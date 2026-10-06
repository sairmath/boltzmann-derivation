module

public import Boltzmann.HardSphere.Definition514AssociatedForwardCarrier

/-!
# Assembly interface for forward associated component reductions

The segment--piece carrier, normalized-label compatibility, shifted-window
admissibility, positivity, and molecule well-formedness of a projected
Definition-5.14 component are now automatic.  This file isolates the exact
remaining event and incidence data and assembles it into a complete labeled
associated topological reduction.

The collision cover is an explicit input because it is precisely what turns
ambient local-window admissibility into projected local-window admissibility.
Later ambient event transport proves that cover; it is not silently inferred
from aggregate event counts.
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
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (ambientReduction : LabeledAssociatedTopologicalReduction M.1.data
      epsilon trajectory layerWidth.1 ambientLabels)

/-- Exactly the event-facing fields still required after the canonical
associated segment carrier has been restricted to one component. -/
structure Definition514ProjectedAssociatedReductionEventData
    (part : Option (Definition514SingleRoot M Hprev)) where
  events : AssociatedAtomEventCorrespondence
    (definition514ComponentPart M Hprev part).data epsilon
    (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
      (componentLabels part) trajectory) layerWidth.1
  collision_incidence :
    ∀ (atom :
        (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom)
      (segment :
        (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
      (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part segment).1.TouchesCollisionOnSide side
          (events.collisionEquiv atom)
  overlap_incidence :
    ∀ (atom :
        (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom)
      (segment :
        (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
      (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part segment).1.TouchesOverlapOnSide side
          (events.overlapEmbedding atom)
  parent_time_order :
    ∀ {parent child :
      (definition514ComponentPart M Hprev part).data.incidence.Atom},
      (definition514ComponentPart M Hprev part).data.incidence.Parent
          parent child →
        events.eventTime child < events.eventTime parent
  sameLine_sameParticle :
    ∀ first second :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment,
      first.BelongToSameLine second →
        (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part first).1.particle =
        (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
          layerWidth ambientLabels componentLabels trajectory ambientReduction
            part second).1.particle
  layer_time :
    ∀ atom : (definition514ComponentPart M Hprev part).data.incidence.Atom,
      events.eventTime atom ∈
        associatedLayerTimeWindow
          (definition514ComponentPart M Hprev part).data layerWidth.1
          ((definition514ComponentPart M Hprev part).data.layers.atomLayer atom)

/-- Assemble a complete associated reduction on one projected component from
the exact ambient collision cover and the remaining event-facing fields. -/
def definition514ProjectedComponentAssociatedTopologicalReduction
    (cover : Definition514ProjectedCollisionOccurrenceCover
      (epsilon := epsilon) M Hprev ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1))
    (part : Option (Definition514SingleRoot M Hprev))
    (eventData : Definition514ProjectedAssociatedReductionEventData M Hprev
      layerWidth ambientLabels componentLabels trajectory ambientReduction
        part) :
    AssociatedTopologicalReduction
      (definition514ComponentPart M Hprev part).data epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) layerWidth.1 where
  dimension_at_least_two :=
    ambientReduction.reduction.dimension_at_least_two
  lowestLayerPositive := by
    have hbounds :=
      (definition514ActualComponentRestriction M Hprev part).bounds_eq
    rw [← hbounds]
    exact ambientReduction.reduction.lowestLayerPositive
  epsilon_pos := ambientReduction.reduction.epsilon_pos
  tau_pos := ambientReduction.reduction.tau_pos
  moleculeWellFormed := (definition514ComponentPart M Hprev part).wellFormed
  trajectoryAdmissible :=
    definition514ProjectedComponentTrajectory_admissibleOn_associatedWindow_of_cover
      M Hprev layerWidth ambientLabels componentLabels trajectory
        ambientReduction.reduction.trajectoryAdmissible cover part
  segmentPieceEquiv :=
    definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part
  events := eventData.events
  collision_incidence := eventData.collision_incidence
  overlap_incidence := eventData.overlap_incidence
  parent_time_order := eventData.parent_time_order
  sameLine_sameParticle := eventData.sameLine_sameParticle
  layer_time := eventData.layer_time

/-- Assemble the coordinate-aware projected component certificate; the exact
normalized-label bridge is inherited from the restricted segment carrier. -/
def definition514ProjectedComponentLabeledAssociatedTopologicalReduction
    (cover : Definition514ProjectedCollisionOccurrenceCover
      (epsilon := epsilon) M Hprev ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1))
    (part : Option (Definition514SingleRoot M Hprev))
    (eventData : Definition514ProjectedAssociatedReductionEventData M Hprev
      layerWidth ambientLabels componentLabels trajectory ambientReduction
        part) :
    LabeledAssociatedTopologicalReduction
      (definition514ComponentPart M Hprev part).data epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) layerWidth.1
          (componentLabels part) where
  reduction :=
    definition514ProjectedComponentAssociatedTopologicalReduction M Hprev
      layerWidth ambientLabels componentLabels trajectory ambientReduction
        cover part eventData
  matchesLabels :=
    definition514RestrictLabeledAssociatedSegmentPieceEquiv_matchesLabels M
      Hprev layerWidth ambientLabels componentLabels trajectory ambientReduction
        part

end

end Boltzmann.HardSphere
