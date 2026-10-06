module

public import Boltzmann.HardSphere.Definition514AssociatedForwardStructuralLaws

/-!
# Complete forward associated reduction on Definition 5.14 components

The exact event correspondence from C582 and the exact segment--piece carrier
from C583 are combined here.  Collision and overlap side incidence are
transported from an ambient label-compatible associated reduction, after
which C584's assembly interface supplies the complete local certificate.

The construction applies to general exact Definition-5.7 F-molecules,
retains O-atoms, and uses the shifted associated horizon at arbitrary positive
physical layers.  It makes no ordinary-reduction or operator-factorization
claim.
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

/-! ## Side-incidence transport -/

/-- Ambient participation of a projected particle reflects to the projected
trajectory whenever the local collision at the same time is supplied.  The
proof uses exact discontinuity carriers and does not infer a termwise fact
from an event-count identity. -/
theorem definition514AmbientParticleParticipates_implies_projected_of_collision
    (part : Option (Definition514SingleRoot M Hprev))
    (terminal : ℝ≥0)
    (particle : Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (hambient : ParticleParticipatesInCollisionAt epsilon trajectory terminal
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part) particle))
    (hcollision : CollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) terminal) :
    ParticleParticipatesInCollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) terminal particle := by
  rcases hambient with ⟨other, omega, hambientPair⟩
  have hlocalDiscontinuous : VelocityDiscontinuousAt
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) particle terminal :=
    (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
      ambientLabels part (componentLabels part) trajectory particle
        terminal).mpr hambientPair.discontinuities.first
  rcases hcollision with ⟨first, second, nu, hlocalPair⟩
  rcases (hlocalPair.discontinuities.only particle).mp hlocalDiscontinuous with
    hfirst | hsecond
  · rw [hfirst]
    exact hlocalPair.firstParticleCollisionAt
  · rw [hsecond]
    exact hlocalPair.secondParticleCollisionAt

/-- Collision side incidence restricts from the exact ambient source atom and
source maximal segment to the projected component occurrence. -/
theorem definition514AssociatedForward_collision_incidence
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom)
    (segment :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (side : Side)
    (hincidence : segment.IncidentAtOnSide atom.1 side) :
    (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory ambientReduction part
        segment).1.TouchesCollisionOnSide side
      (definition514AssociatedForwardCollisionEquiv M Hprev layerWidth
        ambientLabels componentLabels trajectory ambientReduction part atom) := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceSegment := restriction.cSkeletonEdgeEquivSelectedSource segment
  let sourceAtom := restriction.cAtomEquivSelectedSource atom
  let localPiece :=
    definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part segment
  let localEvent := definition514AssociatedForwardCollisionEquiv M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction part
      atom
  have hsourceIncidence :
      sourceSegment.1.IncidentAtOnSide sourceAtom.1.1 side :=
    (restriction.cSkeletonEdgeIncidentAtOnSide_iff segment atom side).mpr
      hincidence
  have hsource := ambientReduction.reduction.collision_incidence sourceAtom.1
    sourceSegment.1 side hsourceIncidence
  constructor
  · cases side <;>
      simpa [TrajectoryLinearPiece.ApproachesTimeFromSide, restriction,
        sourceSegment, sourceAtom, localPiece, localEvent,
        definition514RestrictLabeledAssociatedSegmentPieceEquiv_times,
        definition514AssociatedForwardCollisionEquiv_time] using hsource.1
  · have hambientParticipates : ParticleParticipatesInCollisionAt epsilon
        trajectory localEvent.time
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          (componentLabels part) localPiece.1.particle) := by
      simpa only [restriction, sourceSegment, sourceAtom, localPiece, localEvent,
        definition514RestrictLabeledAssociatedSegmentPieceEquiv_particle,
        definition514AssociatedForwardCollisionEquiv_time] using hsource.2
    exact
      definition514AmbientParticleParticipates_implies_projected_of_collision
        M Hprev ambientLabels componentLabels trajectory part localEvent.time
          localPiece.1.particle hambientParticipates localEvent.collisionAt

/-- Overlap side incidence restricts with the complete unordered particle
pair.  Pair membership is reflected through the injective component particle
embedding after the exact `Sym2.map` identity. -/
theorem definition514AssociatedForward_overlap_incidence
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom)
    (segment :
      (definition514ComponentPart M Hprev part).data.incidence.MaximalOvSegment)
    (side : Side)
    (hincidence : segment.IncidentAtOnSide atom.1 side) :
    (definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev
      layerWidth ambientLabels componentLabels trajectory ambientReduction part
        segment).1.TouchesOverlapOnSide side
      (definition514AssociatedForwardOverlapEmbedding M Hprev layerWidth
        ambientLabels componentLabels trajectory ambientReduction part atom) := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceSegment := restriction.cSkeletonEdgeEquivSelectedSource segment
  let sourceAtom := restriction.oAtomEquivSelectedSource atom
  let localPiece :=
    definition514RestrictLabeledAssociatedSegmentPieceEquiv M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part segment
  let localEvent := definition514AssociatedForwardOverlapEvent M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction part
      atom
  have hsourceIncidence :=
    definition514ActualComponentRestriction_oSegment_incident_source M Hprev
      part segment atom side hincidence
  have hsource := ambientReduction.reduction.overlap_incidence sourceAtom.1
    sourceSegment.1 side hsourceIncidence
  change localPiece.1.TouchesOverlapOnSide side localEvent
  constructor
  · cases side <;>
      simpa [TrajectoryLinearPiece.ApproachesTimeFromSide, restriction,
        sourceSegment, sourceAtom, localPiece, localEvent,
        definition514RestrictLabeledAssociatedSegmentPieceEquiv_times,
        definition514AssociatedForwardOverlapEvent_time,
        definition514AssociatedForwardEventTime_overlap] using hsource.1
  · let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
      part (componentLabels part)
    have hambientMember : embedding localPiece.1.particle ∈
        (ambientReduction.reduction.events.overlapEmbedding sourceAtom.1).pair := by
      simpa only [embedding, restriction, sourceSegment, sourceAtom, localPiece,
        definition514RestrictLabeledAssociatedSegmentPieceEquiv_particle] using
          hsource.2
    have hmapped : embedding localPiece.1.particle ∈
        Sym2.map embedding localEvent.pair := by
      rw [definition514AssociatedForwardOverlapEvent_pair_map]
      exact hambientMember
    rcases Sym2.mem_map.mp hmapped with ⟨particle, hparticle, heq⟩
    have hlocal : particle = localPiece.1.particle :=
      embedding.injective heq
    simpa only [hlocal] using hparticle

/-! ## Event-data and full certificate assembly -/

/-- All event-facing fields required by C584's forward assembly interface. -/
def definition514AssociatedForwardReductionEventData
    (part : Option (Definition514SingleRoot M Hprev)) :
    Definition514ProjectedAssociatedReductionEventData M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part where
  events := definition514AssociatedForwardAtomEventCorrespondence M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction part
  collision_incidence := by
    intro atom segment side hincidence
    exact definition514AssociatedForward_collision_incidence M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part atom
        segment side hincidence
  overlap_incidence := by
    intro atom segment side hincidence
    exact definition514AssociatedForward_overlap_incidence M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part atom
        segment side hincidence
  parent_time_order := by
    intro parent child hparent
    exact definition514AssociatedForwardEventTime_parent_order M Hprev
      layerWidth ambientLabels trajectory ambientReduction part hparent
  sameLine_sameParticle := by
    intro first second hsame
    exact definition514AssociatedForward_sameLine_sameParticle M Hprev
      layerWidth ambientLabels componentLabels trajectory ambientReduction part
        first second hsame
  layer_time := by
    intro atom
    exact definition514AssociatedForwardEventTime_layer M Hprev layerWidth
      ambientLabels trajectory ambientReduction part atom

/-- Complete label-compatible associated reduction on one literal
Definition-5.14 component, derived from the ambient certificate alone. -/
def definition514RestrictLabeledAssociatedReductionToComponent
    (part : Option (Definition514SingleRoot M Hprev)) :
    LabeledAssociatedTopologicalReduction
      (definition514ComponentPart M Hprev part).data epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) layerWidth.1
          (componentLabels part) :=
  definition514ProjectedComponentLabeledAssociatedTopologicalReduction M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction
      (definition514ProjectedCollisionOccurrenceCover_of_ambientAssociated
        M Hprev layerWidth ambientLabels componentLabels trajectory
          ambientReduction)
      part
      (definition514AssociatedForwardReductionEventData M Hprev layerWidth
        ambientLabels componentLabels trajectory ambientReduction part)

/-- Uniform forward support implication for every canonical Definition-5.14
part, with the projected trajectory and independently supplied normalized
component chart kept literally in the conclusion. -/
theorem definition514LabeledAssociatedSupport_components_of_ambient
    (hambient : reducesByLabeledAssociatedTopologicalReductionCertificate d
      M.1.data epsilon layerWidth ambientLabels trajectory) :
    ∀ part : Option (Definition514SingleRoot M Hprev),
      reducesByLabeledAssociatedTopologicalReductionCertificate d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth
        (componentLabels part)
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) := by
  rcases hambient with ⟨reduction⟩
  intro part
  exact ⟨definition514RestrictLabeledAssociatedReductionToComponent M Hprev
    layerWidth ambientLabels componentLabels trajectory reduction part⟩

end

end Boltzmann.HardSphere
