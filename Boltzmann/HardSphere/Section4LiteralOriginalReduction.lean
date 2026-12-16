module

public import Boltzmann.HardSphere.Section4OriginalDomainRepresentative

/-!
# Literal Definition-3.8 reduction on the same one-layer original data

The actual one-layer data have ellLo=ellHi=1, so the associated local
horizon is definitionally the ordinary Definition-3.8 horizon. This
fieldwise adapter retains every maximal piece, event, clock, incidence and
physical owner; the layer-window equality is the already proved original
first-layer-one identity. It avoids treating an associated carrier as an
unproved stand-in for the paper's literal TopologicalReduction carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (positive : 0 < query)
  (reduction : AssociatedTopologicalReduction
    (certificate.section4OneLayerIncomingView regular positive).data
    epsilon certificate.trajectory query)

/-- Retain all genuine carriers and clocks while exposing the ordinary
Definition-3.8 structure on the SAME one-layer original trajectory. -/
def section4OneLayerLiteralOriginalReduction :
    TopologicalReduction (certificate.section4OneLayerIncomingView regular positive).data
      epsilon certificate.trajectory query where
  dimension_at_least_two := reduction.dimension_at_least_two
  firstLayer_eq_one := rfl
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  moleculeWellFormed := reduction.moleculeWellFormed
  trajectoryAdmissible := reduction.trajectoryAdmissible
  segmentPieceEquiv := reduction.segmentPieceEquiv
  events := {
    eventTime := reduction.events.eventTime
    collisionEquiv := reduction.events.collisionEquiv
    overlapEmbedding := reduction.events.overlapEmbedding
    collision_time := reduction.events.collision_time
    overlap_time := reduction.events.overlap_time }
  collision_incidence := reduction.collision_incidence
  overlap_incidence := reduction.overlap_incidence
  parent_time_order := reduction.parent_time_order
  sameLine_sameParticle := reduction.sameLine_sameParticle
  layer_time := by
    intro atom
    rw [← associatedLayerTimeWindow_eq_layerTimeWindow_of_ellLo_eq_one (by rfl)]
    exact reduction.layer_time atom

/-- The adapter preserves each represented actual physical particle
literally, so the previously proved original particle labels still apply. -/
theorem section4OneLayerLiteralOriginalReduction_particle
    (segment : (certificate.section4OneLayerIncomingView regular positive).data.incidence.MaximalOvSegment) :
    ((certificate.section4OneLayerLiteralOriginalReduction regular positive reduction).segmentPieceEquiv
        segment).1.particle =
      (reduction.segmentPieceEquiv segment).1.particle := rfl

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate


