module

public import Boltzmann.Molecule.AssociatedPrescribedRelayer
public import Boltzmann.Molecule.Clusters

/-!
# Complete prescribed geometry with the author-corrected positive band

The existing geometric certificate now uses exactly (ell-1)*tau < t <=
ell*tau, including the unfinished first layer. Its event maps, maximal
pieces, side incidence, particle ownership and closed event windows are
unchanged. The historical `Completed` API is retained to reuse these
constructions; it no longer extends a different printed-band convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The corrected positive band. The historical API name is retained. -/
abbrev InCompletedPrescribedLayerBand (ell : ℕ) (tau terminal : ℝ≥0) : Prop :=
  InPrescribedPositiveLayerBand ell tau terminal

/-- The complete prescribed geometry with the partial first layer allowed.
Events, maximal pieces, side incidence, ownership and clocks are unchanged. -/
structure CompletedPrescribedTopologicalReduction {d N : ℕ} (data : MoleculeData)
    (epsilon : ℝ) (gamma : RawTrajectory d N) (tau terminal : ℝ≥0) where
  dimension_at_least_two : 2 ≤ d
  firstLayer_eq_one : data.layers.bounds.ellLo = 1
  epsilon_pos : 0 < epsilon
  tau_pos : 0 < tau
  terminal_in_band : InCompletedPrescribedLayerBand data.layers.bounds.ellHi tau terminal
  moleculeWellFormed : data.WellFormed
  trajectoryAdmissible :
    AdmissibleTrajectoryOn epsilon gamma (prescribedReductionTimeWindow terminal)
  segmentPieceEquiv : data.incidence.MaximalOvSegment ≃
    MaximalTrajectoryLinearPiece gamma terminal
  events : PrescribedAtomEventCorrespondence data epsilon gamma terminal
  collision_incidence :
    ∀ (atom : data.incidence.CollisionAtom)
      (segment : data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (segmentPieceEquiv segment).1.TouchesCollisionOnSide side (events.collisionEquiv atom)
  overlap_incidence :
    ∀ (atom : data.incidence.OverlapAtom)
      (segment : data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (segmentPieceEquiv segment).1.TouchesOverlapOnSide side (events.overlapEmbedding atom)
  parent_time_order :
    ∀ {parent child : data.incidence.Atom}, data.incidence.Parent parent child →
      events.eventTime child < events.eventTime parent
  sameLine_sameParticle :
    ∀ first second : data.incidence.MaximalOvSegment, first.BelongToSameLine second →
      (segmentPieceEquiv first).1.particle = (segmentPieceEquiv second).1.particle
  layer_time : ∀ atom : data.incidence.Atom,
    events.eventTime atom ∈
      prescribedLayerTimeWindow data tau terminal (data.layers.atomLayer atom)

/-- Every corrected positive reduction is retained with identical maps. -/
def PrescribedTopologicalReduction.toCompleted {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (r : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal where
  dimension_at_least_two := r.dimension_at_least_two
  firstLayer_eq_one := r.firstLayer_eq_one
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  terminal_in_band := r.positive_band
  moleculeWellFormed := r.moleculeWellFormed
  trajectoryAdmissible := r.trajectoryAdmissible
  segmentPieceEquiv := r.segmentPieceEquiv
  events := r.events
  collision_incidence := r.collision_incidence
  overlap_incidence := r.overlap_incidence
  parent_time_order := r.parent_time_order
  sameLine_sameParticle := r.sameLine_sameParticle
  layer_time := r.layer_time

/-- The former completion is now genuine prescribed geometry under the
same author-corrected band. Every map and every geometric field is retained. -/
def CompletedPrescribedTopologicalReduction.toPrescribed {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (r : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal) :
    PrescribedTopologicalReduction data epsilon gamma tau terminal where
  dimension_at_least_two := r.dimension_at_least_two
  firstLayer_eq_one := r.firstLayer_eq_one
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  terminal_in_band := Or.inr r.terminal_in_band
  moleculeWellFormed := r.moleculeWellFormed
  trajectoryAdmissible := r.trajectoryAdmissible
  segmentPieceEquiv := r.segmentPieceEquiv
  events := r.events
  collision_incidence := r.collision_incidence
  overlap_incidence := r.overlap_incidence
  parent_time_order := r.parent_time_order
  sameLine_sameParticle := r.sameLine_sameParticle
  layer_time := r.layer_time

/-- Passing through the historical completed API changes no prescribed data. -/
theorem PrescribedTopologicalReduction.toCompleted_toPrescribed
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (r : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    r.toCompleted.toPrescribed = r := rfl

/-- Passing back to the completed API changes no geometric data. -/
theorem CompletedPrescribedTopologicalReduction.toPrescribed_toCompleted
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (r : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal) :
    r.toPrescribed.toCompleted = r := rfl

/-- Relayer a genuine associated reduction using the original physical
clock and all its geometric maps, with only the horizon equality cast. -/
def AssociatedTopologicalReduction.toCompletedPrescribedWithLayers
    {d N : ℕ} {source : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {auxiliary : ℝ≥0}
    (r : AssociatedTopologicalReduction source epsilon gamma auxiliary)
    (layers : LayerData source.incidence) (links : InitialLinkData source.incidence)
    (tau terminal : ℝ≥0) (firstLayer : layers.bounds.ellLo = 1)
    (widthPositive : 0 < tau)
    (horizon : associatedTransportTime source auxiliary = terminal)
    (wellFormed : (⟨source.incidence, layers, links⟩ : MoleculeData).WellFormed)
    (band : InCompletedPrescribedLayerBand layers.bounds.ellHi tau terminal)
    (layerTimes : ∀ atom : source.incidence.Atom,
      r.events.eventTime atom ∈ prescribedLayerTimeWindow
        ⟨source.incidence, layers, links⟩ tau terminal (layers.atomLayer atom)) :
    CompletedPrescribedTopologicalReduction ⟨source.incidence, layers, links⟩
      epsilon gamma tau terminal := by
  subst terminal
  exact
    { dimension_at_least_two := r.dimension_at_least_two
      firstLayer_eq_one := firstLayer
      epsilon_pos := r.epsilon_pos
      tau_pos := widthPositive
      terminal_in_band := band
      moleculeWellFormed := wellFormed
      trajectoryAdmissible := r.trajectoryAdmissible
      segmentPieceEquiv := r.segmentPieceEquiv
      events :=
        { eventTime := r.events.eventTime
          collisionEquiv := r.events.collisionEquiv
          overlapEmbedding := r.events.overlapEmbedding
          collision_time := r.events.collision_time
          overlap_time := r.events.overlap_time }
      collision_incidence := r.collision_incidence
      overlap_incidence := r.overlap_incidence
      parent_time_order := r.parent_time_order
      sameLine_sameParticle := r.sameLine_sameParticle
      layer_time := layerTimes }

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {source : MoleculeData} {epsilon : ℝ}
    {trajectory : RawTrajectory d N} {auxiliary : ℝ≥0}
    (reduction : AssociatedTopologicalReduction source epsilon trajectory auxiliary)
    (layers : LayerData source.incidence) (links : InitialLinkData source.incidence)
    (tau terminal : ℝ≥0) (firstLayer : layers.bounds.ellLo = 1)
    (widthPositive : 0 < tau)
    (horizon : associatedTransportTime source auxiliary = terminal)
    (wellFormed : (⟨source.incidence, layers, links⟩ : MoleculeData).WellFormed)
    (band : InCompletedPrescribedLayerBand layers.bounds.ellHi tau terminal)
    (layerTimes : ∀ atom : source.incidence.Atom,
      reduction.events.eventTime atom ∈
        prescribedLayerTimeWindow ⟨source.incidence, layers, links⟩ tau terminal
          (layers.atomLayer atom))

include reduction firstLayer widthPositive horizon wellFormed band layerTimes

/-- The relayer keeps the actual event clock at every original atom. -/
theorem toCompletedPrescribedWithLayers_eventTime (atom : source.incidence.Atom) :
    (reduction.toCompletedPrescribedWithLayers layers links tau terminal firstLayer widthPositive
      horizon wellFormed band layerTimes).events.eventTime atom =
        reduction.events.eventTime atom := by
  subst terminal
  rfl

/-- The WHOLE maximal-piece equivalence is the original one followed
only by the explicit equality cast of the common horizon. In particular
no piece, particle or global time-set representation is chosen anew. -/
theorem toCompletedPrescribedWithLayers_segmentPieceEquiv :
    (reduction.toCompletedPrescribedWithLayers layers links tau terminal firstLayer widthPositive
      horizon wellFormed band layerTimes).segmentPieceEquiv =
        reduction.segmentPieceEquiv.trans
          (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece trajectory) horizon)) := by
  subst terminal
  rfl


end AssociatedTopologicalReduction

/-- The C-only candidate under the completed prefix convention. -/
structure CompletedPrescribedCMoleculeReductionCandidate {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (tau terminal : ℝ≥0) where
  data : MoleculeData
  isCMolecule : data.IsCMolecule
  reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal

/-- All physical lines, including untouched lines, retain their actual
maximal-piece particle owner. -/
structure CompletedPrescribedCandidateLineRealization
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    (labels : NormalizedLineLabeling ambient.incidence)
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal) where
  lineEquiv : candidate.data.incidence.Line ≃ ambient.incidence.Line
  particleLabel_map : ∀ segment : candidate.data.incidence.MaximalOvSegment,
    (candidate.reduction.segmentPieceEquiv segment).1.particle =
      labels (lineEquiv (candidate.data.incidence.lineOfEdge
        (candidate.data.incidence.orientedCSkeletonEdge
          candidate.reduction.moleculeWellFormed.linePathWellFormed segment).firstEdge))

end
end Boltzmann.Molecule
