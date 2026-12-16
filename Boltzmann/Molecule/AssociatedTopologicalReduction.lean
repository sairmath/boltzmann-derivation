module

public import Boltzmann.Molecule.AssociatedTransport

/-!
# Shifted topological reduction for associated molecule operators

Definition 3.8 numbers a full trajectory's physical layers from `1`, but
Definition 3.22 applies the reduction indicator to a molecule whose lowest
layer may be an arbitrary positive `ellLo`.  Equation (3.10) and Remark 3.24
make the local time convention explicit: the associated dynamics runs for
`(ellHi - ellLo + 1) * tau`, so physical layer `ellLo + j` occupies the local
window `[j*tau,(j+1)*tau]`.

This file records that shifted Definition-3.8 certificate directly.  It has
the same maximal-segment, event, incidence, ordering, and particle-ownership
clauses as `TopologicalReduction`; only the horizon and layer windows are
translated to the local clock of Definition 3.22.  Thus equation (3.8) no
longer needs an arbitrary predicate for molecules starting above layer one.

The carrier-level operation that literally renumbers a `MoleculeData` object
from layers `[ellLo:ellHi]` to `[1:ellHi-ellLo+1]` is not yet constructed.
The source-facing shifted certificate is therefore public, while a future
renumbering theorem will identify it with ordinary `TopologicalReduction` of
the renumbered molecule.  When `ellLo = 1`, the two horizons and every layer
window are already proved equal below.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-! ## Local horizon and layer windows -/

/-- Definition 3.22's closed local trajectory interval. -/
def associatedReductionTimeWindow (data : MoleculeData) (tau : ℝ≥0) :
    Set ℝ≥0 :=
  Set.Icc 0 (associatedTransportTime data tau)

/-- The local-clock window corresponding to one physical molecule layer.

The lower endpoint is `(layer-ellLo)*tau` and the upper endpoint is
`(layer-ellLo+1)*tau`, exactly translating the layer interval by the start
time `(ellLo-1)*tau`. -/
def associatedLayerTimeWindow (data : MoleculeData) (tau : ℝ≥0)
    (layer : AtomLayer data.layers.bounds) : Set ℝ≥0 :=
  Set.Icc
    (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau)
    ((((layer.1 - data.layers.bounds.ellLo : ℕ) + 1 : ℕ) : ℝ≥0) * tau)

/-- If the molecule already starts at physical layer one, its local horizon
is Definition 3.8's ordinary horizon. -/
theorem associatedReductionTimeWindow_eq_reductionTimeWindow_of_ellLo_eq_one
    {data : MoleculeData} {tau : ℝ≥0}
    (hLo : data.layers.bounds.ellLo = 1) :
    associatedReductionTimeWindow data tau = reductionTimeWindow data tau := by
  simp only [associatedReductionTimeWindow, reductionTimeWindow]
  rw [associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one hLo]

/-- If the molecule starts at layer one, every shifted local layer window is
literally Definition 3.8(4)'s window. -/
theorem associatedLayerTimeWindow_eq_layerTimeWindow_of_ellLo_eq_one
    {data : MoleculeData} {tau : ℝ≥0}
    (hLo : data.layers.bounds.ellLo = 1)
    (layer : AtomLayer data.layers.bounds) :
    associatedLayerTimeWindow data tau layer = layerTimeWindow tau layer := by
  have hone : 1 ≤ layer.1 := by
    rw [← hLo]
    exact AtomLayer.lower_le layer
  have hsub : layer.1 - 1 + 1 = layer.1 := Nat.sub_add_cancel hone
  simp only [associatedLayerTimeWindow, layerTimeWindow, hLo]
  rw [hsub]

/-! ## Shifted event correspondence and reduction certificate -/

/-- Definition 3.8(1)-(2)'s atom/event correspondence on Definition 3.22's
local associated-transport horizon. -/
structure AssociatedAtomEventCorrespondence {d N : ℕ}
    (data : MoleculeData) (epsilon : ℝ) (gamma : RawTrajectory d N)
    (tau : ℝ≥0) where
  eventTime : data.incidence.Atom → ℝ≥0
  collisionEquiv : data.incidence.CollisionAtom ≃
    CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)
  overlapEmbedding : data.incidence.OverlapAtom ↪
    OverlapOccurrenceOn epsilon gamma (associatedTransportTime data tau)
  collision_time : ∀ atom : data.incidence.CollisionAtom,
    eventTime atom.1 = (collisionEquiv atom).time
  overlap_time : ∀ atom : data.incidence.OverlapAtom,
    eventTime atom.1 = (overlapEmbedding atom).time

/-- Definition 3.8 translated to Definition 3.22's local time coordinate.

Unlike `TopologicalReduction`, no `ellLo = 1` field is imposed.  Its
replacement is the exact shifted horizon and layer-window convention printed
through equation (3.10) and explained in Remark 3.24. -/
structure AssociatedTopologicalReduction {d N : ℕ} (data : MoleculeData)
    (epsilon : ℝ) (gamma : RawTrajectory d N) (tau : ℝ≥0) where
  dimension_at_least_two : 2 ≤ d
  lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo
  epsilon_pos : 0 < epsilon
  tau_pos : 0 < tau
  moleculeWellFormed : data.WellFormed
  trajectoryAdmissible :
    AdmissibleTrajectoryOn epsilon gamma
      (associatedReductionTimeWindow data tau)
  segmentPieceEquiv : data.incidence.MaximalOvSegment ≃
    MaximalTrajectoryLinearPiece gamma (associatedTransportTime data tau)
  events : AssociatedAtomEventCorrespondence data epsilon gamma tau
  collision_incidence :
    ∀ (atom : data.incidence.CollisionAtom)
      (segment : data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (segmentPieceEquiv segment).1.TouchesCollisionOnSide side
          (events.collisionEquiv atom)
  overlap_incidence :
    ∀ (atom : data.incidence.OverlapAtom)
      (segment : data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (segmentPieceEquiv segment).1.TouchesOverlapOnSide side
          (events.overlapEmbedding atom)
  parent_time_order :
    ∀ {parent child : data.incidence.Atom},
      data.incidence.Parent parent child →
        events.eventTime child < events.eventTime parent
  sameLine_sameParticle :
    ∀ first second : data.incidence.MaximalOvSegment,
      first.BelongToSameLine second →
        (segmentPieceEquiv first).1.particle =
          (segmentPieceEquiv second).1.particle
  layer_time : ∀ atom : data.incidence.Atom,
    events.eventTime atom ∈
      associatedLayerTimeWindow data tau (data.layers.atomLayer atom)

namespace AssociatedTopologicalReduction

/-- The shifted certificate uses the exact associated-transport horizon. -/
theorem segmentPiece_bijective
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau) :
    Function.Bijective reduction.segmentPieceEquiv :=
  reduction.segmentPieceEquiv.bijective

/-- Every represented collision is in the exact local associated horizon. -/
theorem collisionTime_mem_associatedWindow
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom) :
    (reduction.events.collisionEquiv atom).time ∈
      associatedReductionTimeWindow data tau := by
  exact (reduction.events.collisionEquiv atom).time_mem_window

/-- Every represented overlap is in the exact local associated horizon. -/
theorem overlapTime_mem_associatedWindow
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.OverlapAtom) :
    (reduction.events.overlapEmbedding atom).time ∈
      associatedReductionTimeWindow data tau := by
  exact (reduction.events.overlapEmbedding atom).time_mem_window

end AssociatedTopologicalReduction

/-! ## The fixed equation-(3.8) predicate -/

/-- Equation (3.8)'s topological-reduction predicate for the local dynamics
used by Definition 3.22, including molecules whose lowest physical layer is
greater than one. -/
def reducesByAssociatedTopologicalReductionCertificate
    (d : ℕ) (data : MoleculeData) (epsilon : ℝ)
    (tau : PositiveLayerWidth) : TopologicallyReducesToM d data :=
  fun gamma =>
    Nonempty (AssociatedTopologicalReduction data epsilon gamma tau.1)

end

end Boltzmann.Molecule
