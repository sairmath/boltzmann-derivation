module

public import Boltzmann.HardSphere.FreeFlight
public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.OvSegment

/-!
# Topological reduction of admissible trajectories

This file formalizes the source-facing certificate in paper Definition 3.8.
For a fixed closed horizon `[0, ell * tau]`, it relates the represented
maximal ov-segments of a well-formed `MoleculeData` to the global maximal
linear pieces whose closures meet that horizon.  Keeping the global pieces is
essential at the terminal endpoint: an outgoing piece after a collision at
`ell * tau` has no point in the closed window, but its closure still meets the
event time.  The certificate records exactly the
four requirements printed in the definition:

* a bijection between maximal ov-segments and maximal linear pieces;
* C-atoms correspond bijectively to collisions, whereas O-atoms correspond
  only injectively to overlaps;
* intersecting segments meet the event represented by their common atom;
* parent order, particle-line ownership, and the closed layer time interval
  are preserved.

The paper does not define a maximal linear piece as a separate set-theoretic
object.  We do so below: it is a nonempty order-connected global time set on
which one labeled particle obeys the exact free-flight formula, maximal under
same-particle inclusion among all such sets, and with closure meeting the
closed horizon.  Thus the reduction cannot use an arbitrary chosen affine
subpiece or discard a terminal outgoing germ.

`RawTrajectory` is currently a function on all nonnegative times.  To avoid
strengthening Definition 3.8, this file introduces `AdmissibleTrajectoryOn`,
which localizes the regularity clauses of Definition 3.7 to the closed
reduction window.  Collision and overlap predicates intentionally retain the
global one-sided germs supplied by `RawTrajectory`, so events at the terminal
endpoint still have their outgoing data.  A globally admissible free-flight
trajectory restricts to this local predicate, but the source-facing reduction
certificate requires only the local one.

Remark 3.9 is respected at the type boundary: the O-atom map is an embedding,
not an equivalence, and no overlap-surjectivity field is present.  The
remark's existence and uniqueness theorem for the C-molecule reduction is a
later construction theorem, not part of the definition packaged here.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-! ## Closed reduction and layer windows -/

/-- The terminal time `ell * tau` in Definition 3.8, where `ell` is the
highest physical layer of the molecule. -/
def reductionHorizon (data : MoleculeData) (tau : ℝ≥0) : ℝ≥0 :=
  (data.layers.bounds.ellHi : ℝ≥0) * tau

/-- The literal closed trajectory window `[0, ell * tau]`. -/
def reductionTimeWindow (data : MoleculeData) (tau : ℝ≥0) : Set ℝ≥0 :=
  Set.Icc 0 (reductionHorizon data tau)

/-- Definition 3.8(4)'s closed event interval
`[(layer - 1) * tau, layer * tau]`.

Natural-number subtraction is the paper's physical layer predecessor.  No
half-open tie-breaking convention is introduced.
-/
def layerTimeWindow {bounds : LayerBounds} (tau : ℝ≥0)
    (layer : AtomLayer bounds) : Set ℝ≥0 :=
  Set.Icc (((layer.1 - 1 : ℕ) : ℝ≥0) * tau) ((layer.1 : ℝ≥0) * tau)

/-! ## Admissibility restricted to the paper's time window -/

/-- Piecewise free-flight motion of one particle on a specified time set.

Only break times inside `times` are required to be discrete, and only open
intervals with both endpoints in `times` are tested.  For Definition 3.8 the
set is the order-connected interval `[0, ell * tau]`.  The velocity is
constant and is also the slope of the position path, as required for the
physical linear pieces represented by molecule edges.
-/
def PiecewiseAffineParticleOn {d N : ℕ} (gamma : RawTrajectory d N)
    (particle : Fin N) (times : Set ℝ≥0) : Prop :=
  ∃ breakTimes : Set ℝ≥0, IsDiscrete (breakTimes ∩ times) ∧
    ∀ a b : ℝ≥0, a ∈ times → b ∈ times → a < b →
      Disjoint (Set.Ioo a b) breakTimes →
        ParticleFreeFlightOn gamma particle (Set.Ioo a b)

/-- Paper Definition 3.7 localized to a specified time set.

Continuity is relative to the set, and left continuity is relative to its
past part.  The collision-time clauses use the existing path-level velocity
discontinuity and collision predicates, intersected with `times`; this keeps
endpoint collisions observable under the paper's incoming-value/right-limit
convention without requiring admissibility beyond the chosen window.
-/
structure AdmissibleTrajectoryOn {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (times : Set ℝ≥0) : Prop where
  piecewiseAffine : ∀ particle,
    PiecewiseAffineParticleOn gamma particle times
  positionContinuous : ∀ particle,
    ContinuousOn (trajectoryPosition gamma particle) times
  velocityLeftContinuous : ∀ particle time, time ∈ times →
    ContinuousWithinAt (trajectoryVelocity gamma particle)
      (times ∩ Set.Iic time) time
  discontinuityTimesDiscrete :
    IsDiscrete (velocityDiscontinuityTimes gamma ∩ times)
  collisionLaw : ∀ {time}, time ∈ times →
    time ∈ velocityDiscontinuityTimes gamma → CollisionAt epsilon gamma time

/-- On the selected time set, the collision occurrences are exactly the
velocity-discontinuity times, as in Definition 3.7(1)-(2). -/
theorem AdmissibleTrajectoryOn.collisionTimes_inter_eq
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {times : Set ℝ≥0} (admissible : AdmissibleTrajectoryOn epsilon gamma times) :
    collisionTimes epsilon gamma ∩ times =
      velocityDiscontinuityTimes gamma ∩ times := by
  apply Set.Subset.antisymm
  · rintro time ⟨hcollision, htime⟩
    exact ⟨collisionTimes_subset_velocityDiscontinuityTimes hcollision, htime⟩
  · rintro time ⟨hdiscontinuous, htime⟩
    exact ⟨admissible.collisionLaw htime hdiscontinuous, htime⟩

/-- Collision occurrences remain discrete after restricting admissibility to
the selected time set. -/
theorem AdmissibleTrajectoryOn.collisionTimes_inter_discrete
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {times : Set ℝ≥0} (admissible : AdmissibleTrajectoryOn epsilon gamma times) :
    IsDiscrete (collisionTimes epsilon gamma ∩ times) := by
  rw [admissible.collisionTimes_inter_eq]
  exact admissible.discontinuityTimesDiscrete

/-- A globally admissible trajectory satisfying the exact free-flight law
restricts to the local admissibility predicate on any time set.  This is a
convenience adapter, not a prerequisite of the source-facing
topological-reduction structure. -/
theorem admissibleTrajectoryOn_of_admissibleTrajectory
    {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} (admissible : AdmissibleTrajectory epsilon gamma)
    (freeFlight : FreeFlightTrajectory epsilon gamma)
    (times : Set ℝ≥0) : AdmissibleTrajectoryOn epsilon gamma times where
  piecewiseAffine particle := by
    refine ⟨particleCollisionTimes epsilon gamma particle, ?_, ?_⟩
    · exact (admissible.collisionTimesDiscrete.mono
        (particleCollisionTimes_subset_collisionTimes particle)).mono
          Set.inter_subset_left
    · intro a b _ _ hab hdisjoint
      exact freeFlight particle ⟨hab, hdisjoint⟩
  positionContinuous particle :=
    (admissible.positionContinuous particle).continuousOn
  velocityLeftContinuous particle time _ :=
    (admissible.velocityLeftContinuous particle time).mono Set.inter_subset_right
  discontinuityTimesDiscrete :=
    admissible.discontinuityTimesDiscrete.mono Set.inter_subset_left
  collisionLaw _ hdiscontinuous := admissible.collisionLaw hdiscontinuous

/-- Restriction of global admissibility to Definition 3.8's closed reduction
window. -/
theorem admissibleTrajectoryOn_reductionWindow_of_admissibleTrajectory
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (freeFlight : FreeFlightTrajectory epsilon gamma) :
    AdmissibleTrajectoryOn epsilon gamma (reductionTimeWindow data tau) :=
  admissibleTrajectoryOn_of_admissibleTrajectory admissible freeFlight _

/-! ## Exact maximal linear pieces -/

/-- One exact free-flight piece of one labeled particle trajectory relevant
to a closed reduction horizon.

The time carrier is global on nonnegative time but its closure must meet the
closed reduction window. This boundary-germ convention is essential: if a
collision occurs exactly at the terminal time, the incoming pieces contain
that time while the outgoing pieces start immediately afterward and meet the
window only through their closure. Restricting every carrier to the window
would silently discard those outgoing maximal pieces.

The carrier may be open, closed, or half-open at either endpoint, matching
the paper's left-continuous velocity convention. -/
structure TrajectoryLinearPiece {d N : ℕ} (gamma : RawTrajectory d N)
    (horizon : ℝ≥0) where
  particle : Fin N
  times : Set ℝ≥0
  nonempty : times.Nonempty
  ordConnected : times.OrdConnected
  closureMeetsHorizon : (closure times ∩ Set.Icc 0 horizon).Nonempty
  freeFlight : ParticleFreeFlightOn gamma particle times

namespace TrajectoryLinearPiece

/-- Inclusion of trajectory pieces is inclusion on the same labeled
particle. -/
def ContainedIn {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece larger : TrajectoryLinearPiece gamma horizon) : Prop :=
  piece.particle = larger.particle ∧ piece.times ⊆ larger.times

/-- Strict same-particle inclusion of linear pieces. -/
def ProperlyContainedIn {d N : ℕ} {gamma : RawTrajectory d N}
    {horizon : ℝ≥0} (piece larger : TrajectoryLinearPiece gamma horizon) : Prop :=
  piece.ContainedIn larger ∧ piece.times ≠ larger.times

/-- A maximal linear piece is not a proper free-flight subpiece of any other
order-connected global free-flight piece of the same particle whose closure
meets the horizon.  Any extension of a relevant piece remains relevant, so
this is genuine global maximality rather than maximality after truncation. -/
def IsMaximal {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) : Prop :=
  ¬ ∃ larger : TrajectoryLinearPiece gamma horizon,
      piece.ProperlyContainedIn larger

/-- Maximality in the useful source-facing inclusion form. -/
theorem isMaximal_iff {d N : ℕ} {gamma : RawTrajectory d N}
    {horizon : ℝ≥0} (piece : TrajectoryLinearPiece gamma horizon) :
    piece.IsMaximal ↔
      ∀ larger : TrajectoryLinearPiece gamma horizon,
        piece.ContainedIn larger → larger.times ⊆ piece.times := by
  constructor
  · intro hmax larger hcontained
    by_contra hsubset
    have hne : piece.times ≠ larger.times := by
      intro heq
      apply hsubset
      rw [heq]
    exact hmax ⟨larger, hcontained, hne⟩
  · intro hsubset
    rintro ⟨larger, hcontained, hne⟩
    apply hne
    exact Set.Subset.antisymm hcontained.2 (hsubset larger hcontained)

end TrajectoryLinearPiece

/-- A represented global maximal linear piece whose closure meets a fixed
closed horizon. -/
abbrev MaximalTrajectoryLinearPiece {d N : ℕ}
    (gamma : RawTrajectory d N) (horizon : ℝ≥0) :=
  {piece : TrajectoryLinearPiece gamma horizon // piece.IsMaximal}

/-! ## Collision and overlap occurrences in the window -/

/-- A collision occurrence is its time in the reduction window.  For an
admissible trajectory the colliding unordered pair at such a time is unique,
so using the time avoids duplicating one physical collision by the two
ordered pair witnesses in `CollisionAtPair.swap`. -/
abbrev CollisionOccurrenceOn {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (horizon : ℝ≥0) :=
  {time : ℝ≥0 // time ∈ Set.Icc 0 horizon ∧ CollisionAt epsilon gamma time}

/-- An overlap for one unordered particle pair at one time.  The unordered
pair is retained because several distinct particle pairs can overlap at the
same time. -/
def OverlapAtUnorderedPair {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (time : ℝ≥0)
    (pair : Sym2 (Fin N)) : Prop :=
  ∃ (i j : Fin N) (omega : Boltzmann.Velocity d),
    pair = Sym2.mk i j ∧ OverlapAtPair epsilon gamma time i j omega

/-- An actual overlap occurrence, distinguished by time and unordered
particle pair, in the reduction window. -/
abbrev OverlapOccurrenceOn {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (horizon : ℝ≥0) :=
  {event : ℝ≥0 × Sym2 (Fin N) //
    event.1 ∈ Set.Icc 0 horizon ∧
      OverlapAtUnorderedPair epsilon gamma event.1 event.2}

namespace CollisionOccurrenceOn

/-- The time coordinate of a collision occurrence. -/
def time {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {horizon : ℝ≥0}
    (event : CollisionOccurrenceOn epsilon gamma horizon) : ℝ≥0 :=
  event.1

@[simp] theorem time_mem_window {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (event : CollisionOccurrenceOn epsilon gamma horizon) :
    event.time ∈ Set.Icc 0 horizon :=
  event.2.1

@[simp] theorem collisionAt {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (event : CollisionOccurrenceOn epsilon gamma horizon) :
    CollisionAt epsilon gamma event.time :=
  event.2.2

end CollisionOccurrenceOn

namespace OverlapOccurrenceOn

/-- The time coordinate of an overlap occurrence. -/
def time {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {horizon : ℝ≥0}
    (event : OverlapOccurrenceOn epsilon gamma horizon) : ℝ≥0 :=
  event.1.1

/-- The unordered particle pair of an overlap occurrence. -/
def pair {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {horizon : ℝ≥0}
    (event : OverlapOccurrenceOn epsilon gamma horizon) : Sym2 (Fin N) :=
  event.1.2

@[simp] theorem time_mem_window {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (event : OverlapOccurrenceOn epsilon gamma horizon) :
    event.time ∈ Set.Icc 0 horizon :=
  event.2.1

@[simp] theorem overlapAtUnorderedPair {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (event : OverlapOccurrenceOn epsilon gamma horizon) :
    OverlapAtUnorderedPair epsilon gamma event.time event.pair :=
  event.2.2

end OverlapOccurrenceOn

/-- A particle label participates in the collision at `time`. -/
def ParticleParticipatesInCollisionAt {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (time : ℝ≥0) (particle : Fin N) : Prop :=
  ∃ (other : Fin N) (omega : Boltzmann.Velocity d),
    CollisionAtPair epsilon gamma time particle other omega

/-- A global linear piece approaches an event from the temporal side encoded
by a molecular incidence.

Bottom incidences are pre-collisional and therefore approach through times
strictly below the event.  At the initial time there is no negative-time
trajectory, so the incoming piece is instead identified by containing the
left-continuous value at time zero.  Top incidences are post-collisional and
approach through times strictly above the event.  The strict inequalities
prevent the incoming value at a jump from also serving as its outgoing germ.
-/
def TrajectoryLinearPiece.ApproachesTimeFromSide {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) (side : Side)
    (time : ℝ≥0) : Prop :=
  match side with
  | .bottom =>
      time ∈ closure (piece.times ∩ Set.Iio time) ∨
        (time = 0 ∧ time ∈ piece.times)
  | .top => time ∈ closure (piece.times ∩ Set.Ioi time)

/-- A side approach in particular puts the event in the closure of the full
piece carrier. -/
theorem TrajectoryLinearPiece.ApproachesTimeFromSide.mem_closure
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    {piece : TrajectoryLinearPiece gamma horizon} {side : Side}
    {time : ℝ≥0} (h : piece.ApproachesTimeFromSide side time) :
    time ∈ closure piece.times := by
  cases side with
  | bottom =>
      rcases h with hPast | ⟨_, hmem⟩
      · exact (closure_mono Set.inter_subset_left) hPast
      · exact subset_closure hmem
  | top =>
      exact (closure_mono Set.inter_subset_left) h

/-- A linear piece reaches a collision from a specified temporal side and
belongs to one of the two colliding particle trajectories. -/
def TrajectoryLinearPiece.TouchesCollisionOnSide {d N : ℕ}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) (side : Side)
    (event : CollisionOccurrenceOn epsilon gamma horizon) : Prop :=
  piece.ApproachesTimeFromSide side event.time ∧
    ParticleParticipatesInCollisionAt epsilon gamma event.time piece.particle

/-- A linear piece reaches an overlap from a specified temporal side and its
particle belongs to the overlap's unordered pair. -/
def TrajectoryLinearPiece.TouchesOverlapOnSide {d N : ℕ}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) (side : Side)
    (event : OverlapOccurrenceOn epsilon gamma horizon) : Prop :=
  piece.ApproachesTimeFromSide side event.time ∧ piece.particle ∈ event.pair

/-- A linear piece reaches a specified collision occurrence and belongs to
one of its two physical particle trajectories.  Closure at the event time is
intentional because a maximal piece can be half-open under the incoming-value
convention. -/
def TrajectoryLinearPiece.TouchesCollision {d N : ℕ}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon)
    (event : CollisionOccurrenceOn epsilon gamma horizon) : Prop :=
  event.time ∈ closure piece.times ∧
    ParticleParticipatesInCollisionAt epsilon gamma event.time piece.particle

/-- A linear piece reaches a specified overlap occurrence and its particle
belongs to that occurrence's unordered pair. -/
def TrajectoryLinearPiece.TouchesOverlap {d N : ℕ}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon)
    (event : OverlapOccurrenceOn epsilon gamma horizon) : Prop :=
  event.time ∈ closure piece.times ∧ piece.particle ∈ event.pair

/-- Forgetting the temporal side of a collision touch recovers the unoriented
closure formulation. -/
theorem TrajectoryLinearPiece.TouchesCollisionOnSide.touchesCollision
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    {piece : TrajectoryLinearPiece gamma horizon} {side : Side}
    {event : CollisionOccurrenceOn epsilon gamma horizon}
    (h : piece.TouchesCollisionOnSide side event) :
    piece.TouchesCollision event :=
  ⟨h.1.mem_closure, h.2⟩

/-- Forgetting the temporal side of an overlap touch recovers the unoriented
closure formulation. -/
theorem TrajectoryLinearPiece.TouchesOverlapOnSide.touchesOverlap
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    {piece : TrajectoryLinearPiece gamma horizon} {side : Side}
    {event : OverlapOccurrenceOn epsilon gamma horizon}
    (h : piece.TouchesOverlapOnSide side event) :
    piece.TouchesOverlap event :=
  ⟨h.1.mem_closure, h.2⟩

/-- Two linear pieces have the represented collision. -/
def LinearPiecesHaveCollision {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : TrajectoryLinearPiece gamma horizon)
    (event : CollisionOccurrenceOn epsilon gamma horizon) : Prop :=
  first.TouchesCollision event ∧ second.TouchesCollision event

/-- Two linear pieces have the represented overlap. -/
def LinearPiecesHaveOverlap {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : TrajectoryLinearPiece gamma horizon)
    (event : OverlapOccurrenceOn epsilon gamma horizon) : Prop :=
  first.TouchesOverlap event ∧ second.TouchesOverlap event

/-! ## Molecule-side incidence of represented maximal ov-segments -/

namespace RawIncidence

/-- Collision atoms as a finite identity subtype. -/
abbrev CollisionAtom (M : RawIncidence) :=
  {atom : M.Atom // M.atomKind atom = .C}

/-- Overlap atoms as a finite identity subtype. -/
abbrev OverlapAtom (M : RawIncidence) :=
  {atom : M.Atom // M.atomKind atom = .O}

/-- A represented maximal ov-segment has an incidence on a specified side of
an atom when one of its edge identities has the corresponding port. -/
def MaximalOvSegment.IncidentAtOnSide {M : RawIncidence}
    (segment : M.MaximalOvSegment) (atom : M.Atom) (side : Side) : Prop :=
  ∃ edge ∈ segment.1, M.EdgeAtAtomOnSide atom side edge

/-- A represented maximal ov-segment is incident to an atom when one of its
edge identities has a port at that atom on either side. -/
def MaximalOvSegment.IncidentAt {M : RawIncidence}
    (segment : M.MaximalOvSegment) (atom : M.Atom) : Prop :=
  ∃ side : Side, segment.IncidentAtOnSide atom side

/-- Unoriented incidence is exactly existence of a side incidence. -/
theorem MaximalOvSegment.incidentAt_iff_exists_side {M : RawIncidence}
    (segment : M.MaximalOvSegment) (atom : M.Atom) :
    segment.IncidentAt atom ↔
      ∃ side : Side, segment.IncidentAtOnSide atom side :=
  Iff.rfl

/-- Two represented maximal ov-segments intersect at an atom. -/
def MaximalOvSegment.IntersectAt {M : RawIncidence}
    (first second : M.MaximalOvSegment) (atom : M.Atom) : Prop :=
  first.IncidentAt atom ∧ second.IncidentAt atom

/-- Two represented maximal ov-segments belong to the same particle line.

The existential edge formulation is choice-free.  Every edge of either
represented class has that same owner by
`lineOfEdge_eq_of_sameMaximalOvSegment`.
-/
def MaximalOvSegment.BelongToSameLine {M : RawIncidence}
    (first second : M.MaximalOvSegment) : Prop :=
  ∃ firstEdge ∈ first.1, ∃ secondEdge ∈ second.1,
    M.lineOfEdge firstEdge = M.lineOfEdge secondEdge

end RawIncidence

/-! ## Atom-event correspondence and Definition 3.8 -/

/-- The atom-to-event part of Definition 3.8(1)-(2).

`collisionEquiv` is the required bijection on collisions.  In contrast,
`overlapEmbedding` is deliberately only injective, exactly as in Remark 3.9.
The common `eventTime` exposes the induced ordering across atoms of different
kinds; the two compatibility fields ensure that it is the actual occurrence
time in each correspondence.
-/
structure AtomEventCorrespondence {d N : ℕ} (data : MoleculeData)
    (epsilon : ℝ) (gamma : RawTrajectory d N) (tau : ℝ≥0) where
  eventTime : data.incidence.Atom → ℝ≥0
  collisionEquiv : data.incidence.CollisionAtom ≃
    CollisionOccurrenceOn epsilon gamma (reductionHorizon data tau)
  overlapEmbedding : data.incidence.OverlapAtom ↪
    OverlapOccurrenceOn epsilon gamma (reductionHorizon data tau)
  collision_time : ∀ atom : data.incidence.CollisionAtom,
    eventTime atom.1 = (collisionEquiv atom).time
  overlap_time : ∀ atom : data.incidence.OverlapAtom,
    eventTime atom.1 = (overlapEmbedding atom).time

/-- Paper Definition 3.8: a source-facing topological-reduction certificate.

The structure stores well-formedness and admissibility certificates rather
than adding either assumption to `MoleculeData`.  Definition 3.8 uses the
paper's global `d >= 2` context, physical layers `1, ..., ell`, positive sphere
diameter, and positive time-layer width; those domain facts are therefore
explicit fields.  The
segment equivalence is with the exact global maximal-piece subtype above.
Incidence is recorded one segment and one side at a time, so bottom/top edges
are forced to represent incoming/outgoing germs.  Unoriented intersection
statements are derived below rather than encoded through a non-source
self-intersection shortcut.
-/
structure TopologicalReduction {d N : ℕ} (data : MoleculeData)
    (epsilon : ℝ) (gamma : RawTrajectory d N) (tau : ℝ≥0) where
  dimension_at_least_two : 2 ≤ d
  firstLayer_eq_one : data.layers.bounds.ellLo = 1
  epsilon_pos : 0 < epsilon
  tau_pos : 0 < tau
  moleculeWellFormed : data.WellFormed
  trajectoryAdmissible :
    AdmissibleTrajectoryOn epsilon gamma (reductionTimeWindow data tau)
  segmentPieceEquiv : data.incidence.MaximalOvSegment ≃
    MaximalTrajectoryLinearPiece gamma (reductionHorizon data tau)
  events : AtomEventCorrespondence data epsilon gamma tau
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
      layerTimeWindow tau (data.layers.atomLayer atom)

namespace TopologicalReduction

/-- Definition 3.8's maximal-segment/maximal-piece correspondence is
bijective. -/
theorem segmentPiece_bijective {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau) :
    Function.Bijective reduction.segmentPieceEquiv :=
  reduction.segmentPieceEquiv.bijective

/-- Definition 3.8's correspondence in the paper's literal oriented-path
language.  The finite edge-class representation stored by the certificate is
transported through the proved orientation-preserving equivalence, so this is
an actual equivalence rather than a choice of representatives. -/
noncomputable def orientedSegmentPieceEquiv {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau) :
    RawIncidence.OvSegment.MaximalOrientedOvSegment data.incidence ≃
      MaximalTrajectoryLinearPiece gamma (reductionHorizon data tau) :=
  (RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv
    reduction.moleculeWellFormed.linePathWellFormed).trans
      reduction.segmentPieceEquiv

/-- The literal maximal-oriented-segment/maximal-piece correspondence is
bijective. -/
theorem orientedSegmentPiece_bijective {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau) :
    Function.Bijective reduction.orientedSegmentPieceEquiv :=
  reduction.orientedSegmentPieceEquiv.bijective

/-- The induced C-atom-to-collision correspondence is bijective, including
surjectivity onto every collision occurrence in the closed horizon. -/
theorem collisionCorrespondence_bijective {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau) :
    Function.Bijective reduction.events.collisionEquiv :=
  reduction.events.collisionEquiv.bijective

/-- The induced O-atom-to-overlap correspondence is injective.  There is
intentionally no corresponding surjectivity theorem. -/
theorem overlapCorrespondence_injective {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau) :
    Function.Injective reduction.events.overlapEmbedding :=
  reduction.events.overlapEmbedding.injective

/-- A side incidence at a C-atom maps to a linear piece approaching the
collision from the corresponding temporal side. -/
theorem incidentPiece_touchesCollisionOnSide {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom)
    (segment : data.incidence.MaximalOvSegment) (side : Side)
    (hincident : segment.IncidentAtOnSide atom.1 side) :
    (reduction.segmentPieceEquiv segment).1.TouchesCollisionOnSide side
      (reduction.events.collisionEquiv atom) :=
  reduction.collision_incidence atom segment side hincident

/-- Every represented maximal ov-segment incident to a C-atom maps to a
linear piece participating in that atom's collision occurrence.  This
unoriented statement is derived by forgetting the witnessed side. -/
theorem incidentPiece_touchesCollision {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom)
    (segment : data.incidence.MaximalOvSegment)
    (hincident : segment.IncidentAt atom.1) :
    (reduction.segmentPieceEquiv segment).1.TouchesCollision
      (reduction.events.collisionEquiv atom) := by
  rcases hincident with ⟨side, hside⟩
  exact (reduction.incidentPiece_touchesCollisionOnSide
    atom segment side hside).touchesCollision

/-- A side incidence at an O-atom maps to a linear piece approaching the
selected overlap from the corresponding temporal side. -/
theorem incidentPiece_touchesOverlapOnSide {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.OverlapAtom)
    (segment : data.incidence.MaximalOvSegment) (side : Side)
    (hincident : segment.IncidentAtOnSide atom.1 side) :
    (reduction.segmentPieceEquiv segment).1.TouchesOverlapOnSide side
      (reduction.events.overlapEmbedding atom) :=
  reduction.overlap_incidence atom segment side hincident

/-- Every represented maximal ov-segment incident to an O-atom maps to a
linear piece participating in that atom's selected overlap occurrence.  This
unoriented statement is derived by forgetting the witnessed side. -/
theorem incidentPiece_touchesOverlap {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.OverlapAtom)
    (segment : data.incidence.MaximalOvSegment)
    (hincident : segment.IncidentAt atom.1) :
    (reduction.segmentPieceEquiv segment).1.TouchesOverlap
      (reduction.events.overlapEmbedding atom) := by
  rcases hincident with ⟨side, hside⟩
  exact (reduction.incidentPiece_touchesOverlapOnSide
    atom segment side hside).touchesOverlap

/-- Definition 3.8(1)'s unoriented collision-intersection clause, derived
from the two independent side incidences.  No self-intersection premise is
used in the source-facing structure. -/
theorem collision_intersection {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom)
    (first second : data.incidence.MaximalOvSegment)
    (hintersect : first.IntersectAt second atom.1) :
    LinearPiecesHaveCollision (reduction.segmentPieceEquiv first).1
      (reduction.segmentPieceEquiv second).1
      (reduction.events.collisionEquiv atom) :=
  ⟨reduction.incidentPiece_touchesCollision atom first hintersect.1,
    reduction.incidentPiece_touchesCollision atom second hintersect.2⟩

/-- Definition 3.8(1)'s unoriented overlap-intersection clause, derived from
the two independent side incidences. -/
theorem overlap_intersection {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.OverlapAtom)
    (first second : data.incidence.MaximalOvSegment)
    (hintersect : first.IntersectAt second atom.1) :
    LinearPiecesHaveOverlap (reduction.segmentPieceEquiv first).1
      (reduction.segmentPieceEquiv second).1
      (reduction.events.overlapEmbedding atom) :=
  ⟨reduction.incidentPiece_touchesOverlap atom first hintersect.1,
    reduction.incidentPiece_touchesOverlap atom second hintersect.2⟩

/-- Every represented image piece is maximal, not merely affine. -/
theorem imagePiece_isMaximal {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (segment : data.incidence.MaximalOvSegment) :
    (reduction.segmentPieceEquiv segment).1.IsMaximal :=
  (reduction.segmentPieceEquiv segment).2

/-- Every represented maximal ov-segment in a reduction is realized by a
source-facing maximal oriented ov-segment path with exactly that edge class.
This is where the molecule well-formedness prerequisite connects the finite
class representation used by the equivalence to Definition 3.1(4)'s path
language. -/
theorem segment_has_maximalPathRepresentative {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (segment : data.incidence.MaximalOvSegment) :
    ∃ path : data.incidence.OvSegment,
      path.IsMaximal ∧ path.edges.toFinset = segment.1 := by
  exact RawIncidence.OvSegment.LinePathWellFormed.exists_isMaximal_ovSegment_of_mem
    reduction.moleculeWellFormed.linePathWellFormed segment.2

/-- A C-atom's common event time is the time of its collision occurrence. -/
theorem collision_eventTime {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.CollisionAtom) :
    reduction.events.eventTime atom.1 =
      (reduction.events.collisionEquiv atom).time :=
  reduction.events.collision_time atom

/-- An O-atom's common event time is the time of its selected overlap
occurrence. -/
theorem overlap_eventTime {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.OverlapAtom) :
    reduction.events.eventTime atom.1 =
      (reduction.events.overlapEmbedding atom).time :=
  reduction.events.overlap_time atom

/-- Every atom correspondence uses an actual event in the closed reduction
window `[0, ell * tau]`. -/
theorem eventTime_mem_reductionTimeWindow {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.Atom) :
    reduction.events.eventTime atom ∈ reductionTimeWindow data tau := by
  cases hkind : data.incidence.atomKind atom with
  | C =>
      let collisionAtom : data.incidence.CollisionAtom := ⟨atom, hkind⟩
      rw [reduction.events.collision_time collisionAtom]
      exact (reduction.events.collisionEquiv collisionAtom).time_mem_window
  | O =>
      let overlapAtom : data.incidence.OverlapAtom := ⟨atom, hkind⟩
      rw [reduction.events.overlap_time overlapAtom]
      exact (reduction.events.overlapEmbedding overlapAtom).time_mem_window

/-- Definition 3.8(4), restated with the literal closed endpoints. -/
theorem eventTime_mem_closed_layer_window {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau : ℝ≥0} (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.Atom) :
    reduction.events.eventTime atom ∈
      Set.Icc
        ((((data.layers.atomLayer atom).1 - 1 : ℕ) : ℝ≥0) * tau)
        (((data.layers.atomLayer atom).1 : ℝ≥0) * tau) := by
  simpa [layerTimeWindow] using reduction.layer_time atom

end TopologicalReduction

end

end Boltzmann.Molecule
