module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Adjacent-edge piece ordering inside one topological reduction

At a serial collision atom the reduction's incidence law makes the piece
of the incoming edge approach the atom's event from below and the piece
of the outgoing edge approach it from above.  A single piece cannot do
both at a participating collision time, so the two pieces are distinct,
and the side-approach direction law then places the incoming piece
entirely below the outgoing one.  This is the witness-internal ordering
step of the Remark-3.9 uniqueness argument.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- A piece cannot approach one participating collision time from both
sides: the carrier would fill a neighborhood of the event. -/
theorem TrajectoryLinearPiece.not_approaches_both_sides {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0} {epsilon : ℝ}
    (piece : TrajectoryLinearPiece gamma horizon) {t : ℝ≥0}
    (hbottom : piece.ApproachesTimeFromSide .bottom t)
    (htop : piece.ApproachesTimeFromSide .top t)
    (hcollision : ParticleParticipatesInCollisionAt epsilon gamma t
      piece.particle) : False := by
  obtain ⟨u₀, hu₀mem, hu₀gt⟩ :=
    TrajectoryLinearPiece.exists_lt_of_approaches_top htop
  rcases hbottom with hclosure | ⟨rfl, hmem⟩
  · have hS : (piece.times ∩ Set.Iio t).Nonempty := by
      rcases (piece.times ∩ Set.Iio t).eq_empty_or_nonempty with
        hempty | hsome
      · rw [hempty, closure_empty] at hclosure
        exact absurd hclosure (Set.notMem_empty _)
      · exact hsome
    obtain ⟨s₀, hs₀mem, hs₀lt⟩ := hS
    have hnhds : piece.times ∈ nhds t :=
      Filter.mem_of_superset (Ioo_mem_nhds hs₀lt hu₀gt)
        (fun u hu => piece.ordConnected.out hs₀mem hu₀mem
          ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    exact piece.not_participates_of_times_mem_nhds hnhds hcollision
  · have hnhds : piece.times ∈ nhds (0 : ℝ≥0) :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds hu₀gt)
        (fun u hu => piece.ordConnected.out hmem hu₀mem
          ⟨zero_le, le_of_lt hu⟩)
    exact piece.not_participates_of_times_mem_nhds hnhds hcollision

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- The piece of the incoming edge at a serial collision atom approaches
the atom's event time from below and participates in that collision. -/
theorem AssociatedTopologicalReduction.serial_lower_approaches
    {atom : data.incidence.Atom}
    (hC : data.incidence.atomKind atom = .C)
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf lower)).1.ApproachesTimeFromSide
        .bottom (r.events.eventTime atom) ∧
      ParticleParticipatesInCollisionAt epsilon gamma
        (r.events.eventTime atom)
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf lower)).1.particle := by
  have htouch := r.collision_incidence ⟨atom, hC⟩
    (data.incidence.maximalOvSegmentOf lower) .bottom
    ⟨lower, data.incidence.mem_maximalOvSegmentOf lower, hserial.1⟩
  rw [r.events.collision_time ⟨atom, hC⟩]
  exact ⟨htouch.1, htouch.2⟩

/-- The piece of the outgoing edge at a serial collision atom approaches
the atom's event time from above and participates in that collision. -/
theorem AssociatedTopologicalReduction.serial_upper_approaches
    {atom : data.incidence.Atom}
    (hC : data.incidence.atomKind atom = .C)
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf upper)).1.ApproachesTimeFromSide
        .top (r.events.eventTime atom) ∧
      ParticleParticipatesInCollisionAt epsilon gamma
        (r.events.eventTime atom)
        (r.segmentPieceEquiv
          (data.incidence.maximalOvSegmentOf upper)).1.particle := by
  have htouch := r.collision_incidence ⟨atom, hC⟩
    (data.incidence.maximalOvSegmentOf upper) .top
    ⟨upper, data.incidence.mem_maximalOvSegmentOf upper, hserial.2.1⟩
  rw [r.events.collision_time ⟨atom, hC⟩]
  exact ⟨htouch.1, htouch.2⟩

/-- The pieces of the two serial edges at one collision atom share the
particle. -/
theorem AssociatedTopologicalReduction.serial_pieces_same_particle
    {atom : data.incidence.Atom}
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf lower)).1.particle =
      (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf upper)).1.particle :=
  r.sameLine_sameParticle _ _
    ⟨lower, data.incidence.mem_maximalOvSegmentOf lower,
      upper, data.incidence.mem_maximalOvSegmentOf upper, hserial.2.2⟩

/-- At a serial collision atom the incoming piece lies entirely below the
outgoing piece: the witness-internal adjacency ordering. -/
theorem AssociatedTopologicalReduction.serial_pieces_ordered
    {atom : data.incidence.Atom}
    (hC : data.incidence.atomKind atom = .C)
    {lower upper : data.incidence.Edge}
    (hserial : data.incidence.SerialAt atom lower upper) :
    ∀ s ∈ (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf lower)).1.times,
      ∀ u ∈ (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf upper)).1.times, s < u := by
  obtain ⟨hbot, hpart⟩ := r.serial_lower_approaches hC hserial
  obtain ⟨htop, -⟩ := r.serial_upper_approaches hC hserial
  have hparticle := r.serial_pieces_same_particle hserial
  have hne : r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf lower) ≠
        r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf upper) := by
    intro heq
    apply TrajectoryLinearPiece.not_approaches_both_sides
      (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf lower)).1 hbot ?_ hpart
    rw [heq]
    exact htop
  exact maximalTrajectoryLinearPiece_forall_lt_of_approaches
    _ _ hparticle hne hbot htop

/-! ## The strict time order on maximal pieces -/

/-- One maximal piece lies strictly below another: every carrier time of
the first precedes every carrier time of the second. -/
def MaximalTrajectoryLinearPiece.Below {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece gamma horizon) : Prop :=
  ∀ s ∈ first.1.times, ∀ u ∈ second.1.times, s < u

/-- The strict piece order is transitive: any carrier time of the middle
piece separates. -/
theorem MaximalTrajectoryLinearPiece.Below.trans {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    {first middle second : MaximalTrajectoryLinearPiece gamma horizon}
    (hfm : first.Below middle) (hms : middle.Below second) :
    first.Below second := by
  intro s hs u hu
  obtain ⟨t, ht⟩ := middle.1.nonempty
  exact (hfm s hs t ht).trans (hms t ht u hu)

/-- The strict piece order is irreflexive: the carrier is nonempty. -/
theorem MaximalTrajectoryLinearPiece.Below.irrefl {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    {piece : MaximalTrajectoryLinearPiece gamma horizon}
    (h : piece.Below piece) : False := by
  obtain ⟨t, ht⟩ := piece.1.nonempty
  exact lt_irrefl t (h t ht t ht)

/-- The strict piece order is vacuously antisymmetric. -/
theorem MaximalTrajectoryLinearPiece.Below.antisymm {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    {first second : MaximalTrajectoryLinearPiece gamma horizon}
    (h : first.Below second) (h' : second.Below first) :
    first = second :=
  absurd (h.trans h') MaximalTrajectoryLinearPiece.Below.irrefl

/-- Distinct same-particle pieces are strictly comparable. -/
theorem MaximalTrajectoryLinearPiece.below_or_below_of_ne {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hparticle : first.1.particle = second.1.particle)
    (hne : first ≠ second) :
    first.Below second ∨ second.Below first := by
  rcases maximalTrajectoryLinearPiece_separated_of_ne
    first second hparticle hne with h | h
  · exact Or.inl h
  · exact Or.inr (fun s hs u hu => h u hu s hs)

/-! ## The serial chain of a line traversal -/

/-- Every traversal's edge list starts with its incoming edge. -/
theorem RawIncidence.LineTraversal.exists_edges_tail {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    ∃ tail : List M.Edge, walk.edges = incoming :: tail := by
  cases walk with
  | finish _ => exact ⟨[top], rfl⟩
  | step _ _ rest => exact ⟨rest.edges, rfl⟩

/-- Consecutive edges of a line traversal are serial at some atom. -/
theorem RawIncidence.LineTraversal.edges_isChain_serial {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    walk.edges.IsChain
      (fun first second => ∃ a : M.Atom, M.SerialAt a first second) := by
  induction walk with
  | @finish incoming top atom serial =>
      exact List.IsChain.cons_cons ⟨atom, serial⟩ (List.isChain_singleton _)
  | @step incoming bond top child parent serial parentVia rest ih =>
      rcases rest.exists_edges_tail with ⟨tail, htail⟩
      rw [htail] at ih
      change List.IsChain _ (incoming :: rest.edges)
      rw [htail]
      exact List.IsChain.cons_cons ⟨child, serial⟩ ih

/-! ## The per-line piece list of one reduction -/

/-- On a C-molecule, the piece list of a line traversal is a chain for the
strict piece order: consecutive edges are serial at a collision atom. -/
theorem AssociatedTopologicalReduction.walkPieces_isChain
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (hC : data.incidence.IsCMolecule)
    {incoming top : data.incidence.Edge} {atom : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming atom top) :
    (walk.edges.map (fun edge => r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf edge))).IsChain
      MaximalTrajectoryLinearPiece.Below := by
  rw [List.isChain_map]
  refine walk.edges_isChain_serial.imp ?_
  rintro first second ⟨a, hserial⟩
  exact r.serial_pieces_ordered (hC a) hserial

/-- On a C-molecule, the piece list of a line traversal is pairwise
ordered: the strict piece order is transitive. -/
theorem AssociatedTopologicalReduction.walkPieces_pairwise
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (hC : data.incidence.IsCMolecule)
    {incoming top : data.incidence.Edge} {atom : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming atom top) :
    (walk.edges.map (fun edge => r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf edge))).Pairwise
      MaximalTrajectoryLinearPiece.Below := by
  haveI : Trans
      (MaximalTrajectoryLinearPiece.Below
        (gamma := gamma) (horizon := associatedTransportTime data tau))
      MaximalTrajectoryLinearPiece.Below
      MaximalTrajectoryLinearPiece.Below :=
    ⟨MaximalTrajectoryLinearPiece.Below.trans⟩
  exact (r.walkPieces_isChain hC walk).pairwise

/-- On a C-molecule, the piece list of a line traversal has no duplicate:
the strict piece order is irreflexive. -/
theorem AssociatedTopologicalReduction.walkPieces_nodup
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (hC : data.incidence.IsCMolecule)
    {incoming top : data.incidence.Edge} {atom : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming atom top) :
    (walk.edges.map (fun edge => r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf edge))).Nodup := by
  refine List.Pairwise.imp ?_ (r.walkPieces_pairwise hC walk)
  intro first second hbelow heq
  exact MaximalTrajectoryLinearPiece.Below.irrefl (heq ▸ hbelow)

/-- Every piece assigned along one traversal has the particle of the
incoming edge's piece: all traversal edges share the line. -/
theorem AssociatedTopologicalReduction.walkPieces_particle_eq
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    {incoming top : data.incidence.Edge} {atom : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming atom top)
    {edge : data.incidence.Edge} (hmem : edge ∈ walk.edges) :
    (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf edge)).1.particle =
      (r.segmentPieceEquiv
        (data.incidence.maximalOvSegmentOf incoming)).1.particle :=
  r.sameLine_sameParticle _ _
    ⟨edge, data.incidence.mem_maximalOvSegmentOf edge,
      incoming, data.incidence.mem_maximalOvSegmentOf incoming,
      walk.lineOfEdge_eq_of_mem_edges rfl hmem⟩

end

end Boltzmann.Molecule
