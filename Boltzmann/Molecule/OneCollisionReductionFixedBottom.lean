module

public import Boltzmann.Molecule.Definition73OneCollisionOccurrences
public import Boltzmann.Molecule.Definition73OneCollisionMaximalPieces
public import Boltzmann.HardSphere.SingleCollisionFixedEnd
public import Boltzmann.Molecule.CMoleculeCSkeleton
public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# An actual single-collision associated reduction

Locked source: arXiv:2408.07818v3, Definitions 3.8 and 3.12,
printed pages 28--29. The already constructed single-C molecule has four
literal ends and two lines. Its singleton maximal ov-segments are matched
to the actual four global maximal pieces of the one-collision trajectory.
The collision correspondence uses the actual occurrence carrier, not a
supplied event or reduction certificate. Both time zero and the terminal
collision retain their prescribed one-sided germs.

The existing molecule has one FIXED bottom end. That status is preserved:
this is not a full-molecule construction, prescribed-flow realization,
physical-indicator identity, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open Boltzmann.HardSphere.SingleCollisionFixedEnd
open scoped NNReal

noncomputable section

private abbrev oneCData (layer : ℕ) :=
  (singleCollisionFixedBottomMolecule layer).data

private theorem oneCIsC (layer : ℕ) : (oneCData layer).incidence.IsCMolecule := by
  intro atom
  rfl

private def oneCEdgeSideEquiv (layer : ℕ) :
    (oneCData layer).incidence.Edge ≃ Fin 2 × Side where
  toFun edge :=
    (⟨edge.val.val / 2, by have h := edge.val.isLt; change edge.val.val < 4 at h; omega⟩,
      if edge.val.val % 2 = 0 then .bottom else .top)
  invFun pair := ⟨⟨2 * pair.1.val + (match pair.2 with | .bottom => 0 | .top => 1), by
    have h := pair.1.isLt
    change 2 * pair.1.val + _ < 4
    cases pair.2 <;> dsimp only <;> omega⟩⟩
  left_inv := by
    rintro ⟨edge⟩
    fin_cases edge <;> simp
  right_inv := by
    rintro ⟨particle, side⟩
    fin_cases particle <;> cases side <;> simp

private def oneCAtomEquivUnit (layer : ℕ) :
    (oneCData layer).incidence.CollisionAtom ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨⟨0, by change 0 < 1; decide⟩⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨atom⟩, hC⟩
    fin_cases atom
    rfl
  right_inv := by intro value; cases value; rfl

private theorem oneCRepresentative_eq_of_mem (layer : ℕ)
    (segment : (oneCData layer).incidence.MaximalOvSegment)
    {edge : (oneCData layer).incidence.Edge} (hedge : edge ∈ segment.1) :
    (oneCIsC layer).cSkeletonEdgeEquivEdge segment = edge := by
  apply ((oneCIsC layer).sameMaximalOvSegment_iff_eq _ _).mp
  exact (oneCData layer).incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
    segment ((oneCIsC layer).cSkeletonEdgeRepresentative_mem segment) hedge

private theorem oneCEdgeSide_of_incidence (layer : ℕ)
    (segment : (oneCData layer).incidence.MaximalOvSegment)
    (atom : (oneCData layer).incidence.Atom) (side : Side)
    (hincidence : segment.IncidentAtOnSide atom side) :
    (oneCEdgeSideEquiv layer ((oneCIsC layer).cSkeletonEdgeEquivEdge segment)).2 = side := by
  rcases hincidence with ⟨edge, hedge, hincidence⟩
  rw [oneCRepresentative_eq_of_mem layer segment hedge]
  rcases ((oneCData layer).incidence.edgeAtAtomOnSide_iff atom side edge).mp
    hincidence with ⟨port, _, hside, hedge⟩
  have hindex : port.val = edge.val := by
    exact congrArg Identity.val hedge
  change (if edge.val.val % 2 = 0 then Side.bottom else Side.top) = side
  change (if port.val.val % 2 = 0 then Side.bottom else Side.top) = side at hside
  simpa only [hindex] using hside

variable {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
  (hstrict : (time : ℝ) ∈ definition73IncomingTimes
    (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
  (hradius : ‖incoming.1.1 - incoming.2.1 +
    (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)

private theorem oneCPiece_touches (horizon : ℝ≥0) (htime : time ≤ horizon)
    (particle : Fin 2) (side : Side) :
    (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
      horizon htime particle side).1.TouchesCollisionOnSide side
        (definition73OneCollisionOccurrence hepsilon incoming time hstrict hradius
          horizon htime) := by
  refine ⟨?_, ?_⟩
  · change TrajectoryLinearPiece.ApproachesTimeFromSide _ side time
    cases side with
    | bottom =>
        change time ∈ closure (_ ∩ Iio time) ∨ (time = 0 ∧ time ∈ _)
        rw [definition73OneCollisionMaximalPiece_times]
        by_cases hzero : time = 0
        · exact Or.inr ⟨hzero, by change time ≤ time; exact le_rfl⟩
        · left
          have hpositive : 0 < time := lt_of_le_of_ne bot_le (Ne.symm hzero)
          rw [inter_eq_right.mpr Iio_subset_Iic_self,
            closure_Iio' (show (Iio time).Nonempty from ⟨0, hpositive⟩)]
          change time ≤ time
          exact le_rfl
    | top =>
        change time ∈ closure (_ ∩ Ioi time)
        rw [definition73OneCollisionMaximalPiece_times]
        simp only [inter_self, closure_Ioi]
        change time ≤ time
        exact le_rfl
  · change ParticleParticipatesInCollisionAt epsilon
      (definition73OneCollisionTrajectory epsilon incoming time) time _
    rw [definition73OneCollisionMaximalPiece_particle]
    have hcollision := collisionAtPair_definition73OneCollisionTrajectory
      hepsilon incoming time hstrict hradius
    fin_cases particle
    · exact ⟨1, definition73ContactNormal epsilon ((time : ℝ), incoming), hcollision⟩
    · exact ⟨0, -definition73ContactNormal epsilon ((time : ℝ), incoming), hcollision.swap⟩

/-- A genuine associated topological reduction of the actual two-particle
splice to the existing single-C, fixed-bottom molecule at any positive
physical layer. Every structure field is constructed from the actual
trajectory and molecular carriers. No fullness or governing-flow claim is made. -/
def definition73OneCollisionFixedBottomReduction (hd : 2 ≤ d)
    (layer : ℕ) (hlayer : 1 ≤ layer) (tau : ℝ≥0)
    (htau : 0 < tau) (htime : time ≤ tau) :
    AssociatedTopologicalReduction (singleCollisionFixedBottomMolecule layer).data epsilon
      (definition73OneCollisionTrajectory epsilon incoming time) tau := by
  let data := oneCData layer
  have hwithin : time ≤ associatedTransportTime data tau := by
    change time ≤ ((layer - layer + 1 : ℕ) : ℝ≥0) * tau
    simpa only [Nat.sub_self, zero_add, Nat.cast_one, one_mul] using htime
  let edgeChart := oneCEdgeSideEquiv layer
  let segmentChart := (oneCIsC layer).cSkeletonEdgeEquivEdge.trans edgeChart
  let pieceChart := definition73OneCollisionMaximalPieceEquiv hepsilon incoming time
    hstrict hradius (associatedTransportTime data tau) hwithin
  let eventChart := (oneCAtomEquivUnit layer).trans
    (definition73OneCollisionOccurrenceEquivUnit hepsilon incoming time hstrict hradius
      (associatedTransportTime data tau) hwithin).symm
  have hadmissible := admissibleTrajectory_definition73OneCollisionTrajectory
    hepsilon incoming time hstrict hradius
  refine
    { dimension_at_least_two := hd
      lowestLayerPositive := hlayer
      epsilon_pos := hepsilon
      tau_pos := htau
      moleculeWellFormed := (singleCollisionFixedBottomMolecule layer).wellFormed
      trajectoryAdmissible := ?_
      segmentPieceEquiv := segmentChart.trans pieceChart
      events :=
        { eventTime := fun _ ↦ time
          collisionEquiv := eventChart
          overlapEmbedding := ⟨fun atom ↦ False.elim (by
            have h := atom.2; change AtomKind.C = AtomKind.O at h; cases h),
            by intro atom; have h := atom.2; change AtomKind.C = AtomKind.O at h; cases h⟩
          collision_time := fun _ ↦ rfl
          overlap_time := by
            intro atom; have h := atom.2; change AtomKind.C = AtomKind.O at h; cases h }
      collision_incidence := ?_
      overlap_incidence := by
        intro atom; have h := atom.2; change AtomKind.C = AtomKind.O at h; cases h
      parent_time_order := ?_
      sameLine_sameParticle := ?_
      layer_time := ?_ }
  · refine
      { piecewiseAffine := ?_
        positionContinuous := fun particle ↦ (hadmissible.positionContinuous particle).continuousOn
        velocityLeftContinuous := fun particle query _ ↦
          (hadmissible.velocityLeftContinuous particle query).mono inter_subset_right
        discontinuityTimesDiscrete := hadmissible.discontinuityTimesDiscrete.mono inter_subset_left
        collisionLaw := fun _ hcollision ↦ hadmissible.collisionLaw hcollision }
    intro particle
    rcases hadmissible.piecewiseAffine particle with ⟨breakTimes, hdiscrete, hfree⟩
    exact ⟨breakTimes, hdiscrete.mono inter_subset_left,
      fun a b _ _ hab hdisjoint ↦ hfree a b hab hdisjoint⟩
  · intro atom segment side hincidence
    have hside := oneCEdgeSide_of_incidence layer segment atom.1 side hincidence
    change (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
      (associatedTransportTime data tau) hwithin (segmentChart segment).1
      (segmentChart segment).2).1.TouchesCollisionOnSide side
        (definition73OneCollisionOccurrence hepsilon incoming time hstrict hradius
          (associatedTransportTime data tau) hwithin)
    change (segmentChart segment).2 = side at hside
    rw [hside]
    exact oneCPiece_touches hepsilon incoming time hstrict hradius _ hwithin _ side
  · intro parent child hparent
    rcases hparent with ⟨edge, hbond, _⟩
    change (if edge.val.val = 0 then EdgeForm.nonemptyEnd .fixed
      else EdgeForm.nonemptyEnd .free) = EdgeForm.bond at hbond
    split_ifs at hbond
  · intro first second hsame
    rcases hsame with ⟨firstEdge, hfirst, secondEdge, hsecond, hline⟩
    change (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
      _ hwithin (segmentChart first).1 (segmentChart first).2).1.particle =
        (definition73OneCollisionMaximalPiece hepsilon incoming time hstrict hradius
          _ hwithin (segmentChart second).1 (segmentChart second).2).1.particle
    simp only [definition73OneCollisionMaximalPiece_particle]
    change (edgeChart ((oneCIsC layer).cSkeletonEdgeEquivEdge first)).1 =
      (edgeChart ((oneCIsC layer).cSkeletonEdgeEquivEdge second)).1
    rw [oneCRepresentative_eq_of_mem layer first hfirst,
      oneCRepresentative_eq_of_mem layer second hsecond]
    exact congrArg Identity.val hline
  · intro atom
    change time ∈ Icc (((layer - layer : ℕ) : ℝ≥0) * tau)
      (((layer - layer + 1 : ℕ) : ℝ≥0) * tau)
    simpa only [Nat.sub_self, zero_add, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
      using (show time ∈ Icc 0 tau from ⟨bot_le, htime⟩)

end

end Boltzmann.Molecule
