module

public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv
public import Boltzmann.Molecule.AssociatedReductionAdjacency
public import Boltzmann.Molecule.AssociatedReductionClockOrigin

/-!
# Initial bottom phases of an actual normalized-count associated reduction

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8,
equation (3.10), Remark 3.24 and Definition 7.3, printed pages 26--28,
32--33 and 64--65. The physical particle count is EXACTLY the original
molecule line count. Its line-particle bijection is the one proved from
the actual reduction, not an externally prescribed normalized labeling.

Along an actual original line traversal, a C-serial passage puts the
incoming represented piece strictly before the outgoing piece, and an
O-serial passage keeps the very same maximal ov-segment. Thus the bottom
piece equals or lies strictly before every represented piece on that line.
The genuine zero-piece has an inverse original segment; injectivity of
the actual line-particle map places it on this same line. Strictly lying
before a piece containing zero is impossible on nonnegative time. The
empty-line alternative retains its complete singleton edge fiber.

Consequently every actual normalized bottom piece contains zero. Its
local virtual phase is the actual initial phase of its induced particle.
The absolute phase retains the full inverse clock transport by
-(ellLo-1)*tau. No bottom-at-zero alignment, external-label equality,
global admissibility, positive interval, shortened horizon, prescribed
trajectory, input-sign identification or physical-indicator claim is
assumed or introduced. Original start-layer metadata are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem initialPiece_eq_or_below_of_mem_walk
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    {incoming top : data.incidence.Edge} {atom : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming atom top)
    {edge : data.incidence.Edge} (member : edge ∈ walk.edges) :
    r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf incoming) =
        r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge) ∨
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf incoming)).Below
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)) := by
  have serialCompare : ∀ {site : data.incidence.Atom} {lower upper : data.incidence.Edge},
      data.incidence.SerialAt site lower upper →
      r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf lower) =
          r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf upper) ∨
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf lower)).Below
          (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf upper)) := by
    intro site lower upper serial
    cases kind : data.incidence.atomKind site with
    | C => exact Or.inr (r.serial_pieces_ordered kind serial)
    | O =>
        apply Or.inl
        apply congrArg r.segmentPieceEquiv
        apply Subtype.ext
        exact (data.incidence.maximalOvSegmentEdges_eq_iff lower upper).mpr
          (data.incidence.sameMaximalOvSegment_of_oSerialNext ⟨site, kind, serial⟩)
  induction walk generalizing edge with
  | @finish incoming top atom serial =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Or.inl rfl
      · exact serialCompare serial
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons] at member
      rcases member with rfl | member
      · exact Or.inl rfl
      · rcases serialCompare serial with same | before
        · rcases ih member with sameTail | beforeTail
          · exact Or.inl (same.trans sameTail)
          · apply Or.inr
            rw [same]
            exact beforeTail
        · rcases ih member with sameTail | beforeTail
          · apply Or.inr
            rw [← sameTail]
            exact before
          · exact Or.inr (before.trans beforeTail)

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- The original bottom segment of every actual normalized line represents
a genuine maximal piece containing zero. This membership is derived. -/
theorem zero_mem_bottomPiece (line : data.incidence.Line) :
    (0 : ℝ≥0) ∈ (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
      (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.times := by
  obtain ⟨initial, initialProperties, _⟩ := existsUnique_maximalTrajectoryLinearPiece_at_zero
    gamma (associatedTransportTime data tau) (r.lineParticle line)
  obtain ⟨segment, segmentEq⟩ := r.segmentPieceEquiv.surjective initial
  obtain ⟨edge, member⟩ := segment.nonempty
  have segmentOf : data.incidence.maximalOvSegmentOf edge = segment :=
    (data.incidence.existsUnique_maximalOvSegment edge).unique
      (data.incidence.mem_maximalOvSegmentOf edge) member
  have edgePiece : r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge) = initial := by
    rw [segmentOf, segmentEq]
  have owner : data.incidence.lineOfEdge edge = line := by
    apply r.lineParticle_injective
    calc
      r.lineParticle (data.incidence.lineOfEdge edge) =
          (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle :=
        (r.segmentPiece_particle_eq_lineParticle edge).symm
      _ = r.lineParticle line := by
        rw [edgePiece]
        exact initialProperties.1
  have edgeOnLine : edge ∈ data.incidence.edgesOfLine line :=
    (data.incidence.mem_edgesOfLine line edge).mpr owner
  let bottom := (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have initialEquals : r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf bottom) =
      initial := by
    rcases r.moleculeWellFormed.formsOrientedLinePath line with empty | nonempty
    · have edgeEq : edge = bottom := by
        rw [empty.2] at edgeOnLine
        exact Finset.mem_singleton.mp edgeOnLine
      simpa only [edgeEq] using edgePiece
    · rcases nonempty with ⟨_, _, start, walk, _, _, coverage⟩
      have inWalk : edge ∈ walk.edges := by
        rw [← List.mem_toFinset, coverage]
        exact edgeOnLine
      rcases r.initialPiece_eq_or_below_of_mem_walk walk inWalk with equal | before
      · exact equal.trans edgePiece
      · exfalso
        obtain ⟨time, timeIn⟩ :=
          (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf bottom)).1.nonempty
        have zeroInEdge : (0 : ℝ≥0) ∈
            (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.times := by
          rw [edgePiece]
          exact initialProperties.2
        have impossible : time < 0 := before time timeIn 0 zeroInEdge
        exact (not_lt_of_ge (bot_le : (0 : ℝ≥0) ≤ time)) impossible
  change (0 : ℝ≥0) ∈
    (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf bottom)).1.times
  rw [initialEquals]
  exact initialProperties.2

/-- The original bottom's local virtual phase is the actual phase at zero
of the particle induced by this reduction, without external label alignment. -/
theorem localClockEdgePhase_bottomEndOf_eq_initial (line : data.incidence.Line) :
    r.localClockEdgePhase (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1 =
      gamma 0 (r.lineParticle line) := by
  have reader := r.eq_freeTransport_localClockEdgePhase_of_mem
    (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
    (r.zero_mem_bottomPiece line)
  simpa only [NNReal.coe_zero, Kinetic.freeTransport_zero, lineParticle] using reader.symm

/-- The actual absolute bottom phase is inverse transport of that same
initial particle phase by the full original associated clock origin. -/
theorem absoluteClockEdgePhase_bottomEndOf_eq_initial (line : data.incidence.Line) :
    r.absoluteClockEdgePhase (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1 =
      Kinetic.freeTransport (-r.realClockOrigin) (gamma 0 (r.lineParticle line)) := by
  rw [absoluteClockEdgePhase, r.localClockEdgePhase_bottomEndOf_eq_initial]

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
