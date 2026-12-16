module

public import Boltzmann.Molecule.CompletedCandidateInitialBottomPhases
public import Boltzmann.Molecule.HistoryFreeContinuation
public import Boltzmann.Molecule.TrajectoryMaximalPieceThroughTime
public import Boltzmann.Molecule.TrajectoryPieceCollisionSideBounds

/-!
# Genuine terminal pieces of freely completed prescribed candidates

Every candidate event is strictly before the original closed history's
endpoint. Inverting its actual maximal-piece equivalence at that endpoint
therefore identifies the original top edge on the SAME full physical line:
any nonterminal edge would approach a collision at or after the endpoint.
The top piece contains the endpoint and the entire actual free continuation
thereafter. Its virtual phase is inverse transport of the original incoming
endpoint phase, including on empty lines. Global piece carriers are retained.

These are derived boundary data of an existing genuine candidate, not a
candidate restriction/extension construction or a whole/piece support law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
open Classical Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem edge_eq_top_or_bottom_incident
    {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) {edge : M.Edge} (member : edge ∈ walk.edges) :
    edge = top ∨ ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge := by
  induction walk generalizing edge with
  | @finish incoming top start serial =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Or.inr ⟨start, serial.1⟩
      · exact Or.inl rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons] at member
      rcases member with rfl | member
      · exact Or.inr ⟨child, serial.1⟩
      · exact ih member

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma terminal)) tau terminal}
variable (lines : CompletedPrescribedCandidateLineRealization labels candidate)

include admissible lines in
/-- Each actual candidate top piece contains the closed history endpoint.
The proof uses strict-past collision correspondence and the actual inverse
piece map; it assumes no terminal-piece or phase alignment. -/
theorem terminal_mem_topPiece (line : candidate.data.incidence.Line) :
    terminal ∈ (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)).1.times := by
  obtain ⟨lastPiece, properties, _⟩ := existsUnique_maximalTrajectoryLinearPiece_through_time
    (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal
    (labels (lines.lineEquiv line)) terminal le_rfl
  obtain ⟨segment, segmentEq⟩ := candidate.reduction.segmentPieceEquiv.surjective lastPiece
  obtain ⟨edge, member⟩ := segment.nonempty
  have segmentOf : candidate.data.incidence.maximalOvSegmentOf edge = segment :=
    (candidate.data.incidence.existsUnique_maximalOvSegment edge).unique
      (candidate.data.incidence.mem_maximalOvSegmentOf edge) member
  have edgePiece : candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf edge) =
      lastPiece := by rw [segmentOf, segmentEq]
  have owner : candidate.data.incidence.lineOfEdge edge = line := by
    apply lines.lineEquiv.injective
    apply labels.injective
    rw [← lines.segmentPiece_particle edge, edgePiece]
    exact properties.1
  have edgeOnLine : edge ∈ candidate.data.incidence.edgesOfLine line :=
    (candidate.data.incidence.mem_edgesOfLine line edge).mpr owner
  let path := candidate.reduction.moleculeWellFormed.linePathWellFormed
  have topEq : edge = (path.lineEnds.topEndOf line).1 := by
    rcases path.formsOrientedLinePath line with empty | nonempty
    · rw [empty.2] at edgeOnLine
      exact (Finset.mem_singleton.mp edgeOnLine).trans
        (path.lineEnds.bottomEndOf_eq_topEndOf_of_emptyEnd line empty.1)
    · rcases nonempty with ⟨_, _, start, walk, _, _, coverage⟩
      have inWalk : edge ∈ walk.edges := by
        rw [← List.mem_toFinset, coverage]
        exact edgeOnLine
      rcases edge_eq_top_or_bottom_incident walk inWalk with equal | ⟨atom, incidence⟩
      · exact equal
      · exfalso
        let collisionAtom : candidate.data.incidence.CollisionAtom := ⟨atom, candidate.isCMolecule atom⟩
        let event := candidate.reduction.events.collisionEquiv collisionAtom
        have strict : event.time < terminal :=
          ((collisionAt_historyFreeContinuation_iff admissible terminal event.time).mp event.collisionAt).1
        have touch := candidate.reduction.collision_incidence collisionAtom
          (candidate.data.incidence.maximalOvSegmentOf edge) .bottom
          ⟨edge, candidate.data.incidence.mem_maximalOvSegmentOf edge, incidence⟩
        have before := (candidate.reduction.segmentPieceEquiv
          (candidate.data.incidence.maximalOvSegmentOf edge)).1.le_collisionTime_of_touchesCollisionOnSide_bottom
            event touch terminal (by rw [edgePiece]; exact properties.2)
        exact (not_lt_of_ge before) strict
  rw [← topEq, edgePiece]
  exact properties.2

include admissible in
/-- The candidate top phase is inverse free transport of the SAME original
incoming endpoint phase, for every full named line including empty lines. -/
theorem topPiece_virtualPhase_eq_inverse_terminal (line : candidate.data.incidence.Line) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)).1.virtualPhase =
        Kinetic.freeTransport (-(terminal : ℝ)) (gamma terminal (labels (lines.lineEquiv line))) := by
  let piece := candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
    (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)
  have phase := piece.1.freeFlight.virtualPhase_eq_freeTransport_neg (lines.terminal_mem_topPiece admissible line)
  change piece.1.virtualPhase = _ at phase
  rw [lines.segmentPiece_particle,
    candidate.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_topEndOf] at phase
  simpa only [historyFreeContinuation, dite_eq_left le_rfl, restrictTrajectory] using phase

include admissible lines in
/-- The genuine global top piece contains the complete free tail after the
closed endpoint. Maximality absorbs that tail; the piece is never truncated
to the observation window or replaced by an arbitrary affine subpiece. -/
theorem ici_terminal_subset_topPiece (line : candidate.data.incidence.Line) :
    Ici terminal ⊆ (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)).1.times := by
  let piece := candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
    (candidate.reduction.moleculeWellFormed.lineEndWellFormed.topEndOf line).1)
  have atTerminal : terminal ∈ piece.1.times := lines.terminal_mem_topPiece admissible line
  have selfTail : terminal ∈ Ici terminal := by
    change terminal ≤ terminal
    exact le_rfl
  have tailFlight : ParticleFreeFlightOn (historyFreeContinuation (restrictTrajectory gamma terminal))
      piece.1.particle (Ici terminal) := by
    apply particleFreeFlightOn_iff_exists_freeTransport.mpr
    refine ⟨Kinetic.freeTransport (-(terminal : ℝ)) (gamma terminal piece.1.particle), ?_⟩
    intro time after
    change historyFreeContinuation (restrictTrajectory gamma terminal) time piece.1.particle =
      Kinetic.freeTransport (time : ℝ)
        (Kinetic.freeTransport (-(terminal : ℝ)) (gamma terminal piece.1.particle))
    rw [historyFreeContinuation_apply_of_ge _ after]
    simp only [restrictTrajectory]
    rw [← Kinetic.freeTransport_add, sub_eq_add_neg]
  let larger : TrajectoryLinearPiece (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal :=
    { particle := piece.1.particle
      times := piece.1.times ∪ Ici terminal
      nonempty := piece.1.nonempty.mono Set.subset_union_left
      ordConnected := ordConnected_union_of_mem piece.1.ordConnected (inferInstance : (Ici terminal).OrdConnected)
        atTerminal selfTail
      closureMeetsHorizon := piece.1.closureMeetsHorizon.mono
        (Set.inter_subset_inter_left _ (closure_mono Set.subset_union_left))
      freeFlight := particleFreeFlightOn_union piece.1.freeFlight tailFlight atTerminal
        selfTail }
  have contained : larger.times ⊆ piece.1.times :=
    (piece.1.isMaximal_iff.mp piece.2) larger ⟨rfl, Set.subset_union_left⟩
  exact Set.subset_union_right.trans contained

end
end Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
