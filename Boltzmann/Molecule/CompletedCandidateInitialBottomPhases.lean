module

public import Boltzmann.Molecule.CompletedPrescribedReduction
public import Boltzmann.Molecule.CMoleculeCSkeleton
public import Boltzmann.Molecule.AssociatedReductionInitialBottomPhases

/-!
# Actual initial bottom phases of completed prescribed C-candidates

The given full physical line realization and genuine maximal-piece geometry
force each actual candidate bottom piece to contain zero. This includes
empty lines, uses the literal completed horizon and retains the partial
first-layer convention. Its virtual phase is therefore the actual initial
phase of that line's named physical particle. No bottom-at-zero premise or
new associated reduction with a substituted horizon is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
variable (lines : CompletedPrescribedCandidateLineRealization labels candidate)

/-- Every represented edge has the named physical particle of its actual
full line owner, including original empty edges. -/
theorem segmentPiece_particle (edge : candidate.data.incidence.Edge) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf edge)).1.particle =
      labels (lines.lineEquiv (candidate.data.incidence.lineOfEdge edge)) := by
  have first := candidate.isCMolecule.orientedCSkeletonEdge_firstEdge
    candidate.reduction.moleculeWellFormed.linePathWellFormed (candidate.data.incidence.maximalOvSegmentOf edge)
  have representative : candidate.isCMolecule.cSkeletonEdgeRepresentative
      (candidate.data.incidence.maximalOvSegmentOf edge) = edge :=
    candidate.isCMolecule.cSkeletonEdgeEquivEdge.apply_symm_apply edge
  have particle := lines.particleLabel_map (candidate.data.incidence.maximalOvSegmentOf edge)
  rw [first, representative] at particle
  exact particle

private theorem serial_pieces_ordered
    {atom : candidate.data.incidence.Atom} {lower upper : candidate.data.incidence.Edge}
    (serial : candidate.data.incidence.SerialAt atom lower upper) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf lower)).Below
      (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf upper)) := by
  let event : candidate.data.incidence.CollisionAtom := ⟨atom, candidate.isCMolecule atom⟩
  have bottom := candidate.reduction.collision_incidence event
    (candidate.data.incidence.maximalOvSegmentOf lower) .bottom
    ⟨lower, candidate.data.incidence.mem_maximalOvSegmentOf lower, serial.1⟩
  have top := candidate.reduction.collision_incidence event
    (candidate.data.incidence.maximalOvSegmentOf upper) .top
    ⟨upper, candidate.data.incidence.mem_maximalOvSegmentOf upper, serial.2.1⟩
  have sameParticle := candidate.reduction.sameLine_sameParticle _ _
    ⟨lower, candidate.data.incidence.mem_maximalOvSegmentOf lower,
      upper, candidate.data.incidence.mem_maximalOvSegmentOf upper, serial.2.2⟩
  have different : candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf lower) ≠
      candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf upper) := by
    intro same
    apply TrajectoryLinearPiece.not_approaches_both_sides
      (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf lower)).1
      bottom.1 ?_ bottom.2
    rw [same]
    exact top.1
  exact maximalTrajectoryLinearPiece_forall_lt_of_approaches _ _ sameParticle different bottom.1 top.1

private theorem initialPiece_eq_or_below_of_mem_walk
    {incoming top : candidate.data.incidence.Edge} {atom : candidate.data.incidence.Atom}
    (walk : candidate.data.incidence.LineTraversal incoming atom top)
    {edge : candidate.data.incidence.Edge} (member : edge ∈ walk.edges) :
    candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf incoming) =
        candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf edge) ∨
      (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf incoming)).Below
        (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf edge)) := by
  induction walk generalizing edge with
  | @finish incoming top atom serial =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (serial_pieces_ordered serial)
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons] at member
      rcases member with rfl | member
      · exact Or.inl rfl
      · have before := serial_pieces_ordered (candidate := candidate) serial
        rcases ih member with same | after
        · exact Or.inr (same ▸ before)
        · exact Or.inr (before.trans after)

include lines in
/-- Every genuine candidate bottom piece contains time zero. The proof
uses its actual full line map and maximal-piece inverse, and covers the
empty-line singleton as well as every original nonempty line traversal. -/
theorem zero_mem_bottomPiece (line : candidate.data.incidence.Line) :
    (0 : ℝ≥0) ∈ (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.times := by
  obtain ⟨initial, initialProperties, _⟩ := existsUnique_maximalTrajectoryLinearPiece_at_zero
    gamma terminal (labels (lines.lineEquiv line))
  obtain ⟨segment, segmentEq⟩ := candidate.reduction.segmentPieceEquiv.surjective initial
  obtain ⟨edge, member⟩ := segment.nonempty
  have segmentOf : candidate.data.incidence.maximalOvSegmentOf edge = segment :=
    (candidate.data.incidence.existsUnique_maximalOvSegment edge).unique
      (candidate.data.incidence.mem_maximalOvSegmentOf edge) member
  have edgePiece : candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf edge) =
      initial := by rw [segmentOf, segmentEq]
  have owner : candidate.data.incidence.lineOfEdge edge = line := by
    apply lines.lineEquiv.injective
    apply labels.injective
    rw [← lines.segmentPiece_particle edge, edgePiece]
    exact initialProperties.1
  have edgeOnLine : edge ∈ candidate.data.incidence.edgesOfLine line :=
    (candidate.data.incidence.mem_edgesOfLine line edge).mpr owner
  let bottom := (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have initialEquals : candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf bottom) =
      initial := by
    rcases candidate.reduction.moleculeWellFormed.formsOrientedLinePath line with empty | nonempty
    · have edgeEq : edge = bottom := by
        rw [empty.2] at edgeOnLine
        exact Finset.mem_singleton.mp edgeOnLine
      simpa only [edgeEq] using edgePiece
    · rcases nonempty with ⟨_, _, start, walk, _, _, coverage⟩
      have inWalk : edge ∈ walk.edges := by
        rw [← List.mem_toFinset, coverage]
        exact edgeOnLine
      rcases initialPiece_eq_or_below_of_mem_walk (candidate := candidate) walk inWalk with equal | before
      · exact equal.trans edgePiece
      · exfalso
        obtain ⟨time, timeIn⟩ :=
          (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf bottom)).1.nonempty
        have zeroInEdge : (0 : ℝ≥0) ∈
            (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf edge)).1.times := by
          rw [edgePiece]
          exact initialProperties.2
        exact (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ time)) (before time timeIn 0 zeroInEdge)
  change (0 : ℝ≥0) ∈
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf bottom)).1.times
  rw [initialEquals]
  exact initialProperties.2

/-- The candidate bottom's virtual phase is the actual initial phase on
its named physical line. This is a local time-zero statement, without an
absolute-clock relabeling or any future-history agreement. -/
theorem bottomPiece_virtualPhase_eq_initial (line : candidate.data.incidence.Line) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.virtualPhase =
        gamma 0 (labels (lines.lineEquiv line)) := by
  have phase := (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
    (candidate.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.eq_freeTransport_virtualPhase
      (lines.zero_mem_bottomPiece line)
  rw [lines.segmentPiece_particle,
    candidate.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at phase
  simpa only [NNReal.coe_zero, Kinetic.freeTransport_zero] using phase.symm

end
end Boltzmann.Molecule.CompletedPrescribedCandidateLineRealization
