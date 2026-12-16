module

public import Boltzmann.Molecule.Definition73AssembledCollision
public import Boltzmann.Molecule.Definition73AssembledTrajectoryRegularity
public import Boltzmann.Molecule.Definition73LineTraversalSuffixReaders
public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# The genuine terminal maximal piece of an assembled particle line

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and Remark 7.4(1),
printed pages 27--28 and 64--65. An actual top-end incidence identifies
the last atom of the internally chosen complete line traversal. Strict
parent order puts every recorded event at or before that last time, so
the entire outgoing half-line reads the original top-edge virtual phase.

At the regular C-event this particle genuinely jumps. A larger
order-connected free-flight carrier containing the outgoing half-line and
any earlier point would contain the entire closed right half-line. Its
constant velocity would then give right continuity at the event. Together
with the actual assembly's already proved left continuity this contradicts
the jump, including at time zero. Global maximality is therefore derived.

The exact carrier is Ioi of the literal nonnegative last-event time, not a
horizon-truncated interval. Its closure meets the observation horizon
precisely through the retained event-before-horizon hypothesis, which
allows equality and allows both event and horizon to be zero. Only this
last atom must be regular and C. Time injectivity and strict parent order
remain explicit. No supplied maximality, jump, phase alignment, global
admissibility, piece equivalence or Proposition 7.5 claim is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual terminal edge determines a unique global maximal piece
with its literal normalized particle, complete Ioi time carrier and exact
original top-edge virtual phase. The closure-horizon condition is explicit. -/
theorem existsUnique_definition73AssembledTerminalPiece
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hinjective : Function.Injective state.2)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (line : M.Line) {atom : M.Atom}
    (incidence : M.EdgeAtAtomOnSide atom .top (hpath.lineEnds.topEndOf line).1)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hC : M.atomKind atom = .C)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (hzero : 0 ≤ state.2 atom) (horizon : ℝ≥0)
    (htime : (⟨state.2 atom, hzero⟩ : ℝ≥0) ≤ horizon) :
    ∃! piece : MaximalTrajectoryLinearPiece
        (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon,
      piece.1.particle = labels line ∧
        piece.1.times = Ioi (⟨state.2 atom, hzero⟩ : ℝ≥0) ∧
          piece.1.virtualPhase = state.1 (hpath.lineEnds.topEndOf line).1 := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  let time : ℝ≥0 := ⟨state.2 atom, hzero⟩
  have hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    have member : (hpath.lineEnds.topEndOf line).1 ∈ M.edgesOfLine line :=
      (M.mem_edgesOfLine _ _).mpr (hpath.lineEnds.lineOfEdge_topEndOf line)
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line empty] at member
    have equal : (hpath.lineEnds.topEndOf line).1 = (hpath.lineEnds.bottomEndOf line).1 := by
      simpa only [Finset.mem_singleton] using member
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom .top (equal ▸ incidence)
  let chosen := hpath.definition73CertifiedLineTraversal line hnonempty
  have hlast : chosen.2.1.lastAtom = atom :=
    hpath.eq_atom_of_edgeAtAtomOnSide chosen.2.1.edgeAtAtomOnSide_top_lastAtom incidence
  have ordered : ∀ {upper lower : M.Atom}, M.IsAncestor upper lower →
      state.2 lower ≤ state.2 upper := by
    intro upper lower ancestor
    change Relation.ReflTransGen M.Parent upper lower at ancestor
    induction ancestor using Relation.ReflTransGen.trans_induction_on with
    | refl => exact le_rfl
    | single hparent => exact (horder _ _ hparent).le
    | trans _ _ first second => exact second.trans first
  have reader (query : ℝ≥0) (hquery : time < query) :
      gamma query (labels line) = Kinetic.freeTransport (query : ℝ)
        (state.1 (hpath.lineEnds.topEndOf line).1) := by
    have hqueryReal : state.2 atom < (query : ℝ) := hquery
    change hpath.definition73AssembledTrajectory labels state.1 state.2 query
      (labels line) = _
    rw [hpath.definition73AssembledTrajectory_line]
    simp only [definition73LinePhasePath, dite_eq_right hnonempty]
    apply chosen.2.1.definition73PhasePath_of_gt_all_atoms state.1 state.2 (query : ℝ)
    intro other member
    have ancestor := chosen.2.1.lastAtom_isAncestor_of_mem_atoms member
    rw [hlast] at ancestor
    exact (ordered ancestor).trans_lt hqueryReal
  have collision := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
    labels hepsilon state hinjective horder presentation hC hregular hzero
  have jump : VelocityDiscontinuousAt gamma (labels line) time := by
    apply (collision.discontinuities.only (labels line)).mpr
    rcases (M.edgeAtAtomOnSide_iff atom .top _).mp incidence with
      ⟨port, hatom, hside, hedge⟩
    have hport : port ∈ M.topPortsAt atom :=
      (M.mem_topPortsAt atom port).mpr ⟨hatom, hside⟩
    have owner : M.lineOfEdge (M.portEdge port) = line :=
      (congrArg M.lineOfEdge hedge).trans (hpath.lineEnds.lineOfEdge_topEndOf line)
    rcases presentation.top_exhaustive port hport with first | second
    · left
      apply congrArg labels
      rw [first] at owner
      exact (presentation.first_serial.2.2.trans owner).symm
    · right
      apply congrArg labels
      rw [second] at owner
      exact (presentation.second_serial.2.2.trans owner).symm
  have after : time < time + 1 := lt_add_of_pos_right time zero_lt_one
  let piece : TrajectoryLinearPiece gamma horizon :=
    { particle := labels line
      times := Ioi time
      nonempty := ⟨time + 1, after⟩
      ordConnected := ordConnected_Ioi
      closureMeetsHorizon := ⟨time, by
        rw [closure_Ioi]
        change time ≤ time
        exact le_rfl, bot_le, htime⟩
      freeFlight := particleFreeFlightOn_iff_exists_freeTransport.mpr
        ⟨state.1 (hpath.lineEnds.topEndOf line).1, fun query hquery ↦ reader query hquery⟩ }
  have maximal : piece.IsMaximal := by
    rw [piece.isMaximal_iff]
    intro larger contains query hquery
    change time < query
    by_contra hnot
    have hbefore : query ≤ time := le_of_not_gt hnot
    have postMem : time + 1 ∈ larger.times := contains.2
      (show time + 1 ∈ piece.times from after)
    have eventMem : time ∈ larger.times :=
      larger.ordConnected.out hquery postMem ⟨hbefore, after.le⟩
    have rightSubset : Ici time ⊆ larger.times := by
      intro nearby hnearby
      change time ≤ nearby at hnearby
      rcases lt_or_eq_of_le hnearby with hafter | equal
      · exact contains.2 (show nearby ∈ piece.times from hafter)
      · simpa only [← equal] using eventMem
    obtain ⟨_, velocity, _, hvelocity⟩ := larger.freeFlight
    have hparticle : labels line = larger.particle := contains.1
    have rightContinuous : ContinuousWithinAt
        (trajectoryVelocity gamma (labels line)) (Ici time) time := by
      apply (continuousWithinAt_const : ContinuousWithinAt
        (fun _ : ℝ≥0 ↦ velocity) (Ici time) time).congr_of_mem
      · intro nearby hnearby
        rw [hparticle]
        exact hvelocity (rightSubset hnearby)
      · change time ≤ time
        exact le_rfl
    have leftContinuous : ContinuousWithinAt
        (trajectoryVelocity gamma (labels line)) (Iic time) time :=
      hpath.velocityLeftContinuousAt_definition73AssembledTrajectory
        labels state.1 state.2 (labels line) time
    apply jump
    change ContinuousAt (trajectoryVelocity gamma (labels line)) time
    simpa only [Iic_union_Ici, continuousWithinAt_univ] using
      leftContinuous.union rightContinuous
  have phase : piece.virtualPhase = state.1 (hpath.lineEnds.topEndOf line).1 := by
    have actual := piece.eq_freeTransport_virtualPhase
      (show time + 1 ∈ piece.times from after)
    apply (Kinetic.freeTransportEquiv ((time + 1 : ℝ≥0) : ℝ)).injective
    exact actual.symm.trans (reader (time + 1) after)
  refine ⟨⟨piece, maximal⟩, ⟨rfl, rfl, phase⟩, ?_⟩
  intro other properties
  apply Subtype.ext
  exact TrajectoryLinearPiece.ext properties.1 properties.2.1

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
