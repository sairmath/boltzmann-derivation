module

public import Boltzmann.Molecule.Definition73AssembledCollision
public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# The genuine initial maximal piece of an assembled particle line

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and Remark 7.4(1),
printed pages 27--28 and 64--65. An actual bottom-end incidence identifies
the first atom of the internally chosen complete line traversal. Until
that atom's literal nonnegative time, the assembled particle is precisely
free transport of its original bottom-edge virtual phase.

At a regular C-event the existing actual collision theorem proves this
particle's velocity jump. Any larger same-particle order-connected
free-flight carrier would contain a relative neighborhood of that event,
contradicting the jump. Thus the carrier is genuinely globally maximal,
not maximal only inside the observation horizon.

The resulting piece has the exact Iic carrier, original normalized label,
and original virtual phase. Zero belongs to the carrier, so its closure
meets EVERY nonnegative horizon; no event-before-horizon hypothesis is
needed. The event and horizon may both be zero. Only the first atom is
assumed C and regular. Time injectivity and strict parent ordering remain
explicit. No maximality, phase-alignment, velocity-jump, global
admissibility, edge-to-piece equivalence, or Proposition 7.5 conclusion
is assumed or silently substituted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual nonempty initial line segment has a unique global maximal
piece with its literal particle, complete Iic time carrier, and exact
bottom-edge virtual phase. All three equalities are proved, not supplied. -/
theorem existsUnique_definition73AssembledInitialPiece
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hinjective : Function.Injective state.2)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (line : M.Line) {atom : M.Atom}
    (incidence : M.EdgeAtAtomOnSide atom .bottom (hpath.lineEnds.bottomEndOf line).1)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hC : M.atomKind atom = .C)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (hzero : 0 ≤ state.2 atom) (horizon : ℝ≥0) :
    ∃! piece : MaximalTrajectoryLinearPiece
        (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon,
      piece.1.particle = labels line ∧
        piece.1.times = Iic (⟨state.2 atom, hzero⟩ : ℝ≥0) ∧
          piece.1.virtualPhase = state.1 (hpath.lineEnds.bottomEndOf line).1 := by
  let gamma := hpath.definition73AssembledTrajectory labels state.1 state.2
  let time : ℝ≥0 := ⟨state.2 atom, hzero⟩
  have hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom .bottom incidence
  let chosen := hpath.definition73CertifiedLineTraversal line hnonempty
  have hstart : chosen.1 = atom :=
    hpath.eq_atom_of_edgeAtAtomOnSide chosen.2.1.edgeAtAtomOnSide_incoming incidence
  have reader (query : ℝ≥0) (hquery : query ≤ time) :
      gamma query (labels line) = Kinetic.freeTransport (query : ℝ)
        (state.1 (hpath.lineEnds.bottomEndOf line).1) := by
    have hqueryReal : (query : ℝ) ≤ state.2 atom := hquery
    have hchosenTime : (query : ℝ) ≤ state.2 chosen.1 := by
      rw [hstart]
      exact hqueryReal
    change hpath.definition73AssembledTrajectory labels state.1 state.2 query
      (labels line) = _
    rw [hpath.definition73AssembledTrajectory_line]
    simp only [definition73LinePhasePath, dite_eq_right hnonempty]
    exact chosen.2.1.definition73PhasePath_of_le state.1 state.2 hchosenTime
  have collision := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
    labels hepsilon state hinjective horder presentation hC hregular hzero
  have jump : VelocityDiscontinuousAt gamma (labels line) time := by
    apply (collision.discontinuities.only (labels line)).mpr
    rcases (M.edgeAtAtomOnSide_iff atom .bottom _).mp incidence with
      ⟨port, hatom, hside, hedge⟩
    have hport : port ∈ M.bottomPortsAt atom :=
      (M.mem_bottomPortsAt atom port).mpr ⟨hatom, hside⟩
    have owner : M.lineOfEdge (M.portEdge port) = line :=
      (congrArg M.lineOfEdge hedge).trans (hpath.lineEnds.lineOfEdge_bottomEndOf line)
    rcases presentation.bottom_exhaustive port hport with first | second
    · left
      apply congrArg labels
      rw [first] at owner
      exact owner.symm
    · right
      apply congrArg labels
      rw [second] at owner
      exact owner.symm
  have zeroIn : (0 : ℝ≥0) ∈ Iic time := by
    change (0 : ℝ≥0) ≤ time
    exact bot_le
  let piece : TrajectoryLinearPiece gamma horizon :=
    { particle := labels line
      times := Iic time
      nonempty := ⟨0, zeroIn⟩
      ordConnected := ordConnected_Iic
      closureMeetsHorizon :=
        ⟨0, subset_closure zeroIn, bot_le, bot_le⟩
      freeFlight := particleFreeFlightOn_iff_exists_freeTransport.mpr
        ⟨state.1 (hpath.lineEnds.bottomEndOf line).1, fun query hquery ↦ reader query hquery⟩ }
  have maximal : piece.IsMaximal := by
    rw [piece.isMaximal_iff]
    intro larger contains query hquery
    change query ≤ time
    by_contra hnot
    have hafter : time < query := lt_of_not_ge hnot
    obtain ⟨_, velocity, _, hvelocity⟩ := larger.freeFlight
    have zeroMem : (0 : ℝ≥0) ∈ larger.times :=
      contains.2 (show (0 : ℝ≥0) ∈ piece.times from zeroIn)
    apply jump
    change ContinuousAt (trajectoryVelocity gamma (labels line)) time
    have hparticle : labels line = larger.particle := contains.1
    rw [hparticle]
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 ↦ velocity) time).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hafter] with nearby hnearby
    change nearby < query at hnearby
    exact hvelocity (larger.ordConnected.out zeroMem hquery ⟨bot_le, hnearby.le⟩)
  have phase : piece.virtualPhase = state.1 (hpath.lineEnds.bottomEndOf line).1 := by
    have actual := piece.eq_freeTransport_virtualPhase
      (show (0 : ℝ≥0) ∈ piece.times from zeroIn)
    have original := reader 0 bot_le
    simp only [NNReal.coe_zero, Kinetic.freeTransport_zero] at actual original
    exact actual.symm.trans original
  refine ⟨⟨piece, maximal⟩, ⟨rfl, rfl, phase⟩, ?_⟩
  intro other properties
  apply Subtype.ext
  exact TrajectoryLinearPiece.ext properties.1 properties.2.1

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
