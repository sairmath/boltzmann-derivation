module

public import Boltzmann.Molecule.TrajectoryMaximalPieceThroughTime
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Global maximal pieces transported along an equal closed history

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15,
printed pages 27--29. The existing linear-piece carrier is GLOBAL, with
closure meeting the closed observation window. Equal closed histories do
not make those global carriers equal: their future endpoints may differ.

Here full particle-phase continuity at the terminal time ensures that
every relevant global maximal piece actually contains a time in the
closed window. Its trace is transported using the equal history and
extended to a genuine global maximal piece of the other trajectory.
Shared-time uniqueness proves the two extension maps inverse. Only the
closed-window traces, physical particles and virtual phases are equal.
Both side germs are preserved strictly before the terminal time, including
the incoming membership convention at zero. No terminal-germ equality is
claimed, and no carrier is redefined as a truncated piece.

The horizon may be zero. No admissibility, finite collision history,
governing rule, molecular reduction, oracle, grid avoidance or future
trajectory equality is assumed. Actual admissible noncollision endpoints
can separately supply the displayed full-phase continuity hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Filter Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

/-- Terminal phase continuity rules out a maximal piece whose only contact
with the closed observation window is a missing terminal endpoint. -/
theorem MaximalTrajectoryLinearPiece.exists_time_mem_le_of_continuousAt
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece gamma horizon)
    (continuous : ContinuousAt (fun time => gamma time piece.1.particle) horizon) :
    ∃ time : ℝ≥0, time ∈ piece.1.times ∧ time ≤ horizon := by
  by_contra absent
  have later : ∀ time ∈ piece.1.times, horizon < time := by
    intro time member
    exact lt_of_not_ge fun bound => absent ⟨time, member, bound⟩
  obtain ⟨contact, contactClosure, _, contactBound⟩ := piece.1.closureMeetsHorizon
  have contactEq : contact = horizon := by
    apply le_antisymm contactBound
    by_contra notBefore
    have before : contact < horizon := lt_of_not_ge notBefore
    obtain ⟨time, timeBefore, member⟩ :=
      mem_closure_iff.mp contactClosure (Iio horizon) isOpen_Iio before
    exact (later time member).not_gt timeBefore
  have terminalClosure : horizon ∈ closure piece.1.times := contactEq ▸ contactClosure
  haveI : NeBot (𝓝[piece.1.times] horizon) :=
    mem_closure_iff_nhdsWithin_neBot.mp terminalClosure
  have affineContinuous : Continuous
      (fun time : ℝ≥0 => Kinetic.freeTransport (time : ℝ) piece.1.virtualPhase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have terminalValue : gamma horizon piece.1.particle =
      Kinetic.freeTransport (horizon : ℝ) piece.1.virtualPhase := by
    have sameOn : EqOn (fun time => gamma time piece.1.particle)
        (fun time => Kinetic.freeTransport (time : ℝ) piece.1.virtualPhase)
        piece.1.times := fun _ member => piece.1.eq_freeTransport_virtualPhase member
    have sourceLimit : Tendsto (fun time => gamma time piece.1.particle)
        (𝓝[piece.1.times] horizon) (𝓝 (gamma horizon piece.1.particle)) :=
      continuous.continuousWithinAt.tendsto
    have affineLimit : Tendsto
        (fun time : ℝ≥0 => Kinetic.freeTransport (time : ℝ) piece.1.virtualPhase)
        (𝓝[piece.1.times] horizon)
        (𝓝 (Kinetic.freeTransport (horizon : ℝ) piece.1.virtualPhase)) :=
      affineContinuous.continuousAt.continuousWithinAt.tendsto
    exact tendsto_nhds_unique_of_eventuallyEq sourceLimit affineLimit
      (sameOn.eventuallyEq_of_mem self_mem_nhdsWithin)
  have connected : (insert horizon piece.1.times).OrdConnected := by
    constructor
    rintro first (firstEq | firstMember) last (lastEq | lastMember) middle between
    · exact Or.inl (le_antisymm (between.2.trans lastEq.le)
        (firstEq.ge.trans between.1))
    · by_cases middleEq : middle = horizon
      · exact Or.inl middleEq
      · have above : horizon < middle :=
          lt_of_le_of_ne (firstEq.ge.trans between.1) (Ne.symm middleEq)
        obtain ⟨earlier, earlierBefore, earlierMember⟩ :=
          mem_closure_iff.mp terminalClosure (Iio middle) isOpen_Iio above
        exact Or.inr (piece.1.ordConnected.out earlierMember lastMember
          ⟨earlierBefore.le, between.2⟩)
    · exact (not_le_of_gt (later first firstMember)
        ((between.1.trans between.2).trans lastEq.le)).elim
    · exact Or.inr (piece.1.ordConnected.out firstMember lastMember between)
  let enlarged : TrajectoryLinearPiece gamma horizon :=
    { particle := piece.1.particle
      times := insert horizon piece.1.times
      nonempty := ⟨horizon, Or.inl rfl⟩
      ordConnected := connected
      closureMeetsHorizon := ⟨horizon, subset_closure (Or.inl rfl), bot_le, le_rfl⟩
      freeFlight := particleFreeFlightOn_iff_exists_freeTransport.mpr
        ⟨piece.1.virtualPhase, by
          intro time member
          rcases member with rfl | member
          · exact terminalValue
          · exact piece.1.eq_freeTransport_virtualPhase member⟩ }
  have contains : enlarged.times ⊆ piece.1.times :=
    (piece.1.isMaximal_iff.mp piece.2) enlarged
      ⟨rfl, fun _ member => Or.inr member⟩
  exact absent ⟨horizon, contains (Or.inl rfl), le_rfl⟩

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.TrajectoryPrefixEquivalent

open Classical Set Filter Boltzmann.Molecule
open scoped NNReal Topology

noncomputable section

variable {d N : ℕ} {gamma delta : RawTrajectory d N} {horizon : ℝ≥0}

private theorem closedHistoryPiece_mem_of_mem
    (history : TrajectoryPrefixEquivalent horizon gamma delta)
    (source : MaximalTrajectoryLinearPiece gamma horizon)
    (target : MaximalTrajectoryLinearPiece delta horizon)
    (particleEq : source.1.particle = target.1.particle)
    {anchor : ℝ≥0} (anchorBound : anchor ≤ horizon)
    (sourceAnchor : anchor ∈ source.1.times) (targetAnchor : anchor ∈ target.1.times)
    {time : ℝ≥0} (timeBound : time ≤ horizon) (member : time ∈ source.1.times) :
    time ∈ target.1.times := by
  let trace : Set ℝ≥0 := source.1.times ∩ Iic horizon
  have traceFlight : ParticleFreeFlightOn delta target.1.particle trace := by
    apply particleFreeFlightOn_iff_exists_freeTransport.mpr
    refine ⟨source.1.virtualPhase, ?_⟩
    intro query queryIn
    calc
      delta query target.1.particle = gamma query source.1.particle := by
        rw [particleEq, (trajectoryPrefixEquivalent_iff.mp history) query queryIn.2]
      _ = Kinetic.freeTransport (query : ℝ) source.1.virtualPhase :=
        source.1.eq_freeTransport_virtualPhase queryIn.1
  let enlarged : TrajectoryLinearPiece delta horizon :=
    { particle := target.1.particle
      times := target.1.times ∪ trace
      nonempty := target.1.nonempty.mono subset_union_left
      ordConnected := ordConnected_union_of_mem target.1.ordConnected
        (source.1.ordConnected.inter ordConnected_Iic)
        targetAnchor ⟨sourceAnchor, anchorBound⟩
      closureMeetsHorizon := target.1.closureMeetsHorizon.mono
        (inter_subset_inter_left _ (closure_mono subset_union_left))
      freeFlight := particleFreeFlightOn_union target.1.freeFlight traceFlight
        targetAnchor ⟨sourceAnchor, anchorBound⟩ }
  exact (target.1.isMaximal_iff.mp target.2) enlarged
    ⟨rfl, subset_union_left⟩ (Or.inr ⟨member, timeBound⟩)

private def closedHistoryPieceExtension
    (sourceContinuous : ∀ particle : Fin N,
      ContinuousAt (fun time => gamma time particle) horizon)
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    MaximalTrajectoryLinearPiece delta horizon :=
  let anchorExists := piece.exists_time_mem_le_of_continuousAt
    (sourceContinuous piece.1.particle)
  (existsUnique_maximalTrajectoryLinearPiece_through_time delta horizon piece.1.particle
    (Classical.choose anchorExists) (Classical.choose_spec anchorExists).2).exists.choose

private theorem closedHistoryPieceExtension_spec
    (history : TrajectoryPrefixEquivalent horizon gamma delta)
    (sourceContinuous : ∀ particle : Fin N,
      ContinuousAt (fun time => gamma time particle) horizon)
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (closedHistoryPieceExtension (delta := delta) sourceContinuous piece).1.particle =
        piece.1.particle ∧
      ∀ time : ℝ≥0, time ≤ horizon →
        (time ∈ (closedHistoryPieceExtension (delta := delta) sourceContinuous piece).1.times ↔
          time ∈ piece.1.times) := by
  let anchorExists := piece.exists_time_mem_le_of_continuousAt
    (sourceContinuous piece.1.particle)
  let anchor := Classical.choose anchorExists
  have anchorSpec : anchor ∈ piece.1.times ∧ anchor ≤ horizon :=
    Classical.choose_spec anchorExists
  have extensionSpec := (existsUnique_maximalTrajectoryLinearPiece_through_time
    delta horizon piece.1.particle anchor anchorSpec.2).exists.choose_spec
  change (closedHistoryPieceExtension (delta := delta) sourceContinuous piece).1.particle =
      piece.1.particle ∧
    anchor ∈ (closedHistoryPieceExtension (delta := delta) sourceContinuous piece).1.times
      at extensionSpec
  refine ⟨extensionSpec.1, ?_⟩
  intro time bound
  constructor
  · exact closedHistoryPiece_mem_of_mem history.symm _ _ extensionSpec.1
      anchorSpec.2 extensionSpec.2 anchorSpec.1 bound
  · exact closedHistoryPiece_mem_of_mem history _ _ extensionSpec.1.symm
      anchorSpec.2 anchorSpec.1 extensionSpec.2 bound

/-- Extend matching nonempty closed traces to the original global maximal
pieces. The inverse also extends its trace; neither map truncates a carrier. -/
def maximalPieceEquiv
    (history : TrajectoryPrefixEquivalent horizon gamma delta)
    (sourceContinuous : ∀ particle : Fin N,
      ContinuousAt (fun time => gamma time particle) horizon)
    (targetContinuous : ∀ particle : Fin N,
      ContinuousAt (fun time => delta time particle) horizon) :
    MaximalTrajectoryLinearPiece gamma horizon ≃ MaximalTrajectoryLinearPiece delta horizon where
  toFun := closedHistoryPieceExtension sourceContinuous
  invFun := closedHistoryPieceExtension targetContinuous
  left_inv piece := by
    have forward := closedHistoryPieceExtension_spec history sourceContinuous piece
    have backward := closedHistoryPieceExtension_spec history.symm targetContinuous
      (closedHistoryPieceExtension sourceContinuous piece)
    obtain ⟨time, member, bound⟩ :=
      piece.exists_time_mem_le_of_continuousAt (sourceContinuous piece.1.particle)
    exact maximalTrajectoryLinearPiece_eq_of_mem _ _ (backward.1.trans forward.1)
      ((backward.2 time bound).mpr ((forward.2 time bound).mpr member)) member
  right_inv piece := by
    have backward := closedHistoryPieceExtension_spec history.symm targetContinuous piece
    have forward := closedHistoryPieceExtension_spec history sourceContinuous
      (closedHistoryPieceExtension targetContinuous piece)
    obtain ⟨time, member, bound⟩ :=
      piece.exists_time_mem_le_of_continuousAt (targetContinuous piece.1.particle)
    exact maximalTrajectoryLinearPiece_eq_of_mem _ _ (forward.1.trans backward.1)
      ((forward.2 time bound).mpr ((backward.2 time bound).mpr member)) member

variable (history : TrajectoryPrefixEquivalent horizon gamma delta)
    (sourceContinuous : ∀ particle : Fin N,
      ContinuousAt (fun time => gamma time particle) horizon)
    (targetContinuous : ∀ particle : Fin N,
      ContinuousAt (fun time => delta time particle) horizon)

/-- The extension keeps the same original physical particle. -/
theorem maximalPieceEquiv_particle
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.particle =
      piece.1.particle :=
  (closedHistoryPieceExtension_spec history sourceContinuous piece).1

/-- Literal membership is unchanged at every time of the closed window. -/
theorem maximalPieceEquiv_mem_times_iff
    (piece : MaximalTrajectoryLinearPiece gamma horizon)
    (time : ℝ≥0) (bound : time ≤ horizon) :
    time ∈ (history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.times ↔
      time ∈ piece.1.times :=
  (closedHistoryPieceExtension_spec history sourceContinuous piece).2 time bound

/-- Only the closed-window traces are asserted equal, not the whole global
time carriers on which the two full trajectories may have different futures. -/
theorem maximalPieceEquiv_times_inter_closedWindow
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.times ∩
        Icc 0 horizon = piece.1.times ∩ Icc 0 horizon := by
  ext time
  constructor
  · rintro ⟨member, window⟩
    exact ⟨(history.maximalPieceEquiv_mem_times_iff sourceContinuous targetContinuous
      piece time window.2).mp member, window⟩
  · rintro ⟨member, window⟩
    exact ⟨(history.maximalPieceEquiv_mem_times_iff sourceContinuous targetContinuous
      piece time window.2).mpr member, window⟩

/-- An actual shared time pins the entire virtual time-zero phase. -/
theorem maximalPieceEquiv_virtualPhase
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.virtualPhase =
      piece.1.virtualPhase := by
  obtain ⟨time, member, bound⟩ :=
    piece.exists_time_mem_le_of_continuousAt (sourceContinuous piece.1.particle)
  have mappedMember := (history.maximalPieceEquiv_mem_times_iff
    sourceContinuous targetContinuous piece time bound).mpr member
  calc
    (history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.virtualPhase =
        Kinetic.freeTransport (-(time : ℝ))
          (delta time (history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.particle) :=
      (history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.freeFlight.virtualPhase_eq_freeTransport_neg
        mappedMember
    _ = Kinetic.freeTransport (-(time : ℝ)) (gamma time piece.1.particle) := by
      rw [history.maximalPieceEquiv_particle sourceContinuous targetContinuous,
        (trajectoryPrefixEquivalent_iff.mp history) time bound]
    _ = piece.1.virtualPhase :=
      (piece.1.freeFlight.virtualPhase_eq_freeTransport_neg member).symm

/-- Both original incidence-side germs are preserved strictly inside the
closed history, retaining the separate incoming membership clause at zero. -/
theorem maximalPieceEquiv_approachesTimeFromSide_iff
    (piece : MaximalTrajectoryLinearPiece gamma horizon)
    (side : Side) (time : ℝ≥0) (before : time < horizon) :
    (history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.ApproachesTimeFromSide
        side time ↔
      piece.1.ApproachesTimeFromSide side time := by
  have closureIff (sideTimes : Set ℝ≥0) :
      time ∈ closure
        ((history.maximalPieceEquiv sourceContinuous targetContinuous piece).1.times ∩ sideTimes) ↔
      time ∈ closure (piece.1.times ∩ sideTimes) := by
    constructor
    · intro member
      apply mem_closure_iff.mpr
      intro neighborhood openNeighborhood containsTime
      obtain ⟨query, ⟨queryIn, queryBefore⟩, queryMember, querySide⟩ :=
        mem_closure_iff.mp member (neighborhood ∩ Iio horizon)
          (openNeighborhood.inter isOpen_Iio) ⟨containsTime, before⟩
      exact ⟨query, queryIn,
        (history.maximalPieceEquiv_mem_times_iff sourceContinuous targetContinuous
          piece query queryBefore.le).mp queryMember, querySide⟩
    · intro member
      apply mem_closure_iff.mpr
      intro neighborhood openNeighborhood containsTime
      obtain ⟨query, ⟨queryIn, queryBefore⟩, queryMember, querySide⟩ :=
        mem_closure_iff.mp member (neighborhood ∩ Iio horizon)
          (openNeighborhood.inter isOpen_Iio) ⟨containsTime, before⟩
      exact ⟨query, queryIn,
        (history.maximalPieceEquiv_mem_times_iff sourceContinuous targetContinuous
          piece query queryBefore.le).mpr queryMember, querySide⟩
  cases side with
  | bottom =>
      exact or_congr (closureIff (Iio time)) (and_congr Iff.rfl
        (history.maximalPieceEquiv_mem_times_iff sourceContinuous targetContinuous
          piece time before.le))
  | top => exact closureIff (Ioi time)

end

end Boltzmann.HardSphere.TrajectoryPrefixEquivalent
