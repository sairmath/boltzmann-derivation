module

public import Boltzmann.Molecule.CompletedPrescribedReduction
public import Boltzmann.Molecule.Definition317FreeTailExtension
public import Boltzmann.Molecule.AssociatedReductionRegularityNongrazing
public import Boltzmann.Molecule.AssociatedReductionCollisionTimeInjectivity
public import Boltzmann.Molecule.Definition317RelativePrefixLayerReadback

/-!
# Associated geometry at a completed candidate's final grid endpoint

The corrected candidate can be extended on its own free tail to this grid.
At the grid, its event windows are the original associated windows, and
only the common horizon is cast. No original future, atom identity or
whole-to-piece support correspondence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- At the final grid, the partial last window becomes the original
associated window. Every earlier window is already unchanged. -/
theorem prescribedLayerTimeWindow_eq_associated_at_grid
    {data : MoleculeData} (firstLayer : data.layers.bounds.ellLo = 1)
    (tau : ℝ≥0) (layer : AtomLayer data.layers.bounds) :
    prescribedLayerTimeWindow data tau (associatedTransportTime data tau) layer =
      associatedLayerTimeWindow data tau layer := by
  rw [associatedLayerTimeWindow_eq_layerTimeWindow_of_ellLo_eq_one firstLayer,
    associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one firstLayer]
  by_cases earlier : layer.1 < data.layers.bounds.ellHi
  · simp only [prescribedLayerTimeWindow, earlier, ite_eq_left]
  · have last : layer.1 = data.layers.bounds.ellHi :=
      le_antisymm layer.le_upper (le_of_not_gt earlier)
    simp only [prescribedLayerTimeWindow, layerTimeWindow, reductionHorizon,
      last, ite_self]

/-- A completed candidate at its final grid is an associated reduction
of the same trajectory and data, with the same physical clock and maps. -/
def CompletedPrescribedTopologicalReduction.toAssociatedAtGrid
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (grid : terminal = (data.layers.bounds.ellHi : ℝ≥0) * tau) :
    AssociatedTopologicalReduction data epsilon gamma tau := by
  have horizon : associatedTransportTime data tau = terminal :=
    (associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one
      reduction.firstLayer_eq_one).trans grid.symm
  cases horizon
  exact {
    dimension_at_least_two := reduction.dimension_at_least_two
    lowestLayerPositive := by rw [reduction.firstLayer_eq_one]
    epsilon_pos := reduction.epsilon_pos
    tau_pos := reduction.tau_pos
    moleculeWellFormed := reduction.moleculeWellFormed
    trajectoryAdmissible := reduction.trajectoryAdmissible
    segmentPieceEquiv := reduction.segmentPieceEquiv
    events := {
      eventTime := reduction.events.eventTime
      collisionEquiv := reduction.events.collisionEquiv
      overlapEmbedding := reduction.events.overlapEmbedding
      collision_time := reduction.events.collision_time
      overlap_time := reduction.events.overlap_time }
    collision_incidence := reduction.collision_incidence
    overlap_incidence := reduction.overlap_incidence
    parent_time_order := reduction.parent_time_order
    sameLine_sameParticle := reduction.sameLine_sameParticle
    layer_time := by
      intro atom
      rw [← prescribedLayerTimeWindow_eq_associated_at_grid reduction.firstLayer_eq_one]
      exact reduction.layer_time atom }

/-- The grid adapter preserves the actual clock at every original atom. -/
theorem CompletedPrescribedTopologicalReduction.toAssociatedAtGrid_eventTime
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (grid : terminal = (data.layers.bounds.ellHi : ℝ≥0) * tau)
    (atom : data.incidence.Atom) :
    (reduction.toAssociatedAtGrid grid).events.eventTime atom = reduction.events.eventTime atom := by
  have horizon : associatedTransportTime data tau = terminal :=
    (associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one
      reduction.firstLayer_eq_one).trans grid.symm
  cases horizon
  rfl

/-- The complete maximal-piece map changes only by the common-horizon
cast; the pieces, particle owners and their global time sets are retained. -/
theorem CompletedPrescribedTopologicalReduction.toAssociatedAtGrid_segmentPieceEquiv
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (grid : terminal = (data.layers.bounds.ellHi : ℝ≥0) * tau) :
    (reduction.toAssociatedAtGrid grid).segmentPieceEquiv = reduction.segmentPieceEquiv.trans
      (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma)
        (grid.trans (associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one
          reduction.firstLayer_eq_one).symm))) := by
  have horizon : associatedTransportTime data tau = terminal :=
    (associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one
      reduction.firstLayer_eq_one).trans grid.symm
  cases horizon
  rfl

namespace CompletedPrescribedCandidateLineRealization

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable (lines : CompletedPrescribedCandidateLineRealization labels candidate)

/-- The actual candidate, on its own unchanged free continuation, has a
genuine associated reduction up to its final grid. The extension's band
and the query bound are derived from its corrected original certificate. -/
def freeTailAssociatedAtGrid :
    AssociatedTopologicalReduction candidate.data epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau :=
  (lines.freeTailCandidate admissible ((candidate.data.layers.bounds.ellHi : ℝ≥0) * tau)
    candidate.reduction.terminal_in_band.2.2
    (InPrescribedPositiveLayerBand.of_grid candidate.reduction.terminal_in_band.1
      candidate.reduction.tau_pos)).reduction.toAssociatedAtGrid rfl

/-- Extending the candidate to the grid and adapting it changes no
original event time. -/
theorem freeTailAssociatedAtGrid_eventTime (atom : candidate.data.incidence.Atom) :
    (lines.freeTailAssociatedAtGrid admissible).events.eventTime atom =
      candidate.reduction.events.eventTime atom := by
  unfold freeTailAssociatedAtGrid
  rw [CompletedPrescribedTopologicalReduction.toAssociatedAtGrid_eventTime]
  rfl

/-- The candidate starts at local layer one, so the adapted absolute
clock is exactly the same original candidate event clock. -/
theorem freeTailAssociatedAtGrid_absoluteClockAtomTimes :
    (lines.freeTailAssociatedAtGrid admissible).absoluteClockAtomTimes =
      fun atom => (candidate.reduction.events.eventTime atom : ℝ) := by
  have origin : (lines.freeTailAssociatedAtGrid admissible).realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin,
      candidate.reduction.firstLayer_eq_one, Nat.cast_one, sub_self, zero_mul]
  funext atom
  change ((lines.freeTailAssociatedAtGrid admissible).events.eventTime atom : ℝ) +
    (lines.freeTailAssociatedAtGrid admissible).realClockOrigin = _
  rw [origin, add_zero, freeTailAssociatedAtGrid_eventTime]

/-- C-only actual geometry gives regular contacts and injective clocks
without an added genericity premise or any new exceptional set. -/
theorem freeTailAssociatedAtGrid_regularState
    (presentations : candidate.data.incidence.Definition73AtomBranchPresentationFamily) :
    (∀ atom, ((lines.freeTailAssociatedAtGrid admissible).absoluteClockEdgePhase,
      (lines.freeTailAssociatedAtGrid admissible).absoluteClockAtomTimes) ∈
      (presentations atom).definition73RegularContactStateSet epsilon) ∧
      Function.Injective (lines.freeTailAssociatedAtGrid admissible).absoluteClockAtomTimes := by
  constructor
  · apply ((lines.freeTailAssociatedAtGrid admissible).absoluteClock_regularContact_iff_overlap_nongrazing
      presentations).mpr
    intro atom overlap
    have impossible := (candidate.isCMolecule atom).symm.trans overlap
    cases impossible
  · exact (lines.freeTailAssociatedAtGrid admissible).absoluteClockAtomTimes_injective_of_isCMolecule
      candidate.isCMolecule

end CompletedPrescribedCandidateLineRealization

/-- Exact event-layer readback supplies the complete original strict time
domain of the candidate extended to its own final grid. The premise is the
original whole reduction's domain, never a domain assumption on the candidate. -/
theorem CompletedPrescribedCandidateSubmoleculeRealization.freeTailAssociatedAtGrid_timeDomain
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau) :
    (relative.lineRealization.freeTailAssociatedAtGrid admissible).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain candidate.data.layers tau := by
  rw [CompletedPrescribedCandidateLineRealization.freeTailAssociatedAtGrid_absoluteClockAtomTimes]
  exact Definition317RelativePrefixLayerReadback.candidate_eventTimes_mem_timeDomain
    admissible relative whole onlyC bounded domain

end
end Boltzmann.Molecule
