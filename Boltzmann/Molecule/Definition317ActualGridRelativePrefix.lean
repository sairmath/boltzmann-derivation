module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixGridLayers
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore

/-!
# A true relative prescribed prefix of the actual closed history at positive grids

One ordinary physical-initial conull set precedes ALL actual normalized
reductions of the original full C-molecule with its fixed physical labels.
At EVERY positive grid query within the original window, the actual closed
history has a genuine existing prescribed candidate on its incoming free
continuation. Its unchanged strong relative certificate realizes EXACTLY
the original reduction's strictly completed atoms, with every physical line
and original atom layer retained. Its highest layer is the specified grid
index, with the author-corrected unique grid index.

The original regular state and whole strict domain are obtained from actual
initial genericity. The grid derives the retained-layer bound. Actual
trajectory recovery at lowest layer one identifies the entire closed
history before taking its incoming continuation, so a collision at the
query is never incorrectly inserted into the completed set.

This is an actual relative candidate, not an oracle or a classification of
every candidate. Nongrid positive bands and the separate zero-time branch are
not asserted. There is no replacement of relative geometry by a replay
success flag, no global future identification, and no fixed-root AE claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- At all positive grid queries of every actual labeled reduction over
one generic physical initial set, the true prescribed relative certificate
realizes exactly the STRICT completed-before subset of the original molecule. -/
theorem ae_actualReduction_positiveGrid_relativePrefix
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (wellFormed : data.WellFormed) (onlyC : data.IsCMolecule) (full : data.IsFull)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ (query : ℝ≥0) (ell : ℕ), 1 ≤ ell →
          query = (ell : ℝ≥0) * tau.1 → query ≤ associatedTransportTime data tau.1 →
          ∃ candidate : PrescribedCMoleculeReductionCandidate epsilon
              (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query,
            candidate.data.layers.bounds.ellHi = ell ∧
              Nonempty (Definition317PositiveCandidateSubmoleculeRealization
                labels candidate (r.completedBefore query)) := by
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      wellFormed.linePathWellFormed presentations hd he tau] with initial generic
  intro gamma r initialized labelEq query ell positive grid queryBound
  obtain ⟨regular, domain, injective⟩ := generic gamma r initialized
  let state := (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
  let assembly := wellFormed.linePathWellFormed.definition73AssembledTrajectory
    labels state.1 state.2
  have originZero : r.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin, firstLayer,
      Nat.cast_one, sub_self, zero_mul]
  have phases : r.absoluteClockEdgePhase = r.localClockEdgePhase := by
    funext edge
    simp only [AssociatedTopologicalReduction.absoluteClockEdgePhase,
      originZero, neg_zero, Kinetic.freeTransport_zero]
  have times : r.absoluteClockAtomTimes = fun atom => (r.events.eventTime atom : ℝ) := by
    funext atom
    simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes, originZero, add_zero]
  have historyEq : restrictTrajectory assembly query = restrictTrajectory gamma query := by
    funext time
    have actual := r.eqOn_definition73AssembledTrajectory_localClock
      ⟨time.property.1, time.property.2.trans queryBound⟩
    rw [labelEq, ← phases, ← times] at actual
    exact actual.symm
  have band : InPrescribedLayerBand ell tau.1 query := by
    rw [grid]
    exact InPrescribedLayerBand.of_grid positive tau.2
  let candidate := wellFormed.definition73OriginalTargetPrefixPrescribedCandidate
    onlyC firstLayer labels presentations tau he state regular domain injective query
    r.dimension_at_least_two ell positive band
  have realization := wellFormed.definition73OriginalTargetPrefixPrescribedCandidate_submoleculeRealization_at_grid
    onlyC firstLayer labels presentations tau he state regular domain injective query
    r.dimension_at_least_two ell positive band full grid
  have completed : Finset.univ.filter (fun atom : data.incidence.Atom =>
      state.2 atom < (query : ℝ)) = r.completedBefore query := by
    simp only [state, times, AssociatedTopologicalReduction.completedBefore, NNReal.coe_lt_coe]
  have constructed :
      ∃ actual : PrescribedCMoleculeReductionCandidate epsilon
          (historyFreeContinuation (restrictTrajectory assembly query)) tau.1 query,
        actual.data.layers.bounds.ellHi = ell ∧
          Nonempty (Definition317PositiveCandidateSubmoleculeRealization
            labels actual (r.completedBefore query)) := by
    refine ⟨candidate, rfl, ?_⟩
    rw [← completed]
    exact ⟨realization⟩
  let property (history : TrajectoryHistory d data.incidence.lineCount query) : Prop :=
    ∃ actual : PrescribedCMoleculeReductionCandidate epsilon
        (historyFreeContinuation history) tau.1 query,
      actual.data.layers.bounds.ellHi = ell ∧
        Nonempty (Definition317PositiveCandidateSubmoleculeRealization
          labels actual (r.completedBefore query))
  exact (congrArg property historyEq).mp constructed

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
