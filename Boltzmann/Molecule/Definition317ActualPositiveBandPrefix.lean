module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixRelativeRealization
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore

/-!
# The actual strict prefix throughout every positive Footnote-6 band

Locked source: Definition 3.17, COMPLETE Footnote 6, and Definitions
3.7--3.8, arXiv:2408.07818v3, printed pages 27--30.

One ordinary physical-initial conull set precedes ALL actual normalized
reductions with the original physical labels. At every positive prescribed
band within the original horizon, the actual closed history's incoming
continuation has an existing prescribed candidate. Existing all-line and
atom-submolecule certificates realize the original STRICT completed set,
agree on every atom-incident line, and retain the exact clipped layer
formula at the SAME original atom. No grid assumption is used.

This helper exposes the formula min ell originalLayer. The corrected band
puts the query at or before ell*tau, so the actual geometric-prefix reader
derives that the clamp is inactive from these same original atoms' times.
No new relative-view record is introduced.
This constructs the actual candidate and its geometry, not a history oracle,
arbitrary-candidate uniqueness, a zero-layer first-band reduction, or a
fixed-root AE statement. A query collision remains outside the strict set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Every positive prescribed band has the actual strict-prefix geometry
and exact Footnote-6 clipped layers over ONE generic physical initial set. -/
theorem ae_actualReduction_positiveBand_prefixGeometry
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
          InPrescribedLayerBand ell tau.1 query →
          query ≤ associatedTransportTime data tau.1 →
          ∃ candidate : PrescribedCMoleculeReductionCandidate epsilon
              (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query,
            candidate.data.layers.bounds.ellHi = ell ∧
              ∃ lines : Definition317PositiveCandidateLineRealization labels candidate,
              ∃ atoms : AtomSubmoleculeRealization data candidate.data (r.completedBefore query),
                (∀ atom : RetainedSubmoleculeAtom data (r.completedBefore query),
                  (candidate.data.layers.atomLayer (atoms.atomEquiv atom)).1 =
                    min ell (data.layers.atomLayer atom.1).1) ∧
                (∀ line : AtomIncidentTargetLine candidate.data,
                  lines.lineEquiv line.1 = atoms.lineSource line) := by
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      wellFormed.linePathWellFormed presentations hd he tau] with initial generic
  intro gamma r initialized labelEq query ell positive band queryBound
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
  have completed : Finset.univ.filter (fun atom : data.incidence.Atom =>
      state.2 atom < (query : ℝ)) = r.completedBefore query := by
    simp only [state, times, AssociatedTopologicalReduction.completedBefore, NNReal.coe_lt_coe]
  let property (history : TrajectoryHistory d data.incidence.lineCount query) : Prop :=
    ∃ candidate : PrescribedCMoleculeReductionCandidate epsilon
        (historyFreeContinuation history) tau.1 query,
      candidate.data.layers.bounds.ellHi = ell ∧
        ∃ lines : Definition317PositiveCandidateLineRealization labels candidate,
        ∃ atoms : AtomSubmoleculeRealization data candidate.data (r.completedBefore query),
          (∀ atom : RetainedSubmoleculeAtom data (r.completedBefore query),
            (candidate.data.layers.atomLayer (atoms.atomEquiv atom)).1 =
              min ell (data.layers.atomLayer atom.1).1) ∧
          (∀ line : AtomIncidentTargetLine candidate.data,
            lines.lineEquiv line.1 = atoms.lineSource line)
  have constructed : property (restrictTrajectory assembly query) := by
    dsimp only [property]
    rw [← completed]
    refine ⟨wellFormed.definition73OriginalTargetPrefixPrescribedCandidate
      onlyC firstLayer labels presentations tau he state regular domain injective query
        r.dimension_at_least_two ell positive band, rfl,
      wellFormed.definition73OriginalTargetPrefixPrescribedCandidate_lineRealization
        onlyC firstLayer labels presentations tau he state regular domain injective query
          r.dimension_at_least_two ell positive band,
      wellFormed.definition73OriginalTargetPrefixSubmoleculeRealization
        onlyC firstLayer labels presentations tau he state regular domain injective query
          full ell positive, ?_, ?_⟩
    · exact wellFormed.definition73OriginalTargetPrefixSubmoleculeRealization_clippedLayer
        onlyC firstLayer labels presentations tau he state regular domain injective query
          full ell positive band
    · intro line
      rfl
  exact (congrArg property historyEq).mp constructed

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
