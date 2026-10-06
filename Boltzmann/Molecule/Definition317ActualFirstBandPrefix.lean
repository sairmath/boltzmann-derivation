module

public import Boltzmann.Molecule.Definition317FirstBandPrefixGeometry
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore

/-!
# Actual first-band geometry over one physical-initial conull set

The completed Footnote-6 convention preserves a single partial first layer
for positive queries at or before tau. The actual incoming continuation has
a genuine complete reduction, on every original physical particle. Its
actual event carrier is exactly completedBefore query. Original strict
time windows force each retained atom to have original layer one, so the
strong un-clipped atom-layer identity holds throughout the first band.

The initial conull set precedes all actual reductions and all first-band
queries. Source fullness is not required. No collision geometry, target candidate, clock alignment, fixed-root
exceptional-set removal or history-oracle acceptance is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal

/-- At global time zero the strict completed set is empty, independently
of the partial-first-layer convention used at positive queries. -/
@[simp] theorem completedBefore_zero
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    r.completedBefore 0 = ∅ := by
  classical
  ext atom
  simp [completedBefore]

end Boltzmann.Molecule.AssociatedTopologicalReduction

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The partial first layer has complete actual geometry and exact original
atom layers, over one original full-configuration conull set. -/
theorem ae_actualReduction_firstBand_prefixGeometry
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (wellFormed : data.WellFormed) (onlyC : data.IsCMolecule)
    (firstLayer : data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ (query : ℝ≥0), 0 < query → query ≤ tau.1 →
          query ≤ associatedTransportTime data tau.1 →
          ∃ candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
              (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query,
            candidate.data.layers.bounds.ellHi = 1 ∧
              ∃ _ : CompletedPrescribedCandidateLineRealization labels candidate,
              ∃ atoms : candidate.data.incidence.Atom ≃
                  RetainedSubmoleculeAtom data (r.completedBefore query),
                (∀ atom : candidate.data.incidence.Atom,
                  (candidate.data.layers.atomLayer atom).1 =
                    (data.layers.atomLayer (atoms atom).1).1) ∧
                (∀ atom : candidate.data.incidence.Atom,
                  candidate.reduction.events.eventTime atom = r.events.eventTime (atoms atom).1) := by
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      wellFormed.linePathWellFormed presentations hd he tau] with initial generic
  intro gamma r initialized labelEq query queryPos beforeGrid queryBound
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
    ∃ candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
        (historyFreeContinuation history) tau.1 query,
      candidate.data.layers.bounds.ellHi = 1 ∧
        ∃ _ : CompletedPrescribedCandidateLineRealization labels candidate,
        ∃ atoms : candidate.data.incidence.Atom ≃
            RetainedSubmoleculeAtom data (r.completedBefore query),
          (∀ atom : candidate.data.incidence.Atom,
            (candidate.data.layers.atomLayer atom).1 =
              (data.layers.atomLayer (atoms atom).1).1) ∧
          (∀ atom : candidate.data.incidence.Atom,
            candidate.reduction.events.eventTime atom = r.events.eventTime (atoms atom).1)
  have constructed : property (restrictTrajectory assembly query) := by
    dsimp only [property]
    rw [← completed]
    let candidate := wellFormed.firstBandOriginalTargetPrefixCandidate
      onlyC firstLayer labels presentations tau he state regular domain injective query
        r.dimension_at_least_two queryPos beforeGrid
    let originalAtoms := wellFormed.definition73OriginalTargetPrefixAtomEquiv
      onlyC firstLayer labels presentations tau he state regular domain injective query
    let atoms : candidate.data.incidence.Atom ≃
        RetainedSubmoleculeAtom data (Finset.univ.filter (fun atom => state.2 atom < (query : ℝ))) :=
      originalAtoms.trans (Equiv.subtypeEquivRight (fun _ => by simp))
    refine ⟨candidate, rfl,
      wellFormed.firstBandOriginalTargetPrefixCandidate_lineRealization
        onlyC firstLayer labels presentations tau he state regular domain injective query
          r.dimension_at_least_two queryPos beforeGrid, atoms, ?_, ?_⟩
    · intro atom
      have bounded : (data.layers.atomLayer (atoms atom).1).1 ≤ 1 :=
        definition73RealAssociatedTimeDomain_retainedLayer_le_of_query_le_grid
          tau state.2 domain 1 query (by simpa using beforeGrid)
          (atoms atom).1 (Finset.mem_filter.mp (atoms atom).2).2
      have originalPositive : 1 ≤ (data.layers.atomLayer (atoms atom).1).1 := by
        simpa only [firstLayer] using (data.layers.atomLayer (atoms atom).1).lower_le
      have originalOne : (data.layers.atomLayer (atoms atom).1).1 = 1 := by omega
      rw [originalOne]
      exact Nat.le_antisymm (candidate.data.layers.atomLayer atom).le_upper
        (candidate.data.layers.atomLayer atom).lower_le
    · intro atom
      change (wellFormed.firstBandOriginalTargetPrefixReduction onlyC firstLayer labels presentations
        tau he state regular domain injective query r.dimension_at_least_two queryPos beforeGrid
          ).events.eventTime atom = _
      rw [MoleculeData.WellFormed.firstBandOriginalTargetPrefixReduction_eventTime]
      apply Subtype.ext
      have clock := wellFormed.definition73OriginalTargetPrefixAtomEquiv_time
        onlyC firstLayer labels presentations tau he state regular domain injective query atom
      change r.absoluteClockAtomTimes (originalAtoms atom).1 = _ at clock
      rw [times] at clock
      exact clock.symm
  exact (congrArg property historyEq).mp constructed

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
