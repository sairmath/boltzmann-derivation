module

public import Boltzmann.Molecule.Definition73AllODeletionOriginalParticleCandidate
public import Boltzmann.Molecule.Definition73AssembledCompletedBeforeCollisionGate

/-!
# Actual all-O-deleted completed-before gate on original physical particles

Locked source: arXiv:2408.07818v3, COMPLETE Definitions 3.7--3.8,
3.10--3.11, 3.15--3.17 including Footnote 6, Definition 3.22,
Remark 3.24, Definition 7.3, Remark 7.4 and Proposition 7.5,
printed pages 27--30, 32--33 and 64--67.

The supplied genuine all-O deletion determines the actual C target, its
transported regular state, its constructed associated reduction and its
literal normalized physical labels. Target regularity, the whole strict
time domain, injective clocks and the common real clock origin are derived
from the original mixed C/O state. No target certificate is assumed.

The result compares actual collision with original precontact and the C
target's existing gate. It does not identify that gate with a raw mixed
gate, an oracle-selected view, a governing rule or a prescribed flow.
Original non-strict precontact remains present in the equivalence.

The source may have arbitrary mixed C/O kinds; no fullness hypothesis is
added when a genuine deletion is supplied. The existing reduction inputs
remain explicit: dimension at least two, lowest layer at least one,
positive diameter and width, whole strict D and separate clock injectivity.
Whole D is not a total chronological order. Empty target atom carriers and
atom-free lines are retained. This does not prove the complete physical
indicator recursion or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem lowestPositive_transport
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (hlowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ target.layers.bounds.ellLo := by
  induction deletion with
  | done => exact hlowest
  | step first _ ih =>
      apply ih
      simpa only [← first.bounds_eq] using hlowest

private theorem pairEvents_iff_of_count_trajectory
    {d count targetCount : ℕ} (counts : count = targetCount)
    {gamma : RawTrajectory d count} {delta : RawTrajectory d targetCount}
    (equal : ∀ time particle, gamma time particle = delta time (finCongr counts particle))
    (epsilon : ℝ) (query : ℝ≥0) (pair : DistinctParticlePair count) :
    (ParticlePairPrecollisionalAt epsilon gamma query pair ↔
      ParticlePairPrecollisionalAt epsilon delta query
        (mapDistinctLabelPair (finCongr counts) pair)) ∧
    (ParticlePairCollisionAt epsilon gamma query pair ↔
      ParticlePairCollisionAt epsilon delta query
        (mapDistinctLabelPair (finCongr counts) pair)) := by
  cases counts
  have pairReader : mapDistinctLabelPair (finCongr (rfl : count = count)) pair = pair := by
    apply Subtype.ext
    change Sym2.map id pair.1 = pair.1
    exact congrFun Sym2.map_id pair.1
  have trajectories : gamma = delta := by
    funext time particle
    exact equal time particle
  rw [pairReader, trajectories]
  exact ⟨Iff.rfl, Iff.rfl⟩

variable {source target : MoleculeData} {d : ℕ}
  (deletion : AllODeletion source target)
  (hd : 2 ≤ d) (hlowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence)
  (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
  (hregular : ∀ atom,
    state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
  (hD : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
  (hinjective : Function.Injective state.2)

/-- The actual C-target associated reduction is constructed entirely from
the original mixed state and the supplied genuine deletion. -/
def definition73AssembledAssociatedReductionOfOriginalState :
    let targetState := deletion.definition73RealAssociatedStateTransport state
    let targetShifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm targetState
    AssociatedTopologicalReduction target epsilon
      (deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
        (deletion.transportNormalizedLineLabeling labels) targetShifted.1 targetShifted.2)
      tau.1 :=
  deletion.target_wellFormed.definition73AssembledAssociatedReduction
    hd (lowestPositive_transport deletion hlowest)
    (deletion.transportNormalizedLineLabeling labels)
    deletion.target_wellFormed.definition73AtomBranchPresentationFamily
    tau hepsilon (deletion.definition73RealAssociatedStateTransport state)
    deletion.target_isCMolecule
    (deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
      presentations epsilon state hregular
      deletion.target_wellFormed.definition73AtomBranchPresentationFamily)
    (deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain tau state hD)
    (deletion.injective_definition73RealAssociatedStateTransport_times state hinjective)

/-- Collision on the ORIGINAL mixed inverse-clock assembly is exactly
original precontact together with the ACTUAL all-O C target's existing
completed-before gate. Every physical pair uses the literal finite-count
cast; no selected history-oracle view is substituted for this prefix. -/
theorem particlePairCollisionAt_definition73LocalClockAssembledTrajectory_iff_allOCompletedBeforeGate
    (query : ℝ≥0) (pair : DistinctParticlePair source.incidence.lineCount) :
    let sourceShifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let sourceTrajectory :=
      deletion.source_wellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels sourceShifted.1 sourceShifted.2
    let reduction := deletion.definition73AssembledAssociatedReductionOfOriginalState
      hd hlowest labels presentations tau hepsilon state hregular hD hinjective
    ParticlePairCollisionAt epsilon sourceTrajectory query pair ↔
      ParticlePairPrecollisionalAt epsilon sourceTrajectory query pair ∧
        MoleculePrescribedGate target (deletion.transportNormalizedLineLabeling labels)
          (reduction.completedBefore query)
          (mapDistinctLabelPair (finCongr deletion.lineCount_eq) pair) := by
  let sourceShifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
  let targetState := deletion.definition73RealAssociatedStateTransport state
  let targetShifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm targetState
  let sourceTrajectory :=
    deletion.source_wellFormed.linePathWellFormed.definition73AssembledTrajectory
      labels sourceShifted.1 sourceShifted.2
  let targetTrajectory :=
    deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
      (deletion.transportNormalizedLineLabeling labels) targetShifted.1 targetShifted.2
  have trajectories : (fun time particle =>
      targetTrajectory time (finCongr deletion.lineCount_eq particle)) = sourceTrajectory := by
    dsimp only [targetTrajectory, targetShifted, targetState, sourceTrajectory, sourceShifted]
    rw [deletion.definition73LocalClockOrigin_eq (tau.1 : ℝ)]
    exact deletion.definition73LocalClockAssembledTrajectory_eq
      labels presentations tau state hregular hD
  have events := pairEvents_iff_of_count_trajectory deletion.lineCount_eq
    (gamma := sourceTrajectory) (delta := targetTrajectory)
    (fun time particle => (congrFun (congrFun trajectories time) particle).symm)
    epsilon query pair
  have targetCriterion :=
    deletion.target_wellFormed.particlePairCollisionAt_definition73AssembledTrajectory_iff_completedBeforeGate
      hd (lowestPositive_transport deletion hlowest)
      (deletion.transportNormalizedLineLabeling labels)
      deletion.target_wellFormed.definition73AtomBranchPresentationFamily
      tau hepsilon targetState deletion.target_isCMolecule
      (deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
        presentations epsilon state hregular
        deletion.target_wellFormed.definition73AtomBranchPresentationFamily)
      (deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain tau state hD)
      (deletion.injective_definition73RealAssociatedStateTransport_times state hinjective)
      query (mapDistinctLabelPair (finCongr deletion.lineCount_eq) pair)
  exact events.2.trans (targetCriterion.trans (and_congr events.1.symm Iff.rfl))

end

end Boltzmann.Molecule.AllODeletion
