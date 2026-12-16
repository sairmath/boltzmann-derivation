module

public import Boltzmann.Molecule.Section5PrescribedReplayNaturality

/-!
# A total causal view constructed from actual finite prescribed replay

Source: Definition 3.17's completed-submolecule test, arXiv:2408.07818v3,
p.30. This view is constructed from the actual finite physical-pair word.
Successful replay selects its proved unique completed subset; otherwise
the result is outsideAmbient. Both branches have exact characterizations.
For regular trajectories, equal incoming histories give the same view
and governing decision, without ANY supplied selector or oracle relation.

This does not inhabit UniqueCMoleculePrefixReductionOracle: identification
with the Footnote-6 relative geometric reduction remains separate, and its
legacy zero-layer requirement is not silently replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
noncomputable section

/-- A total view computed from successful finite replay, with an explicit
outside branch for words that do not fit the original next-atom rule. -/
def section5FiniteReplayView (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence)
    (word : List (DistinctParticlePair data.incidence.lineCount)) :
    CMoleculePrefixReductionView data := by
  classical
  exact if success : ∃ completed, Section5PrescribedAtomReplay data labels ∅ word completed
    then .submolecule (Classical.choose success) else .outsideAmbient

/-- The selected completed subset is exactly any successful actual replay.
The converse also holds; no arbitrary view relation is introduced. -/
theorem section5FiniteReplayView_eq_submolecule_iff
    {data : MoleculeData} (path : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (word : List (DistinctParticlePair data.incidence.lineCount))
    (completed : AtomSubmolecule data) :
    section5FiniteReplayView data labels word = .submolecule completed ↔
      Section5PrescribedAtomReplay data labels ∅ word completed := by
  classical
  unfold section5FiniteReplayView
  split_ifs with success
  · constructor
    · intro same
      have completedEq := CMoleculePrefixReductionView.submolecule.inj same
      exact completedEq ▸ Classical.choose_spec success
    · intro replay
      exact congrArg CMoleculePrefixReductionView.submolecule
        ((Classical.choose_spec success).final_eq path replay)
  · constructor
    · intro impossible
      cases impossible
    · intro replay
      exact False.elim (success ⟨completed, replay⟩)

/-- Outside is equivalent to failure of every genuine finite replay. -/
theorem section5FiniteReplayView_eq_outside_iff
    (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence)
    (word : List (DistinctParticlePair data.incidence.lineCount)) :
    section5FiniteReplayView data labels word = .outsideAmbient ↔
      ¬ ∃ completed, Section5PrescribedAtomReplay data labels ∅ word completed := by
  classical
  unfold section5FiniteReplayView
  split_ifs with success
  · exact iff_of_false (by intro impossible; cases impossible) (not_not.mpr success)
  · exact iff_of_true rfl success

/-- At a successful replay the actual existing reduction-view gate is
the actual next-atom gate on the uniquely determined completed subset. -/
theorem section5FiniteReplayView_gate_iff_of_replay
    {data : MoleculeData} (path : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    {word : List (DistinctParticlePair data.incidence.lineCount)}
    {completed : AtomSubmolecule data}
    (replay : Section5PrescribedAtomReplay data labels ∅ word completed)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    MoleculePrescribedGateForReductionView data labels
        (section5FiniteReplayView data labels word) pair ↔
      MoleculePrescribedGate data labels completed pair := by
  rw [(section5FiniteReplayView_eq_submolecule_iff path labels word completed).mpr replay]
  rfl

end
end Boltzmann.Molecule

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The total view of the ACTUAL strict collision word, including incoming
query values and zero-time collisions when they precede the query. -/
def RegularTrajectoryOn.section5ReplayView
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling data.incidence) :
    CMoleculePrefixReductionView data :=
  section5FiniteReplayView data labels regular.section5DistinctCollisionWord

/-- Extension independence of the constructed view follows from equality
of the original chronological physical word, not from oracle coherence. -/
theorem TrajectoryPrefixEquivalent.section5ReplayView_eq
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma delta : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query)
    (labels : NormalizedLineLabeling data.incidence) :
    source.section5ReplayView labels = target.section5ReplayView labels := by
  unfold RegularTrajectoryOn.section5ReplayView
  rw [history.section5DistinctCollisionWord_eq source target]

/-- The actual Boolean next-atom decision built from finite history.
This definition does not use a supplied history-to-reduction oracle. -/
def RegularTrajectoryOn.section5ReplayDecision
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair data.incidence.lineCount) : Bool := by
  classical
  exact decide (MoleculePrescribedGateForReductionView data labels
    (regular.section5ReplayView labels) pair)

/-- The constructed decision sees only the actual incoming finite
history. No equality of future trajectories or selected views is assumed. -/
theorem TrajectoryPrefixEquivalent.section5ReplayDecision_eq
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma delta : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query)
    (labels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    source.section5ReplayDecision labels pair = target.section5ReplayDecision labels pair := by
  unfold RegularTrajectoryOn.section5ReplayDecision
  rw [history.section5ReplayView_eq source target labels]

end
end Boltzmann.HardSphere

