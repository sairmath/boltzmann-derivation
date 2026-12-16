module

public import Boltzmann.HardSphere.Section5ActualReductionReplayView
public import Boltzmann.Molecule.Section5ActualReductionCollisionGate

/-!
# A total actual-history governing rule constructed from finite replay

Source boundary: Definition 3.17, arXiv:2408.07818v3, p.30. This is an
explicit finite-replay rule on the existing AdmissibleHistory carrier,
not an instance of the unresolved geometric prefix-reduction oracle.
The predicate asks for a regular extension of EXACTLY the supplied history
whose actual finite replay decision is true. Closed-history independence
proves that every such extension gives the same decision. Histories with
no regular extension receive false, with no assertion that this exceptional
domain is empty or null.

For a genuine C-only associated reduction on its original window, the
constructed rule equals its actual completedBefore gate. Combining the
proved physical collision gate yields its original non-strict collision
law on the same window. This is NOT a global dynamics-existence theorem,
Footnote-6 layer construction, or a converse relative-prefix classification.
The outside branch means failure of actual finite replay only; identifying
that branch with the paper's literal relative reduction remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- A positive decision on a regular extension of the EXACT incoming
history. No selected extension or selected reduction is supplied. -/
def Section5CausalReplayGate
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (labels : NormalizedLineLabeling data.incidence)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair data.incidence.lineCount) : Prop :=
  ∃ gamma : RawTrajectory d data.incidence.lineCount,
    ∃ regular : RegularTrajectoryOn epsilon gamma query,
      restrictTrajectory gamma query = history.1 ∧
        regular.section5ReplayDecision labels pair = true

/-- Every regular extension of the supplied closed history computes the
same predicate, proved from actual event-word history invariance. -/
theorem section5CausalReplayGate_iff_regular
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling data.incidence)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (same : restrictTrajectory gamma query = history.1)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    Section5CausalReplayGate labels history pair ↔ regular.section5ReplayDecision labels pair = true := by
  constructor
  · rintro ⟨delta, otherRegular, otherSame, gate⟩
    have decisionEq :=
      TrajectoryPrefixEquivalent.section5ReplayDecision_eq (otherSame.trans same.symm)
        otherRegular regular labels pair
    exact decisionEq ▸ gate
  · exact fun gate => ⟨gamma, regular, same, gate⟩

/-- Total finite-replay Boolean on the original Definition-3.15 history
carrier, without a history-to-geometric-reduction oracle. -/
def section5CausalReplayGoverning
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (labels : NormalizedLineLabeling data.incidence) :
    ModifiedGoverningProperty d data.incidence.lineCount epsilon :=
  fun _query history pair => by
    classical
    exact decide (Section5CausalReplayGate labels history pair)

/-- Exact Boolean specification, including the explicit failure branch. -/
theorem section5CausalReplayGoverning_eq_true_iff
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (labels : NormalizedLineLabeling data.incidence)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    section5CausalReplayGoverning labels query history pair = true ↔
      Section5CausalReplayGate labels history pair := by
  classical
  simp [section5CausalReplayGoverning]

/-- The constructed governing rule computes the actual decision on EVERY
genuine regular history, not only almost everywhere. -/
theorem section5CausalReplayGoverning_actual_iff
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    section5CausalReplayGoverning labels query
        (admissibleHistoryOfTrajectory gamma regular.admissible query) pair = true ↔
      regular.section5ReplayDecision labels pair = true := by
  rw [section5CausalReplayGoverning_eq_true_iff]
  exact section5CausalReplayGate_iff_regular regular labels _ rfl pair

/-- No regular extension means false. No emptiness, nullity, or
regularity assertion is silently added for this explicit domain. -/
theorem section5CausalReplayGoverning_false_of_no_regular_extension
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (labels : NormalizedLineLabeling data.incidence)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (noExtension : ¬ ∃ gamma : RawTrajectory d data.incidence.lineCount,
      RegularTrajectoryOn epsilon gamma query ∧ restrictTrajectory gamma query = history.1) :
    section5CausalReplayGoverning labels query history pair = false := by
  classical
  have noGate : ¬ Section5CausalReplayGate labels history pair := by
    rintro ⟨gamma, regular, same, _decision⟩
    exact noExtension ⟨gamma, regular, same⟩
  simp [section5CausalReplayGoverning, noGate]

/-- On a genuine C-only reduction's original window, the total rule
equals the actual strictly-completed atom gate, without a matching premise. -/
theorem section5CausalReplayGoverning_actualReduction_iff
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {tau query : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (queryBound : query ≤ associatedTransportTime data tau)
    (onlyC : data.IsCMolecule)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    section5CausalReplayGoverning reduction.lineParticleEquiv query
        (admissibleHistoryOfTrajectory gamma regular.admissible query) pair = true ↔
      MoleculePrescribedGate data reduction.lineParticleEquiv
        (reduction.completedBefore query) pair := by
  classical
  rw [section5CausalReplayGoverning_actual_iff regular reduction.lineParticleEquiv pair,
    reduction.section5ReplayDecision_eq_completedBefore regular queryBound onlyC]
  simp only [decide_eq_true_eq]

/-- An actual C-reduction satisfies the ORIGINAL NONSTRICT physical
collision law for the total causal finite-replay rule at every regular
query in its ORIGINAL associated window. This is not flow existence. -/
theorem section5CausalReplayGoverning_actualReduction_collision_iff
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {tau query : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (queryBound : query ≤ associatedTransportTime data tau)
    (onlyC : data.IsCMolecule)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    ParticlePairCollisionAt epsilon gamma query pair ↔
      ParticlePairPrecollisionalAt epsilon gamma query pair ∧
        section5CausalReplayGoverning reduction.lineParticleEquiv query
          (admissibleHistoryOfTrajectory gamma regular.admissible query) pair = true := by
  rw [section5CausalReplayGoverning_actualReduction_iff reduction regular queryBound onlyC pair]
  exact reduction.section5_particlePairCollision_iff_completedBeforeGate query queryBound pair

end
end Boltzmann.HardSphere
