module

public import Boltzmann.Molecule.Section15PrescribedHistoryGoverning
public import Boltzmann.HardSphere.Section5CausalReplayGoverning

/-!
# Identify the two existing finite prescribed-history implementations

The Chapter-5 relational replay and Section-15 deterministic consumption
use the same original next-atom gate and unordered physical pairs. Their
successful completed subsets and their failure branches coincide. Their
actual strict chronological word definitions are definitionally identical.
Consequently the two existing TOTAL computed history governing properties
are equal, including histories with no finite regular extension.

This reconciles existing implementations so the actual Chapter-5 transport
and dynamics consumers can be reused. It does not identify either computed
rule with the separate geometric Definition-3.17 oracle or change that
oracle's layer convention. No new dynamics, word acceptance, finite-history
existence or relative-reduction premise is supplied.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Deterministic success is exactly the existing relational replay from
ANY completed subset, keeping the whole original word and final atom set. -/
theorem section15PrescribedWordConsume_eq_some_iff_replay
    {data : MoleculeData} (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (completed final : AtomSubmolecule data)
    (word : List (DistinctParticlePair data.incidence.lineCount)) :
    section15PrescribedWordConsume labels completed word = some final ↔
      Section5PrescribedAtomReplay data labels completed word final := by
  constructor
  · induction word generalizing completed with
    | nil =>
        intro success
        have same : completed = final := Option.some.inj success
        subst final
        exact .nil completed
    | cons pair rest ih =>
        intro success
        by_cases gate : MoleculePrescribedGate data labels completed pair
        · rw [section15PrescribedWordConsume_cons,
            section15PrescribedWordStep, dite_eq_left gate] at success
          exact .cons pair gate.choose gate.choose_spec.1 gate.choose_spec.2
            (ih _ success)
        · simp [section15PrescribedWordConsume_cons,
            section15PrescribedWordStep, gate] at success
  · intro replay
    induction replay with
    | nil => rfl
    | cons pair atom ready intersects _rest ih =>
        rw [section15PrescribedWordConsume_cons_enabled labels wf _ pair _ atom ready intersects]
        exact ih

/-- The existing total view has exactly the computed Option state, with
failed matching still outsideAmbient rather than an empty success. -/
theorem section5FiniteReplayView_eq_section15PrescribedWordState
    {data : MoleculeData} (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (word : List (DistinctParticlePair data.incidence.lineCount)) :
    section5FiniteReplayView data labels word =
      (section15PrescribedWordState labels word).elim
        CMoleculePrefixReductionView.outsideAmbient CMoleculePrefixReductionView.submolecule := by
  cases result : section15PrescribedWordState labels word with
  | none =>
      apply (section5FiniteReplayView_eq_outside_iff data labels word).mpr
      rintro ⟨completed, replay⟩
      have success := (section15PrescribedWordConsume_eq_some_iff_replay wf labels ∅ completed word).mpr replay
      change section15PrescribedWordState labels word = some completed at success
      rw [result] at success
      cases success
  | some completed =>
      apply (section5FiniteReplayView_eq_submolecule_iff wf.linePathWellFormed labels word completed).mpr
      exact (section15PrescribedWordConsume_eq_some_iff_replay wf labels ∅ completed word).mp result

/-- Actual finite-history decisions use the very same strict physical
word and matching state; repeated pairs and terminal incoming germs stay. -/
theorem section5ReplayDecision_eq_true_iff_section15PrescribedWordState
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (wf : data.WellFormed) (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    regular.section5ReplayDecision labels pair = true ↔
      ∃ completed : AtomSubmolecule data,
        section15PrescribedWordState labels regular.section15PrescribedPhysicalWord = some completed ∧
          MoleculePrescribedGate data labels completed pair := by
  rw [RegularTrajectoryOn.section5ReplayDecision, decide_eq_true_eq,
    RegularTrajectoryOn.section5ReplayView,
    section5FiniteReplayView_eq_section15PrescribedWordState wf labels]
  change MoleculePrescribedGateForReductionView data labels
    ((section15PrescribedWordState labels regular.section15PrescribedPhysicalWord).elim
      CMoleculePrefixReductionView.outsideAmbient CMoleculePrefixReductionView.submolecule) pair ↔ _
  cases result : section15PrescribedWordState labels regular.section15PrescribedPhysicalWord <;>
    simp [MoleculePrescribedGateForReductionView]

/-- Equality of the two TOTAL computed governing properties. The original
geometric Definition-3.17 oracle is deliberately not part of this equality. -/
theorem section15PrescribedHistoryGoverning_eq_section5CausalReplayGoverning
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence) :
    section15PrescribedHistoryGoverning (d := d) (epsilon := epsilon) labels =
      section5CausalReplayGoverning labels := by
  funext query history pair
  by_cases finite : ∃ gamma : RawTrajectory d data.incidence.lineCount,
      ∃ _regular : RegularTrajectoryOn epsilon gamma query,
        restrictTrajectory gamma query = history.1
  · obtain ⟨gamma, regular, same⟩ := finite
    apply Bool.eq_iff_iff.mpr
    rw [section15PrescribedHistoryGoverning_regular_iff labels regular history same,
      section5CausalReplayGoverning_eq_true_iff,
      section5CausalReplayGate_iff_regular regular labels history same,
      section5ReplayDecision_eq_true_iff_section15PrescribedWordState wf regular labels]
  · have noState := section15PrescribedHistoryState_eq_none_of_no_regular_extension labels history finite
    have noReplay := section5CausalReplayGoverning_false_of_no_regular_extension labels history pair
      (by rintro ⟨gamma, regular, same⟩; exact finite ⟨gamma, regular, same⟩)
    rw [noReplay, section15PrescribedHistoryGoverning, noState]

end
end Boltzmann.Molecule
