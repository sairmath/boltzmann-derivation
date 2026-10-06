module

public import Boltzmann.HardSphere.Section15PrescribedWordHistory

/-!
# A total history-based prescribed rule computed from the actual finite word

Source: arXiv:2408.07818v3, Definitions 3.15 and 3.17.
The closed history, not a supplied outcome, determines the original
finite collision word and its deterministic matching computation. The
proved strict-history word equality makes every finite regular extension
give the same result. Failed matching and absence of a finite regular
extension return none; neither is silently replaced by empty acceptance.

This constructs a genuine causal Boolean on the existing governing
property carrier. It does not assert all admissible histories are finite,
identify the legacy zeroLayer_empty oracle, resolve Footnote 6's first-band
annotation, or assert a selected-flow/indicator theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical HardSphere
open scoped NNReal

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  (labels : NormalizedLineLabeling data.incidence)

/-- Compute the original atom set from a finite regular extension of
precisely this history. All such choices agree, including failed matching. -/
def section15PrescribedHistoryState {query : ℝ≥0}
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query) :
    Option (AtomSubmolecule data) :=
  if finite : ∃ gamma : RawTrajectory d data.incidence.lineCount,
      ∃ _regular : RegularTrajectoryOn epsilon gamma query,
        restrictTrajectory gamma query = history.1 then
    section15PrescribedWordState labels finite.choose_spec.choose.section15PrescribedPhysicalWord
  else none

/-- Every actual finite extension reads the same computed relative view;
no chosen extension, successful match, or terminal noncollision is assumed. -/
theorem section15PrescribedHistoryState_eq_regular
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (same : restrictTrajectory gamma query = history.1) :
    section15PrescribedHistoryState labels history =
      section15PrescribedWordState labels regular.section15PrescribedPhysicalWord := by
  have finite : ∃ gamma : RawTrajectory d data.incidence.lineCount,
      ∃ regular : RegularTrajectoryOn epsilon gamma query,
        restrictTrajectory gamma query = history.1 := ⟨gamma, regular, same⟩
  rw [section15PrescribedHistoryState, dite_eq_left finite]
  exact TrajectoryPrefixEquivalent.section15PrescribedWordState_eq
    (finite.choose_spec.choose_spec.trans same.symm) finite.choose_spec.choose regular labels

/-- No finite-extension theorem is hidden in the total definition. -/
theorem section15PrescribedHistoryState_eq_none_of_no_regular_extension
    {query : ℝ≥0} (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (noExtension : ¬ ∃ gamma : RawTrajectory d data.incidence.lineCount,
      ∃ _regular : RegularTrajectoryOn epsilon gamma query,
        restrictTrajectory gamma query = history.1) :
    section15PrescribedHistoryState labels history = none := by
  rw [section15PrescribedHistoryState, dite_eq_right noExtension]

/-- Total Boolean from the computed actual history and the original
next-atom gate. Failed or non-finite matching disables the pair. -/
def section15PrescribedHistoryGoverning :
    ModifiedGoverningProperty d data.incidence.lineCount epsilon :=
  fun _query history pair =>
    match section15PrescribedHistoryState labels history with
    | none => false
    | some completed => decide (MoleculePrescribedGate data labels completed pair)

theorem section15PrescribedHistoryGoverning_eq_true_iff
    {query : ℝ≥0} (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    section15PrescribedHistoryGoverning labels query history pair = true ↔
      ∃ completed : AtomSubmolecule data,
        section15PrescribedHistoryState labels history = some completed ∧
          MoleculePrescribedGate data labels completed pair := by
  cases matched : section15PrescribedHistoryState labels history with
  | none => simp [section15PrescribedHistoryGoverning, matched]
  | some completed => simp [section15PrescribedHistoryGoverning, matched]

/-- The Boolean's actual value is exactly the finite-word test on EVERY
regular history, with no AE-to-pointwise specialization. -/
theorem section15PrescribedHistoryGoverning_regular_iff
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (same : restrictTrajectory gamma query = history.1)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    section15PrescribedHistoryGoverning labels query history pair = true ↔
      ∃ completed : AtomSubmolecule data,
        section15PrescribedWordState labels regular.section15PrescribedPhysicalWord = some completed ∧
          MoleculePrescribedGate data labels completed pair := by
  rw [section15PrescribedHistoryGoverning_eq_true_iff,
    section15PrescribedHistoryState_eq_regular labels regular history same]

end
end Boltzmann.Molecule
