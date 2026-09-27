import Boltzmann.Molecule.CompletedPrescribedReduction
import Boltzmann.Molecule.GoverningSoundness
import Boltzmann.Molecule.HistoryFreeContinuation

/-!
# The geometric history predicate of Definition 3.17

Locked source: Definitions 3.8--3.9 and 3.17, including Footnote 6,
arXiv:2408.07818v3, pp.28--30. This uses the authorized partial first
layer and the literal incoming-history continuation. A relative witness
contains the EXISTING full geometric reduction, all-particle line map and
induced atom/edge/port realization. Its atom layers are the original local
layers clipped only at the candidate's final layer.

The predicate ranges over every geometric relative witness. In particular
it does not impose descendant closure on an arbitrary input history, or
equate geometric failure with failure of the time-blind enabled-atom replay.
No uniqueness of embeddings, initial links or complete molecule data is
assumed. The zero query has the empty strict history. Positive candidates
cannot occur there, by their own band and positive width requirements.

This defines the actual history property; it is not an existence or
uniqueness theorem for relative reductions. Constructing witnesses and
comparing the resulting dynamics with replay are separate theorems.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Relative geometry with the completed Footnote-6 convention. The
induced incidence is unchanged; only the last displayed layer is clipped.
The original lowest layer is translated to local layer one. -/
structure CompletedPrescribedCandidateSubmoleculeRealization
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    (labels : NormalizedLineLabeling ambient.incidence)
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal)
    (completed : AtomSubmolecule ambient) where
  lineRealization : CompletedPrescribedCandidateLineRealization labels candidate
  submoleculeRealization : AtomSubmoleculeRealization ambient candidate.data completed
  ambientLowestLayerPositive : 1 ≤ ambient.layers.bounds.ellLo
  atomLayer_map : ∀ atom : RetainedSubmoleculeAtom ambient completed,
    (candidate.data.layers.atomLayer (submoleculeRealization.atomEquiv atom)).1 =
      min candidate.data.layers.bounds.ellHi
        ((ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1)
  atomIncidentLine_map : ∀ line : AtomIncidentTargetLine candidate.data,
    lineRealization.lineEquiv line.1 = submoleculeRealization.lineSource line

/-- Keep an existing positive-band candidate with every geometric map
unchanged. The wider convention also admits the partial first layer. -/
def PrescribedCMoleculeReductionCandidate.toCompleted
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (candidate : PrescribedCMoleculeReductionCandidate epsilon gamma tau terminal) :
    CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal where
  data := candidate.data
  isCMolecule := candidate.isCMolecule
  reduction := candidate.reduction.toCompleted

/-- The original all-line realization survives the unchanged maps. -/
def Definition317PositiveCandidateLineRealization.toCompleted
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : PrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    (lines : Definition317PositiveCandidateLineRealization labels candidate) :
    CompletedPrescribedCandidateLineRealization labels candidate.toCompleted where
  lineEquiv := lines.lineEquiv
  particleLabel_map := lines.particleLabel_map

/-- A genuine completed positive candidate necessarily has positive query
time. This does not force a colliding first-band history to be empty. -/
theorem CompletedPrescribedTopologicalReduction.terminal_pos
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal) :
    0 < terminal := by
  rcases reduction.terminal_in_band with band | first
  · have highest : 1 ≤ data.layers.bounds.ellHi := by
      rw [← reduction.firstLayer_eq_one]
      exact data.layers.bounds.nonempty
    have positive : 0 < (data.layers.bounds.ellHi : ℝ≥0) := by
      exact_mod_cast (Nat.zero_lt_one.trans_le highest)
    exact (mul_pos positive reduction.tau_pos).trans_le band.1
  · exact first.2.1

/-- The literal relative C-prefix relation on a supplied closed history.
At a positive time the witness is full geometry, never a replay flag.
No descendant-closure condition is added to the original subset test. -/
def Definition317GeometricPrefix
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence) {terminal : ℝ≥0}
    (history : TrajectoryHistory d data.incidence.lineCount terminal)
    (completed : AtomSubmolecule data) : Prop :=
  (terminal = 0 ∧ completed = ∅) ∨
    ∃ candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
        (historyFreeContinuation history) tau terminal,
      Nonempty (CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)

/-- At zero only the empty strict prefix is possible; positive reduction
candidates are ruled out by their geometric band, not by an oracle field. -/
theorem definition317GeometricPrefix_zero_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence)
    (history : TrajectoryHistory d data.incidence.lineCount 0)
    (completed : AtomSubmolecule data) :
    Definition317GeometricPrefix (epsilon := epsilon) tau labels history completed ↔
      completed = ∅ := by
  constructor
  · rintro (⟨_, empty⟩ | ⟨candidate, _⟩)
    · exact empty
    · exact False.elim ((lt_irrefl 0) candidate.reduction.terminal_pos)
  · exact fun empty => Or.inl ⟨rfl, empty⟩

/-- Definition 3.17 evaluated on actual incoming-history geometry.
Existence of a matching completed subset and the ORIGINAL next-atom gate
are both required. Failure of every such witness gives false. -/
def definition317GeometricGoverning
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence) :
    ModifiedGoverningProperty d data.incidence.lineCount epsilon :=
  fun _terminal history pair => by
    classical
    exact decide (∃ completed,
      Definition317GeometricPrefix (epsilon := epsilon) tau labels history.1 completed ∧
        MoleculePrescribedGate data labels completed pair)

/-- Exact geometric acceptance, including all original layer and incidence
obligations carried by the prefix predicate. -/
theorem definition317GeometricGoverning_eq_true_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence) (terminal : ℝ≥0)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon terminal)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    definition317GeometricGoverning tau labels terminal history pair = true ↔
      ∃ completed, Definition317GeometricPrefix (epsilon := epsilon) tau labels history.1 completed ∧
        MoleculePrescribedGate data labels completed pair := by
  classical
  simp only [definition317GeometricGoverning, decide_eq_true_eq]

/-- Geometric rejection quantifies over EVERY relative candidate. In
particular it is independent of choosing a candidate or a future germ. -/
theorem definition317GeometricGoverning_eq_false_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence) (terminal : ℝ≥0)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon terminal)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    definition317GeometricGoverning tau labels terminal history pair = false ↔
      ∀ completed, Definition317GeometricPrefix (epsilon := epsilon) tau labels history.1 completed →
        ¬ MoleculePrescribedGate data labels completed pair := by
  classical
  simp only [definition317GeometricGoverning, decide_eq_false_iff_not, not_exists, not_and]

/-- The initial decision is the original gate on the empty strict
history, including when the initial state is pre-collisional. -/
theorem definition317GeometricGoverning_zero_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (tau : ℝ≥0)
    (labels : NormalizedLineLabeling data.incidence)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon 0)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    definition317GeometricGoverning tau labels 0 history pair = true ↔
      MoleculePrescribedGate data labels ∅ pair := by
  rw [definition317GeometricGoverning_eq_true_iff]
  simp only [definition317GeometricPrefix_zero_iff, exists_eq_left]

/-- Equal closed histories have the same geometric classification even
when their future trajectories differ. The definition uses the same
literal incoming continuation on both sides. -/
theorem TrajectoryPrefixEquivalent.definition317GeometricPrefix_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {gamma delta : RawTrajectory d data.incidence.lineCount}
    (same : TrajectoryPrefixEquivalent terminal gamma delta)
    (labels : NormalizedLineLabeling data.incidence) (completed : AtomSubmolecule data) :
    Definition317GeometricPrefix (epsilon := epsilon) tau labels
        (restrictTrajectory gamma terminal) completed ↔
      Definition317GeometricPrefix (epsilon := epsilon) tau labels
        (restrictTrajectory delta terminal) completed := by
  rw [same]

end
end Boltzmann.Molecule
