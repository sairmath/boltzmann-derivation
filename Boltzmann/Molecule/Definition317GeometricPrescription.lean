module

public import Boltzmann.Molecule.CompletedPrescribedReduction
public import Boltzmann.Molecule.GoverningSoundness
public import Boltzmann.Molecule.HistoryFreeContinuation

/-!
# The geometric history predicate of Definition 3.17

Locked source: Definitions 3.8--3.9 and 3.17, including Footnote 6,
arXiv:2408.07818v3, pp.28--30. This uses the authorized partial first
layer and the literal incoming-history continuation. A relative witness
contains the EXISTING full geometric reduction, all-particle line map and
induced atom/edge/port realization. Its atom layers are exactly the original
local layers. Definition 8.1(3)'s induced subset retains each original
atom's layer; it does not move future atoms into the current last layer.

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

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Relative geometry with the corrected Footnote-6 convention. The
induced incidence and original atom layers are inherited exactly.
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
      (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1
  atomIncidentLine_map : ∀ line : AtomIncidentTargetLine candidate.data,
    lineRealization.lineEquiv line.1 = submoleculeRealization.lineSource line

/-- Exact layer inheritance excludes every future-layer alias, for every
relative witness admitted by the actual geometric gate. -/
theorem CompletedPrescribedCandidateSubmoleculeRealization.retained_localLayer_le
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (atom : RetainedSubmoleculeAtom ambient completed) :
    (ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1 ≤
      candidate.data.layers.bounds.ellHi := by
  rw [← relative.atomLayer_map atom]
  exact (candidate.data.layers.atomLayer (relative.submoleculeRealization.atomEquiv atom)).le_upper

/-- The earlier clipped readback follows from exact inheritance because
the clamp is inactive. The former wider predicate is not asserted equivalent. -/
theorem CompletedPrescribedCandidateSubmoleculeRealization.atomLayer_map_clipped
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (atom : RetainedSubmoleculeAtom ambient completed) :
    (candidate.data.layers.atomLayer (relative.submoleculeRealization.atomEquiv atom)).1 =
      min candidate.data.layers.bounds.ellHi
        ((ambient.layers.atomLayer atom.1).1 - ambient.layers.bounds.ellLo + 1) := by
  rw [min_eq_right (relative.retained_localLayer_le atom)]
  exact relative.atomLayer_map atom

/-- Keep an existing positive-band candidate with every geometric map
unchanged. Both APIs use the same corrected physical-layer convention. -/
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

/-- The original exact relative certificate supplies the corrected
geometric gate with all incidence, line and layer maps unchanged. -/
def Definition317PositiveCandidateSubmoleculeRealization.toCompleted
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau terminal : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : PrescribedCMoleculeReductionCandidate epsilon gamma tau terminal}
    {completed : AtomSubmolecule ambient}
    (relative : Definition317PositiveCandidateSubmoleculeRealization labels candidate completed) :
    CompletedPrescribedCandidateSubmoleculeRealization labels candidate.toCompleted completed where
  lineRealization := relative.lineRealization.toCompleted
  submoleculeRealization := relative.submoleculeRealization
  ambientLowestLayerPositive := relative.ambientLowestLayerPositive
  atomLayer_map := by
    intro atom
    have inherited := relative.atomLayer_map atom
    have lowest := relative.ambientLowestLayerPositive
    have lower := (ambient.layers.atomLayer atom.1).lower_le
    change (candidate.data.layers.atomLayer (relative.submoleculeRealization.atomEquiv atom)).1 = _
    omega
  atomIncidentLine_map := relative.atomIncidentLine_map

/-- A genuine completed positive candidate necessarily has positive query
time. This does not force a colliding first-band history to be empty. -/
theorem CompletedPrescribedTopologicalReduction.terminal_pos
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal) :
    0 < terminal := by
  exact reduction.terminal_in_band.terminal_pos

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
