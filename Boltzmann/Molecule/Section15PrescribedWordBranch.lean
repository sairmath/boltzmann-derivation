module

public import Boltzmann.Molecule.ActualHistoryWordBranch
public import Boltzmann.Molecule.Section15PrescribedWordMatcher

/-!
# The actual prescribed matcher supplies the measurable word-rule branches

The original normalized labels send each actual line pair to its unordered
physical pair, preserving word order and repeated events. The existing
matcher computes the preceding completed atom set and the exact original
next-atom gate decides the next pair. Failed matching enables no pair.
The common history filter then supplies jointly measurable exact sources
and the unchanged actual branch's restricted-volume law.

No selected-flow partition, physical coverage or rigidity is asserted here.
Those must be proved before these local branches establish flow measurability.
The original geometric Definition-3.17 identification remains separate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere MeasureTheory
noncomputable section

/-- The original line word in its normalized physical unordered labels. -/
def section15PrescribedPhysicalWordOfLines {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}) :
    List (DistinctParticlePair data.incidence.lineCount) :=
  word.map fun pair => distinctParticlePair (labels pair.1.1) (labels pair.1.2)
    (labels.injective.ne pair.2)

/-- The SAME computed completed subset and original next-atom rule.
Unmatched words and equal line indices enable no collision pair. -/
def section15PrescribedLineWordEnabled {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence) : Definition73HistoryWordRule data.incidence :=
  fun past first second => ∃ different : first ≠ second, ∃ completed : AtomSubmolecule data,
    section15PrescribedWordState labels (section15PrescribedPhysicalWordOfLines labels past) = some completed ∧
      MoleculePrescribedGate data labels completed
        (distinctParticlePair (labels first) (labels second) (labels.injective.ne different))

/-- Exact next-pair specification, retaining the matcher's failure branch. -/
theorem section15PrescribedLineWordEnabled_iff {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (past : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
    (first second : data.incidence.Line) (different : first ≠ second) :
    section15PrescribedLineWordEnabled labels past first second ↔
      ∃ completed : AtomSubmolecule data,
        section15PrescribedWordState labels (section15PrescribedPhysicalWordOfLines labels past) = some completed ∧
          MoleculePrescribedGate data labels completed
            (distinctParticlePair (labels first) (labels second) (labels.injective.ne different)) := by
  constructor
  · rintro ⟨_different, completed, success, enabled⟩
    exact ⟨completed, success, enabled⟩
  · rintro ⟨completed, success, enabled⟩
    exact ⟨different, completed, success, enabled⟩

/-- The concrete computed prescribed rule supplies actual measurable
branch data and its original volume law, with no analytic-law premise. -/
theorem section15PrescribedWordBranch_measurable_volume
    {data : MoleculeData} {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (word past : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d data.incidence |
      definition73HistoryWordGate positive (section15PrescribedLineWordEnabled labels) word past
        state.1.1 state.1.2 state.2} ∧
    ∀ start stop : ℝ,
      let branch := definition73HistoryWordBranch (d := d) positive
        (section15PrescribedLineWordEnabled labels) word past start stop
      Measurable branch ∧ Measurable branch.symm ∧
        MeasurableSet branch.source ∧ MeasurableSet branch.target ∧
        MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) := by
  refine ⟨measurableSet_definition73HistoryWordGate_joint positive
    (section15PrescribedLineWordEnabled labels) word past, ?_⟩
  intro start stop
  have data := definition73HistoryWordBranch_measurableData (d := d) positive
    (section15PrescribedLineWordEnabled labels) word past start stop
  exact ⟨data.1, data.2.1, data.2.2.1, data.2.2.2,
    measurePreserving_definition73HistoryWordBranch_restrict dimension positive
      (section15PrescribedLineWordEnabled labels) word past start stop⟩

end
end Boltzmann.Molecule
