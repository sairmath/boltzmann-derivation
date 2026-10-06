module

public import Boltzmann.Molecule.ActualCollisionWordChronologicalGate
public import Boltzmann.Molecule.ActualCollisionOpenGapGate

/-!
# Measurable history-word filters on the existing actual collision branches

Only the additional word-dependent decisions and enabled-pair free gaps
are constructed here. Actual contact times, collision maps, chronological
source and their measurability are the existing ones. A rule may depend
on the entire preceding finite word, retaining repeated events, but not
on an unmeasurable extra phase parameter. At each fixed word that decision
is constant; only the existing physical contact coordinates vary.

The final gate is the unchanged chronological gate intersected with this
filter. Disabled pairs may pass through contacts. This local measurable
source is not yet asserted to cover or identify a selected physical flow.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Set Boltzmann.HardSphere
noncomputable section

/-- A finite physical history determines the next permitted line pairs. -/
abbrev Definition73HistoryWordRule (M : RawIncidence) :=
  List {pair : M.Line × M.Line // pair.1 ≠ pair.2} → M.Line → M.Line → Prop

/-- Only enabled pairs are excluded from strict incoming contact in this
open free-flight interval; all original line phases remain present. -/
def definition73HistoryWordOpenGap {M : RawIncidence} {d : ℕ}
    (enabled : Definition73HistoryWordRule M)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (epsilon start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) : Prop :=
  ∀ first second : M.Line, first ≠ second → enabled past first second →
    (phases first, phases second) ∈ definition73StrictIncomingContactDomain epsilon →
      ¬ (start < definition73ActualCollisionContactTime epsilon (phases first, phases second) ∧
        definition73ActualCollisionContactTime epsilon (phases first, phases second) < stop)

/-- Both clocks and the whole phase tuple vary in the measurable gap. -/
theorem measurableSet_definition73HistoryWordOpenGap_joint {M : RawIncidence} {d : ℕ}
    (enabled : Definition73HistoryWordRule M)
    (past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (epsilon : ℝ) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d M |
      definition73HistoryWordOpenGap enabled past epsilon state.1.1 state.1.2 state.2} := by
  let State := (ℝ × ℝ) × Definition73LinePhaseConfiguration d M
  unfold definition73HistoryWordOpenGap
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro first
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro second
  let pair : State → PhasePoint d × PhasePoint d := fun state => (state.2 first, state.2 second)
  let contact : State → ℝ := fun state => definition73ActualCollisionContactTime epsilon (pair state)
  have pairMeasurable : Measurable pair :=
    ((measurable_pi_apply first).comp measurable_snd).prodMk
      ((measurable_pi_apply second).comp measurable_snd)
  have timeMeasurable : Measurable contact :=
    (measurable_definition73ActualCollisionContactTime epsilon).comp pairMeasurable
  have domainMeasurable : MeasurableSet {state : State |
      pair state ∈ definition73StrictIncomingContactDomain epsilon} :=
    (measurableSet_definition73StrictIncomingContactDomain epsilon).preimage pairMeasurable
  exact (MeasurableSet.const (first ≠ second)).imp
    ((MeasurableSet.const (enabled past first second)).imp
      (domainMeasurable.imp ((measurableSet_lt
        (measurable_fst.comp measurable_fst) timeMeasurable).inter
          (measurableSet_lt timeMeasurable (measurable_snd.comp measurable_fst))).compl))

/-- Additional rule tests only: chronological contact/source constraints
remain in the separate existing gate, so they are not reconstructed here. -/
def definition73HistoryWordFilter {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (enabled : Definition73HistoryWordRule M) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} →
      List {pair : M.Line × M.Line // pair.1 ≠ pair.2} →
      ℝ → ℝ → Definition73LinePhaseConfiguration d M → Prop
  | [], past, start, stop, phases =>
      definition73HistoryWordOpenGap enabled past epsilon start stop phases
  | pair :: rest, past, start, stop, phases =>
      enabled past pair.1.1 pair.1.2 ∧
      definition73HistoryWordOpenGap enabled past epsilon start
        (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2)) phases ∧
      definition73HistoryWordFilter positive enabled rest (past ++ [pair])
        (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2)) stop
        (definition73ActualCollisionBranch positive pair.1.1 pair.1.2 pair.2 phases)

/-- Variable contact times and the actual branch update preserve joint
measurability of the extra filter for the complete original word. -/
theorem measurableSet_definition73HistoryWordFilter_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (enabled : Definition73HistoryWordRule M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d M |
      definition73HistoryWordFilter positive enabled word past state.1.1 state.1.2 state.2} := by
  induction word generalizing past with
  | nil => exact measurableSet_definition73HistoryWordOpenGap_joint enabled past epsilon
  | cons pair rest ih =>
      let State := (ℝ × ℝ) × Definition73LinePhaseConfiguration d M
      let contact : State → ℝ := fun state =>
        definition73ActualCollisionContactTime epsilon (state.2 pair.1.1, state.2 pair.1.2)
      have timeMeasurable : Measurable contact :=
        (measurable_definition73ActualCollisionContactTime epsilon).comp
          (((measurable_pi_apply pair.1.1).comp measurable_snd).prodMk
            ((measurable_pi_apply pair.1.2).comp measurable_snd))
      have gapCoordinates : Measurable (fun state : State => ((state.1.1, contact state), state.2)) :=
        ((measurable_fst.comp measurable_fst).prodMk timeMeasurable).prodMk measurable_snd
      have continuation : Measurable (fun state : State =>
          ((contact state, state.1.2),
            definition73ActualCollisionBranch positive pair.1.1 pair.1.2 pair.2 state.2)) :=
        (timeMeasurable.prodMk (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_definition73ActualCollisionBranch
            positive pair.1.1 pair.1.2 pair.2).comp measurable_snd)
      exact (MeasurableSet.const (enabled past pair.1.1 pair.1.2)).inter
        (((measurableSet_definition73HistoryWordOpenGap_joint
          enabled past epsilon).preimage gapCoordinates).inter
            ((ih (past ++ [pair])).preimage continuation))

/-- Intersect with the SAME existing actual chronological source. -/
def definition73HistoryWordGate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (enabled : Definition73HistoryWordRule M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) : Prop :=
  definition73ActualCollisionWordChronologicalGate positive word start stop phases ∧
    definition73HistoryWordFilter positive enabled word past start stop phases

/-- Joint measurability reuses the already proved chronological gate. -/
theorem measurableSet_definition73HistoryWordGate_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (enabled : Definition73HistoryWordRule M)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d M |
      definition73HistoryWordGate positive enabled word past state.1.1 state.1.2 state.2} :=
  (measurableSet_definition73ActualCollisionWordChronologicalGate_joint positive word).inter
    (measurableSet_definition73HistoryWordFilter_joint positive enabled word past)

end
end Boltzmann.Molecule
