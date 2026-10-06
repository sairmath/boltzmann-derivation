module

public import Boltzmann.Molecule.Section15CausalOpenGapGate
public import Boltzmann.Molecule.ActualCollisionWordChronologicalGate

/-!
# Measurable collision words with the original causal truncation decisions

Source: arXiv:2408.07818v3, Definitions 3.15 and 4.3, (4.2), and
Appendix A, printed pages 29, 35 and 187--188. Every listed event must be
enabled by the literal PRECEDING word. The next history is exactly that
word with this event appended, retaining repeated pairs as separate edges.
The original contact selector and two-line collision map update the actual
phase tuple; each intervening open gap excludes only enabled pairs.

Both clocks and every original phase coordinate vary in the measurability
proof. The original collision-word partial equivalence is restricted to
this gate, without changing its maps, carrier, inverse or volume factors.
Its exact restricted domain and target and restricted-volume law follow.

These branches are NOT claimed to form a physical flow partition. Actual
certificate coverage, absence of endpoint degeneracies, word rigidity and
the identification with the error in (3.20) remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Boltzmann.HardSphere

noncomputable section

/-- The next contact is checked against the true preceding graph, then
appended exactly once before processing the remaining physical word. -/
def section15CausalWordGate {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (he : 0 < epsilon) (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} →
      List {pair : M.Line × M.Line // pair.1 ≠ pair.2} →
      ℝ → ℝ → Definition73LinePhaseConfiguration d M → Prop
  | [], past, start, stop, phases =>
      section15CausalOpenGapGate reading Lambda Gamma past epsilon start stop phases
  | pair :: word, past, start, stop, phases =>
      section15LineWordPairEnabled reading Lambda Gamma past pair.1.1 pair.1.2 ∧
      phases ∈ (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).source ∧
      start ≤ definition73ActualCollisionContactTime epsilon
        (phases pair.1.1, phases pair.1.2) ∧
      definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) < stop ∧
      section15CausalOpenGapGate reading Lambda Gamma past epsilon start
        (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2)) phases ∧
      section15CausalWordGate he reading Lambda Gamma word (past ++ [pair])
        (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2))
        stop (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 phases)

/-- Dropping only cap and gap tests recovers the exact original
chronological source on the SAME word, clocks and phase coordinates. -/
theorem section15CausalWordGate_implies_chronological
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ)
    {phases : Definition73LinePhaseConfiguration d M}
    (admitted : section15CausalWordGate he reading Lambda Gamma word past start stop phases) :
    definition73ActualCollisionWordChronologicalGate he word start stop phases := by
  induction word generalizing past start phases with
  | nil => trivial
  | cons pair word ih =>
      exact ⟨admitted.2.1, admitted.2.2.1, admitted.2.2.2.1,
        ih (past ++ [pair]) _ admitted.2.2.2.2.2⟩

/-- Joint measurable gate, including each actual prefix update and each
state-dependent contact time and outgoing phase tuple. -/
theorem measurableSet_section15CausalWordGate_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d M |
      section15CausalWordGate he reading Lambda Gamma word past
        state.1.1 state.1.2 state.2} := by
  induction word generalizing past with
  | nil => exact measurableSet_section15CausalOpenGapGate_joint reading Lambda Gamma past epsilon
  | cons pair word ih =>
      let State := (ℝ × ℝ) × Definition73LinePhaseConfiguration d M
      let contactTime : State → ℝ := fun state =>
        definition73ActualCollisionContactTime epsilon (state.2 pair.1.1, state.2 pair.1.2)
      have timeMeasurable : Measurable contactTime :=
        (measurable_definition73ActualCollisionContactTime epsilon).comp
          (((measurable_pi_apply pair.1.1).comp measurable_snd).prodMk
            ((measurable_pi_apply pair.1.2).comp measurable_snd))
      have sourceMeasurable : MeasurableSet {state : State |
          state.2 ∈ (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).source} :=
        (measurableSet_definition73ActualCollisionBranch_source
          he pair.1.1 pair.1.2 pair.2).preimage measurable_snd
      have lowerMeasurable : MeasurableSet {state : State | state.1.1 ≤ contactTime state} :=
        measurableSet_le (measurable_fst.comp measurable_fst) timeMeasurable
      have upperMeasurable : MeasurableSet {state : State | contactTime state < state.1.2} :=
        measurableSet_lt timeMeasurable (measurable_snd.comp measurable_fst)
      have gapCoordinatesMeasurable : Measurable
          (fun state : State => ((state.1.1, contactTime state), state.2)) :=
        ((measurable_fst.comp measurable_fst).prodMk timeMeasurable).prodMk measurable_snd
      have gapMeasurable : MeasurableSet {state : State |
          section15CausalOpenGapGate reading Lambda Gamma past epsilon
            state.1.1 (contactTime state) state.2} :=
        (measurableSet_section15CausalOpenGapGate_joint
          (M := M) (d := d) reading Lambda Gamma past epsilon).preimage gapCoordinatesMeasurable
      have continuationMeasurable : Measurable (fun state : State =>
          ((contactTime state, state.1.2),
            definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 state.2)) :=
        (timeMeasurable.prodMk (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_definition73ActualCollisionBranch
            he pair.1.1 pair.1.2 pair.2).comp measurable_snd)
      exact (MeasurableSet.const
        (section15LineWordPairEnabled reading Lambda Gamma past pair.1.1 pair.1.2)).inter
          (sourceMeasurable.inter (lowerMeasurable.inter (upperMeasurable.inter
            (gapMeasurable.inter ((ih (past ++ [pair])).preimage continuationMeasurable)))))

/-- Fixed clocks are actual sections of the jointly measurable gate. -/
theorem measurableSet_section15CausalWordGate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    MeasurableSet {phases : Definition73LinePhaseConfiguration d M |
      section15CausalWordGate he reading Lambda Gamma word past start stop phases} := by
  have coordinates : Measurable
      (fun phases : Definition73LinePhaseConfiguration d M => ((start, stop), phases)) :=
    measurable_const.prodMk measurable_id
  exact (measurableSet_section15CausalWordGate_joint he reading Lambda Gamma word past).preimage
    coordinates

/-- The gate implies original word-source membership, without an extra
domain premise or change to the collision map. -/
theorem section15CausalWordGate_subset_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    {phases : Definition73LinePhaseConfiguration d M |
      section15CausalWordGate he reading Lambda Gamma word past start stop phases} ⊆
        (definition73ActualCollisionWordBranch he word).source := by
  intro phases admitted
  exact definition73ActualCollisionWordChronologicalGate_subset_source he word start stop
    (section15CausalWordGate_implies_chronological he reading Lambda Gamma word past
      start stop admitted)

/-- Restrict the original partial equivalence; neither map is replaced. -/
def section15CausalWordBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    PartialEquiv (Definition73LinePhaseConfiguration d M)
      (Definition73LinePhaseConfiguration d M) :=
  (definition73ActualCollisionWordBranch he word).restr
    {phases | section15CausalWordGate he reading Lambda Gamma word past start stop phases}

theorem section15CausalWordBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    (section15CausalWordBranch (d := d) he reading Lambda Gamma word past start stop).source =
      {phases | section15CausalWordGate he reading Lambda Gamma word past start stop phases} :=
  Set.inter_eq_right.mpr
    (section15CausalWordGate_subset_source he reading Lambda Gamma word past start stop)

theorem section15CausalWordBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    (section15CausalWordBranch (d := d) he reading Lambda Gamma word past start stop).target =
      (definition73ActualCollisionWordBranch he word).target ∩
        (definition73ActualCollisionWordBranch he word).symm ⁻¹'
          {phases | section15CausalWordGate he reading Lambda Gamma word past start stop phases} := rfl

/-- Both maps and both exact restricted domains remain measurable. -/
theorem section15CausalWordBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    let branch := section15CausalWordBranch (d := d) he reading Lambda Gamma word past start stop
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have original := definition73ActualCollisionWordBranch_measurableData (d := d) he word
  have gate := measurableSet_section15CausalWordGate (d := d) he reading Lambda Gamma
    word past start stop
  exact ⟨original.1, original.2.1, original.2.2.1.inter gate,
    original.2.2.2.inter (gate.preimage original.2.1)⟩

/-- The exact causal restriction preserves full-line volume on its own
source and target; no global selected-flow volume law is assumed. -/
theorem measurePreserving_section15CausalWordBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    let branch := section15CausalWordBranch (d := d) he reading Lambda Gamma word past start stop
    MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) := by
  let branch := definition73ActualCollisionWordBranch (d := d) he word
  let gate : Set (Definition73LinePhaseConfiguration d M) :=
    {phases | section15CausalWordGate he reading Lambda Gamma word past start stop phases}
  have gateMeasurable : MeasurableSet gate :=
    measurableSet_section15CausalWordGate he reading Lambda Gamma word past start stop
  have original := definition73ActualCollisionWordBranch_measurableData (d := d) he word
  have forward := measurePreserving_definition73ActualCollisionWordBranch_restrict hd he word
  have restricted := forward.restrict_preimage (gateMeasurable.preimage original.2.1)
  rw [Measure.restrict_restrict ((gateMeasurable.preimage original.2.1).preimage original.1),
    Measure.restrict_restrict (gateMeasurable.preimage original.2.1)] at restricted
  have sourceEq : branch ⁻¹' (branch.symm ⁻¹' gate) ∩ branch.source = branch.source ∩ gate := by
    rw [Set.inter_comm, branch.source_inter_preimage_inv_preimage]
  rw [sourceEq] at restricted
  change MeasurePreserving branch (volume.restrict (branch.source ∩ gate))
    (volume.restrict (branch.target ∩ branch.symm ⁻¹' gate))
  simpa only [Set.inter_comm] using restricted

end

end Boltzmann.Molecule
