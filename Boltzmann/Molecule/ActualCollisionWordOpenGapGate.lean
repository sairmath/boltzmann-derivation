module

public import Boltzmann.Molecule.ActualCollisionOpenGapGate
public import Boltzmann.Molecule.ActualCollisionWordChronologicalGate

/-!
# Chronological collision words with every actual open gap checked

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
This NEW gate strengthens, but does not change, the existing chronological
gate. Each displayed pair must be on its genuine contact domain; its actual
selected contact time is weakly after the current lower endpoint and strictly
before the terminal query. The current full line tuple must satisfy the
literal open-gap exclusion before that contact. The recursive continuation
uses the SAME actual two-line update and selected time. The empty word checks
the remaining terminal open gap, rather than replacing it by True.

Joint measurability includes both real endpoints and EVERY original phase
coordinate. Both the pre-contact gap endpoint and recursive lower endpoint
are genuinely state dependent; their measurability follows from the existing
contact selector and joint gap theorem. The SAME ordinary word partial
equivalence is then restricted to the new gate. Its exact inverse-preimage
target, measurable maps/domains and restricted full-line volume law follow
without a globally injective total map or assumed invariant domain.

This gate only excludes STRICT contacts in OPEN gaps. It does not exclude
persistent grazing, other contacts at an endpoint, or simultaneous contacts.
No actual E-trajectory coverage, converse realization, governing-rule
completeness, selected-flow uniqueness or disjoint branch partition is
asserted here. Those are separate source-facing obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- Genuine chronological contact words with every pre-contact OPEN gap
and the final OPEN gap checked on the corresponding full original tuple. -/
def definition73ActualCollisionWordOpenGapGate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} →
      ℝ → ℝ → Definition73LinePhaseConfiguration d M → Prop
  | [], start, stop, phases =>
      definition73ActualCollisionOpenGapGate epsilon start stop phases
  | pair :: word, start, stop, phases =>
      phases ∈ (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).source ∧
      start ≤ definition73ActualCollisionContactTime epsilon
        (phases pair.1.1, phases pair.1.2) ∧
      definition73ActualCollisionContactTime epsilon
        (phases pair.1.1, phases pair.1.2) < stop ∧
      definition73ActualCollisionOpenGapGate epsilon start
        (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2))
        phases ∧
      definition73ActualCollisionWordOpenGapGate he word
        (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2))
        stop (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 phases)

/-- Forgetting the additional literal open-gap conditions gives the
UNCHANGED original chronological gate on exactly the SAME word and tuple. -/
theorem definition73ActualCollisionWordOpenGapGate_implies_chronological
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ)
    {phases : Definition73LinePhaseConfiguration d M}
    (admitted : definition73ActualCollisionWordOpenGapGate he word start stop phases) :
    definition73ActualCollisionWordChronologicalGate he word start stop phases := by
  induction word generalizing start phases with
  | nil => trivial
  | cons pair word ih =>
      exact ⟨admitted.1, admitted.2.1, admitted.2.2.1,
        ih _ (phases := definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 phases)
          admitted.2.2.2.2⟩

/-- The NEW gate is jointly measurable in both real endpoints and the
entire original tuple, including its state-dependent pre-contact gap. -/
theorem measurableSet_definition73ActualCollisionWordOpenGapGate_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurableSet {state : (ℝ × ℝ) × Definition73LinePhaseConfiguration d M |
      definition73ActualCollisionWordOpenGapGate he word state.1.1 state.1.2 state.2} := by
  induction word with
  | nil =>
      exact measurableSet_definition73ActualCollisionOpenGapGate_joint
        (M := M) (d := d) epsilon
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
          definition73ActualCollisionOpenGapGate epsilon state.1.1 (contactTime state) state.2} :=
        (measurableSet_definition73ActualCollisionOpenGapGate_joint
          (M := M) (d := d) epsilon).preimage gapCoordinatesMeasurable
      have continuationMeasurable : Measurable (fun state : State =>
          ((contactTime state, state.1.2),
            definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 state.2)) :=
        (timeMeasurable.prodMk (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_definition73ActualCollisionBranch
            he pair.1.1 pair.1.2 pair.2).comp measurable_snd)
      exact sourceMeasurable.inter (lowerMeasurable.inter
        (upperMeasurable.inter (gapMeasurable.inter (ih.preimage continuationMeasurable))))

/-- Fixed endpoint sections preserve the proved JOINT gate, including
its genuine terminal-gap condition for the empty word. -/
theorem measurableSet_definition73ActualCollisionWordOpenGapGate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    MeasurableSet {phases : Definition73LinePhaseConfiguration d M |
      definition73ActualCollisionWordOpenGapGate he word start stop phases} := by
  have sectionMeasurable : Measurable
      (fun phases : Definition73LinePhaseConfiguration d M => ((start, stop), phases)) :=
    measurable_const.prodMk measurable_id
  exact (measurableSet_definition73ActualCollisionWordOpenGapGate_joint
    (M := M) (d := d) he word).preimage sectionMeasurable

/-- Actual ordinary-word source membership follows from the gate; it is
not a separate input or a new interpretation of a contact word. -/
theorem definition73ActualCollisionWordOpenGapGate_subset_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    {phases : Definition73LinePhaseConfiguration d M |
      definition73ActualCollisionWordOpenGapGate he word start stop phases} ⊆
        (definition73ActualCollisionWordBranch he word).source := by
  intro phases admitted
  exact definition73ActualCollisionWordChronologicalGate_subset_source he word start stop
    (definition73ActualCollisionWordOpenGapGate_implies_chronological he word start stop admitted)

/-- Restrict the SAME ordinary actual word by its new open-gap gate.
The forward and inverse maps themselves are unchanged. -/
def definition73ActualCollisionWordOpenGapBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    PartialEquiv (Definition73LinePhaseConfiguration d M)
      (Definition73LinePhaseConfiguration d M) :=
  (definition73ActualCollisionWordBranch he word).restr
    {phases | definition73ActualCollisionWordOpenGapGate he word start stop phases}

/-- The exact restricted source is the new gate, with ordinary-word
admissibility supplied by the previous theorem. -/
theorem definition73ActualCollisionWordOpenGapBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    (definition73ActualCollisionWordOpenGapBranch (d := d) he word start stop).source =
      {phases | definition73ActualCollisionWordOpenGapGate he word start stop phases} :=
  Set.inter_eq_right.mpr
    (definition73ActualCollisionWordOpenGapGate_subset_source he word start stop)

/-- The exact target retains the ordinary target and the SAME inverse
preimage of the new source gate; no domain invariance is assumed. -/
theorem definition73ActualCollisionWordOpenGapBranch_target
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    (definition73ActualCollisionWordOpenGapBranch (d := d) he word start stop).target =
      (definition73ActualCollisionWordBranch he word).target ∩
      (definition73ActualCollisionWordBranch he word).symm ⁻¹'
        {phases | definition73ActualCollisionWordOpenGapGate he word start stop phases} := rfl

/-- Both maps and both literal restricted domains are measurable on
the complete ORIGINAL all-line phase carrier. -/
theorem definition73ActualCollisionWordOpenGapBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    let branch := definition73ActualCollisionWordOpenGapBranch (d := d) he word start stop
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  have original := definition73ActualCollisionWordBranch_measurableData (d := d) he word
  have gate := measurableSet_definition73ActualCollisionWordOpenGapGate (d := d) he word start stop
  exact ⟨original.1, original.2.1, original.2.2.1.inter gate,
    original.2.2.2.inter (gate.preimage original.2.1)⟩

/-- The SAME actual finite word preserves full-line volume between its
exact open-gap restricted source and target. Only the existing source-side
partial-equivalence inverse identity is used in restricting the measure law. -/
theorem measurePreserving_definition73ActualCollisionWordOpenGapBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (start stop : ℝ) :
    MeasurePreserving
      (definition73ActualCollisionWordOpenGapBranch (d := d) he word start stop)
      (volume.restrict (definition73ActualCollisionWordOpenGapBranch he word start stop).source)
      (volume.restrict (definition73ActualCollisionWordOpenGapBranch he word start stop).target) := by
  let branch := definition73ActualCollisionWordBranch (d := d) he word
  let gate : Set (Definition73LinePhaseConfiguration d M) :=
    {phases | definition73ActualCollisionWordOpenGapGate he word start stop phases}
  have gateMeasurable : MeasurableSet gate :=
    measurableSet_definition73ActualCollisionWordOpenGapGate he word start stop
  have inverseMeasurable : Measurable branch.symm :=
    (definition73ActualCollisionWordBranch_measurableData he word).2.1
  have forward := measurePreserving_definition73ActualCollisionWordBranch_restrict hd he word
  have restricted := forward.restrict_preimage (gateMeasurable.preimage inverseMeasurable)
  rw [Measure.restrict_restrict
      ((gateMeasurable.preimage inverseMeasurable).preimage forward.measurable),
    Measure.restrict_restrict (gateMeasurable.preimage inverseMeasurable)] at restricted
  have sourceEq : branch ⁻¹' (branch.symm ⁻¹' gate) ∩ branch.source = branch.source ∩ gate := by
    rw [Set.inter_comm, branch.source_inter_preimage_inv_preimage]
  rw [sourceEq] at restricted
  change MeasurePreserving branch (volume.restrict (branch.source ∩ gate))
    (volume.restrict (branch.target ∩ branch.symm ⁻¹' gate))
  simpa only [Set.inter_comm] using restricted

end

end Boltzmann.Molecule
