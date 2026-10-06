module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordStatement
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderTrace
public import Boltzmann.Molecule.ActualDeletionContactReconstruction
public import Boltzmann.Molecule.ActualOperationReadback

/-!
# Equation (9.66) for an actual qualified word

Locked arXiv:2408.07818v3, (9.64)–(9.66) and the explanation after (9.66)
(printed pp. 87–88), Proposition 8.13 and Proposition 8.18 with (8.9)
(pp. 72–74).

`wordEq966` proves `WordEq966Statement`: for a produced
`Proposition97Qualified.Output` without `{33B}` components and positive
epsilon, the normalized original integral of EVERY measurable nonnegative
test on the original full source is the sum over the word's leaves of the
integrals over the selected normal-`{3}` angles `dΩ_{N{3}}` of the leaf
pairing of `B_{N{3}} · Q`. The leaf pairing is the remaining operator
`I^{¬N{3}}` of the leaf's refined co-spine on the target of its own deletion
prefix, read back as the ORIGINAL source state by the actual deletion clock
restoration, inside the leaf's original cell.

The proof is the refined co-spine identity of the word
(`Blocks.output_eq_sum_coSpine`, with the selection `normalThreeSelect`),
the extraction of the selected cross sections at every angle tuple
(`coSpineIntegral_eq_unweighted`), and two identities of the actual
restoration: a constant factor leaves it (`restoredObservable_const_mul`),
and the target cell of the leaf is its pulled-back original cell
(`restoredObservable_indicator_pullbackCell`).

Same original `Q`, physical epsilon, original schedule and presentations,
original epsilon normalization; the deleted clocks are restored, not
forgotten. Not claimed: leaves with `{33B}` components, the graph form of
`WordReorderStatement`, or any estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualODeletionPrefixClockBlock
open ActualODeletionContactReconstruction NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal BigOperators

noncomputable section

/-! ## A constant factor leaves the actual clock restoration -/

/-- **The actual deletion clock restoration is linear in a constant factor**,
at every target state. One step is the contact indicator of the deterministic
reconstruction (`restoredObservable_step_eq_contact_indicator`). -/
theorem restoredObservable_const_mul {source target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix source target) :
    ∀ (schedule : source.incidence.Definition73AtomLinearization)
      (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (c : ℝ≥0∞)
      (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞),
      Measurable Q →
      restoredObservable trace schedule presentations epsilon (fun state => c * Q state) =
        fun state => c * restoredObservable trace schedule presentations epsilon Q state := by
  induction trace with
  | done _ _ => intro _ _ _ _ _ _; rfl
  | step first rest ih =>
      intro schedule presentations epsilon c Q hQ
      let middleSchedule := first.targetWellFormed.parentAcyclic.definition73AtomLinearization
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have one : restoredObservable (.step first (.done _ first.targetWellFormed)) schedule
          presentations epsilon (fun state => c * Q state) =
          fun state => c * restoredObservable (.step first (.done _ first.targetWellFormed))
            schedule presentations epsilon Q state := by
        rw [restoredObservable_step_eq_contact_indicator first schedule presentations epsilon
            (fun state => c * Q state) (measurable_const.mul hQ),
          restoredObservable_step_eq_contact_indicator first schedule presentations epsilon Q hQ]
        funext state
        by_cases member : state ∈ deletionContactSupport first presentations epsilon
        · simp only [Set.indicator_of_mem member]
        · simp only [Set.indicator_of_notMem member, mul_zero]
      change restoredObservable rest middleSchedule middlePresentations epsilon
          (restoredObservable (.step first (.done _ first.targetWellFormed)) schedule
            presentations epsilon (fun state => c * Q state)) =
        fun state => c * restoredObservable rest middleSchedule middlePresentations epsilon
          (restoredObservable (.step first (.done _ first.targetWellFormed)) schedule
            presentations epsilon Q) state
      rw [one]
      exact ih middleSchedule middlePresentations epsilon c _
        (measurable_restoredObservable _ schedule presentations epsilon hQ)

/-! ## Equation (9.66) summed over the leaves -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The leaf test of the refined co-spine identity, read as the leaf
pairing's test: target cell outside, pulled-back original cell inside. -/
theorem leafTest_eq (output : Output constants input) (leaf : Leaf output.word)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (c : ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    c * {joint : Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence ×
          Definition73FixedPhaseConfiguration d (output.word.target leaf.1).incidence |
          joint.1 ∈ Branch.cells leaf.2}.indicator
        (fun joint => restoredObservable (output.word.trace leaf.1) sourceSchedule
          sourcePresentations epsilon
          (fun s => (Branch.cells leaf.1 ∩ Set.univ).indicator
            (fun real => Q (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
              input.full real))
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm s))
          ((nonfullFixedCoordinateMeasurableEquiv (d := d)
            (M := (output.word.target leaf.1).incidence)).symm joint))
        (nonfullFixedCoordinateMeasurableEquiv state) =
      restoredObservable (output.word.trace leaf.1) sourceSchedule sourcePresentations epsilon
        ((allEdgeCell output leaf).indicator (fun s => c * Q s)) state := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) input.full
  let trace := output.word.trace leaf.1
  have hcell : MeasurableSet (Branch.cells leaf.2) :=
    Branch.measurableSet_cells (output.word.tree_certified leaf.1) leaf.2
  have hevent : MeasurableSet (Branch.cells leaf.1) :=
    Branch.measurableSet_cells output.word.preSplit_certified leaf.1
  have hf : Measurable (fun real => c * Q (chart real)) :=
    measurable_const.mul (hQ.comp chart.measurable)
  have hreal : Measurable (fun real => Q (chart real)) := hQ.comp chart.measurable
  -- The leaf cell, read on the source all-edge carrier.
  have inner : (allEdgeCell output leaf).indicator (fun s => c * Q s) =
      fun s => (pullbackCell trace input.full (Branch.cells leaf.2) ∩ Branch.cells leaf.1).indicator
        (fun real => c * Q (chart real)) (chart.symm s) := by
    funext s
    have back : chart (chart.symm s) = s := chart.apply_symm_apply s
    by_cases member : chart.symm s ∈ originalCell input output.word leaf
    · have member' : chart.symm s ∈ pullbackCell trace input.full (Branch.cells leaf.2) ∩
          Branch.cells leaf.1 := by
        rw [Set.inter_comm]
        exact member
      have memberCell : s ∈ allEdgeCell output leaf := member
      rw [Set.indicator_of_mem memberCell, Set.indicator_of_mem member', back]
    · have member' : chart.symm s ∉ pullbackCell trace input.full (Branch.cells leaf.2) ∩
          Branch.cells leaf.1 := by
        rw [Set.inter_comm]
        exact member
      have memberCell : s ∉ allEdgeCell output leaf := member
      rw [Set.indicator_of_notMem memberCell, Set.indicator_of_notMem member']
  rw [inner, restoredObservable_indicator_pullbackCell trace input.full sourceSchedule
    sourcePresentations epsilon (Branch.cells leaf.2) hcell (Branch.cells leaf.1) hevent _ hf]
  have scalar : (fun s => (Branch.cells leaf.1).indicator (fun real => c * Q (chart real))
      (chart.symm s)) = fun s => c * (Branch.cells leaf.1).indicator
        (fun real => Q (chart real)) (chart.symm s) := by
    funext s
    by_cases member : chart.symm s ∈ Branch.cells leaf.1
    · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
    · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, mul_zero]
  rw [scalar, restoredObservable_const_mul trace sourceSchedule sourcePresentations epsilon c
    (fun s => (Branch.cells leaf.1).indicator (fun real => Q (chart real)) (chart.symm s))
    ((hreal.indicator hevent).comp chart.symm.measurable), Set.inter_univ]
  by_cases member : (nonfullFixedCoordinateMeasurableEquiv (d := d)
      (M := (output.word.target leaf.1).incidence) state).1 ∈ Branch.cells leaf.2
  · have memberJoint : nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (output.word.target leaf.1).incidence) state ∈
        {joint : Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence ×
          Definition73FixedPhaseConfiguration d (output.word.target leaf.1).incidence |
          joint.1 ∈ Branch.cells leaf.2} := member
    have memberTarget : state ∈ (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full)).symm ⁻¹' Branch.cells leaf.2 := member
    rw [Set.indicator_of_mem memberJoint, Set.indicator_of_mem memberTarget,
      MeasurableEquiv.symm_apply_apply]
  · have memberJoint : nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (output.word.target leaf.1).incidence) state ∉
        {joint : Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence ×
          Definition73FixedPhaseConfiguration d (output.word.target leaf.1).incidence |
          joint.1 ∈ Branch.cells leaf.2} := member
    have memberTarget : state ∉ (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (trace.target_isFull input.full)).symm ⁻¹' Branch.cells leaf.2 := member
    rw [Set.indicator_of_notMem memberJoint, Set.indicator_of_notMem memberTarget, mul_zero]

/-- **Equation (9.66) for an actual qualified word (W1).** -/
theorem wordEq966 (output : Output constants input) (no33B : NoThirtyThreeB output)
    (hepsilon : 0 < epsilon) : WordEq966Statement output no33B := by
  obtain ⟨geometry, incoming, law⟩ :=
    Blocks.output_eq_sum_coSpine output (fun leaf => normalThreeSelect output leaf) no33B
  choose orientations witness using incoming
  refine ⟨fun leaf => geometry leaf.1 leaf.2, fun leaf => orientations leaf.1 leaf.2,
    fun leaf => witness leaf.1 leaf.2, ?_⟩
  intro sourceSchedule sourcePresentations Q hQ
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) input.dimension
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) input.full
  have hreal : Measurable (fun real => Q (chart real)) := hQ.comp chart.measurable
  have identity := law hd hepsilon (fun real => Q (chart real)) hreal sourceSchedule
    sourcePresentations Set.univ MeasurableSet.univ
  have lhs : sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
      source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
      (Set.univ.indicator (fun real => Q (chart real))) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence
        epsilon) *
        ∫⁻ state, Q state
          ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon := by
    rw [Set.indicator_univ]
    unfold Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge input.full
        source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon,
      lintegral_map hQ chart.measurable]
  rw [← lhs, identity, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => ?_
  apply lintegral_congr
  intro theta
  have hmeas : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target β).incidence =>
      {joint : Definition73RealAssociatedVariables d (output.word.target β).incidence ×
          Definition73FixedPhaseConfiguration d (output.word.target β).incidence |
          joint.1 ∈ Branch.cells b}.indicator
        (fun joint => restoredObservable (output.word.trace β) sourceSchedule
          sourcePresentations epsilon
          (fun s => (Branch.cells β ∩ Set.univ).indicator (fun real => Q (chart real))
            (chart.symm s))
          ((nonfullFixedCoordinateMeasurableEquiv (d := d)
            (M := (output.word.target β).incidence)).symm joint))
        (nonfullFixedCoordinateMeasurableEquiv state)) := by
    have hrestored : Measurable (restoredObservable (output.word.trace β) sourceSchedule
        sourcePresentations epsilon
        (fun s => (Branch.cells β ∩ Set.univ).indicator (fun real => Q (chart real))
          (chart.symm s))) :=
      measurable_restoredObservable (output.word.trace β) sourceSchedule sourcePresentations
        epsilon ((hreal.indicator ((Branch.measurableSet_cells
          output.word.preSplit_certified β).inter MeasurableSet.univ)).comp
            chart.symm.measurable)
    exact (Measurable.indicator (hrestored.comp
      (nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (output.word.target β).incidence)).symm.measurable)
      ((Branch.measurableSet_cells (output.word.tree_certified β) b).preimage
        measurable_fst)).comp
      (nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (output.word.target β).incidence)).measurable
  rw [coSpineIntegral_eq_unweighted _ d epsilon _ _ theta _ hmeas]
  unfold wordPairing
  congr 1
  funext obs
  exact leafTest_eq output ⟨β, b⟩ sourceSchedule sourcePresentations Q hQ obs.1 obs.2

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
