module

public import Boltzmann.Molecule.Definition93OrientedActualFixedBoundaryDisintegration

/-!
# Actual weighted original fixed-boundary marginal

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The original scheduled joint source, weighted by the SAME arbitrary
measurable nonnegative original raw-state Q, is pushed to its literal
ALL-fixed boundary. This measure is exactly native fixed volume with
density given by the actual dependent F/G nested integral. Indicator
tests of the proved boundary-weighted identity identify the measures,
without a finite-mass, finite-weight or disintegration-uniqueness premise.

This is an original weighted marginal identity. It does not identify
every original mixed-fixed fiber, unrestricted Delta or the physical
indicator. No ambient AE statement is restricted to a singular source;
the actual source, fixed ends, signed clocks and SAME Q are unchanged.
The original epsilon normalization has not yet been applied here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFixedBoundaryMarginal

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open OrientedActualFixedBoundaryDisintegration GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The exact original weighted ALL-fixed marginal has the actual nested
output-source density with respect to native original fixed volume.
The equality retains infinite lower values and is not an every-fiber claim. -/
theorem map_weighted_joint_fixed_eq_actual_nested_density
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1) =
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)).withDensity
        (fun originalFixed =>
          ∫⁻ freeState,
            let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
              (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
                (definition73RestrictStarPhase d
                  (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
            let fixedTop : FixedTopPhase d
                (generalCutOutputData data wellFormed {F} false).incidence :=
              fun edge => parameters ⟨edge.1.1, edge.2⟩
            ∫⁻ fixedState,
              Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
              ∂retainedFixedTopKernel fixedSchedule
                (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
                fixedPresentations epsilon fixedTop
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
              (fun _ => originalFixed firstFixed)) := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let density := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ freeState,
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d
            (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
      let fixedTop : FixedTopPhase d
          (generalCutOutputData data wellFormed {F} false).incidence :=
        fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫⁻ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
          fixedPresentations epsilon fixedTop
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
        (fun _ => originalFixed firstFixed)
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have readerMeasurable : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  change (source.withDensity Q).map reader = volume.withDensity density
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply readerMeasurable hs,
    withDensity_apply _ (hs.preimage readerMeasurable),
    withDensity_apply _ hs]
  have weightMeasurable : Measurable (s.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hs
  have test := lintegral_joint_boundary_weight_eq_fixed_boundary_nested data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hd he weightMeasurable hQ
  change (∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) (reader state) * Q state ∂source) =
    ∫⁻ fixed, s.indicator (fun _ => (1 : ℝ≥0∞)) fixed * density fixed ∂volume at test
  calc
    (∫⁻ state in reader ⁻¹' s, Q state ∂source) =
        ∫⁻ state, s.indicator (fun _ => (1 : ℝ≥0∞)) (reader state) * Q state ∂source := by
      rw [← lintegral_indicator (hs.preimage readerMeasurable)]
      apply lintegral_congr
      intro state
      by_cases belongs : reader state ∈ s <;> simp [belongs]
    _ = ∫⁻ fixed, s.indicator (fun _ => (1 : ℝ≥0∞)) fixed * density fixed ∂volume := test
    _ = ∫⁻ fixed in s, density fixed ∂volume := by
      rw [← lintegral_indicator hs]
      apply lintegral_congr
      intro fixed
      by_cases belongs : fixed ∈ s <;> simp [belongs]

end

end Boltzmann.Molecule.OrientedActualFixedBoundaryMarginal
