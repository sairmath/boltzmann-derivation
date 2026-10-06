module

public import Boltzmann.Molecule.Definition93OrientedActualFixedBoundaryMarginal
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Native Radon--Nikodym representative of the original weighted boundary marginal

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The already-proved original weighted ALL-fixed marginal identity supplies
the measure equality. Its SAME actual dependent F/G density is measurable
in the complete original fixed tuple and is the native-volume RN derivative
almost everywhere. The base is the finite product of native phase volumes.
No finite weight, finite target mass or target sigma-finiteness is assumed;
the nonnegative original test may take the value infinity.

The source, original fixed flags, all phase labels and signed clocks are
unchanged. This identifies an AE representative of the actual original
weighted marginal, not every original mixed-fixed fiber or physical Delta.
The original epsilon normalization is not applied in this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedOriginalBoundaryRadonNikodym

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open OrientedActualFixedBoundaryMarginal OrientedActualNestedBoundaryMeasurable
open GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual dependent output-source density is measurable and is an
AE native-volume RN representative of the SAME original weighted marginal.
Only sigma-finiteness of the native base volume is used. -/
theorem measurable_and_rnDeriv_weighted_joint_fixed_eq_actual_nested_density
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
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    Measurable density ∧
      marginal.rnDeriv (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
        =ᵐ[volume] density := by
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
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
  let top := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free)
      (edge : FixedTopEdge Fixed) =>
    generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1)) ⟨edge.1.1, edge.2⟩
  let fixedSource := fun originalFixed freeState =>
    retainedFixedTopKernel fixedSchedule
      (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
      fixedPresentations epsilon (top originalFixed freeState)
  let H := fun input : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d Free =>
    ∫⁻ fixedState, Q (recoverOriginalCutPair data wellFormed {F} d (input.2, fixedState))
      ∂fixedSource input.1 input.2
  have hH : Measurable H := measurable_lintegral_actual_fixed_output_original_test
    data wellFormed {F} presentations fixedSchedule epsilon hQ
  let freeKernel := retainedFixedBottomKernel (d := d) freeSchedule freePresentations epsilon
  letI : IsSFiniteKernel freeKernel :=
    isSFiniteKernel_retainedFixedBottomKernel freeSchedule freePresentations epsilon
  let bottom := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (_ : FixedBottomEdge Free) => originalFixed firstFixed
  have hBottom : Measurable bottom := by
    apply measurable_pi_lambda
    intro _edge
    exact measurable_pi_apply firstFixed
  let conditionalFree := freeKernel.comap bottom hBottom
  letI : IsSFiniteKernel conditionalFree := by
    dsimp only [conditionalFree]
    infer_instance
  let density := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ freeState, H (originalFixed, freeState)
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
        (fun _ => originalFixed firstFixed)
  have hDensity : Measurable density :=
    hH.lintegral_kernel_prod_right' (κ := conditionalFree)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  change Measurable density ∧
    ((source.withDensity Q).map reader).rnDeriv volume =ᵐ[volume] density
  refine ⟨hDensity, ?_⟩
  have law := map_weighted_joint_fixed_eq_actual_nested_density data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hd he hQ
  change (source.withDensity Q).map reader = volume.withDensity density at law
  rw [law]
  exact Measure.rnDeriv_withDensity volume hDensity

end

end Boltzmann.Molecule.OrientedOriginalBoundaryRadonNikodym
