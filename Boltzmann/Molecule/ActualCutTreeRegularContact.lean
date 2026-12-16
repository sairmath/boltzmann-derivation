module

public import Boltzmann.Molecule.Definition818ActualTerminalLocalLaws
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryCausality
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance

/-!
# Genuine original regular contact through the actual cut tree


The existing terminalPresentations already constructs the exact ordered
four-port family at every actual terminal, including the final complete
component restriction. The existing terminalMeasurableEquiv and causal
terminalFixedParameters supply its integrated and fixed coordinates.
Their glued all-edge state is used literally below.

Original all-atom strict regular contact propagates to every terminal.
One-cut reconstruction derives its own affected-bond diagonal from the
original regular equations; complete-component contact covariance then
retains the actual atom kind, ordered pairs and signed clock. The fixed
child uses the SAME reconstructed free input, not independent anchors.

The actual raw bottom fiber and scheduled joint measure supply the
original contact premise almost everywhere. No positivity, dimension,
fullness, target-presentation, target-contact, source-mass or independent
conditional-law premise is added; zero fibers and empty components remain.

Scope is genuine original regular-source support. It is not propagation
from arbitrary selected-only P9.9 assignments, contact of an unrestricted
ordinary-profile tuple, a decoded-source coupling, or a physical Delta law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutTreeRegularContact

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualComponentProfileDensity ActualComponentCarrierPartition
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutPhaseVolume
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction

noncomputable section

/-- The existing terminal integrated coordinates glued to the existing
causal fixed reader, preserving the original supplied fixed tuple. -/
def terminalState {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent tree) :
    Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence :=
  let inputs := terminalMeasurableEquiv tree d input
  (definition73GlueFixedPhase d (terminalData tree terminal).incidence
    (terminalFixedParameters tree d originalFixed inputs terminal) (inputs terminal).1,
    (inputs terminal).2)

section Cut

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "wholePresentations" =>
  generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection

private theorem anchored_output_regularContact (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (regular : ∀ atom : data.incidence.Atom,
      (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) (side : Bool) :
    ∀ atom : (generalCutOutputData data wellFormed selection side).incidence.Atom,
      generalCutOutputParameterizedState data wellFormed selection d side
        (generalCutAnchoredParameters data wellFormed selection d originalFixed
          (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1)
        (generalCutOutputIntegratedInput data wellFormed selection d side
          (generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection d input)) ∈
        (generalCutOutputBranchPresentationFamily data wellFormed selection side
          (wholePresentations presentations) atom).definition73RegularContactStateSet epsilon := by
  intro atom
  have wholeContact := generalCutOriginalState_regularContact wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection d presentations epsilon
      (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) regular
  have outputContact := ((generalCutOutputRealization data wellFormed selection side).definition73RegularContactStateSet_pullback_iff
      (generalCutOutputBranchPresentationFamily data wellFormed selection side
        (wholePresentations presentations) atom)
      (wholePresentations presentations
        (generalCutOutputAtomEquiv data wellFormed selection side atom).val)
      (generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic selection d
        (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2)
      epsilon).mpr (wholeContact _)
  change generalCutOutputState data wellFormed selection side
    (generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic selection d
      (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2) ∈ _ at outputContact
  rw [generalCutAnchoredOutputState_eq_phaseReader] at outputContact
  exact outputContact

variable
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

/-- Free terminals use precisely the inherited free boundary and child input. -/
theorem terminalState_inl (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent free) :
    terminalState (.cut selection free fixed) d originalFixed input (Sum.inl terminal) =
      terminalState free d (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
        (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1
        terminal := rfl

/-- Fixed terminals use the SAME actual outer free tuple; inverse child
reassembly cancels its forward chart, without a source assumption. -/
theorem terminalState_inr (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent fixed) :
    terminalState (.cut selection free fixed) d originalFixed input (Sum.inr terminal) =
      terminalState fixed d
        (generalCutOutputFixedParameters data wellFormed selection d false
          (generalCutAnchoredParameters data wellFormed selection d originalFixed
            (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1))
        (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).2
        terminal := by
  change terminalState fixed d
    (generalCutOutputFixedParameters data wellFormed selection d false
      (generalCutAnchoredParameters data wellFormed selection d originalFixed
        ((terminalMeasurableEquiv free d).symm (terminalMeasurableEquiv free d
          (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1))))
    (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).2 terminal = _
  rw [MeasurableEquiv.symm_apply_apply]

end Cut

/-- Original all-atom regular contact propagates through every actual cut
and complete component, using the already constructed terminal presentations. -/
theorem terminal_regularContact_of_original
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence),
      (∀ atom : data.incidence.Atom,
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
          (presentations atom).definition73RegularContactStateSet epsilon) →
      ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
        terminalState tree d originalFixed input terminal ∈
          (terminalPresentations tree presentations terminal atom).definition73RegularContactStateSet
            epsilon := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations epsilon originalFixed input regular terminal atom
      have contact := ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wellFormed {terminal}).definition73RegularContactStateSet_pullback_iff
          (componentPresentations data wellFormed presentations terminal atom)
          (presentations (atomSigmaEquiv data wellFormed ⟨terminal, atom⟩))
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
          epsilon).mpr (regular _)
      exact (congrArg (fun state => state ∈
        (componentPresentations data wellFormed presentations terminal atom).definition73RegularContactStateSet (d := d) epsilon)
        (pullback_glue data wellFormed d originalFixed input terminal)).mp contact
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro presentations epsilon originalFixed input regular terminal atom
      let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations
      cases terminal with
      | inl terminal =>
          rw [terminalState_inl]
          apply ihFree
            (generalCutOutputBranchPresentationFamily data wellFormed selection true whole)
            epsilon (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
            (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1
            ?_ terminal atom
          intro childAtom
          have contact := anchored_output_regularContact data wellFormed selection d
            presentations epsilon originalFixed input regular true childAtom
          simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original,
            generalCutOutputFixedParameters_anchored_free] using contact
      | inr terminal =>
          rw [terminalState_inr]
          apply ihFixed
            (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
            epsilon
            (generalCutOutputFixedParameters data wellFormed selection d false
              (generalCutAnchoredParameters data wellFormed selection d originalFixed
                (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1))
            (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).2
            ?_ terminal atom
          intro childAtom
          have contact := anchored_output_regularContact data wellFormed selection d
            presentations epsilon originalFixed input regular false childAtom
          simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original] using contact

/-- An arbitrary genuine all-edge source state supplies its literal fixed
restriction; the integrated carrier is not treated as an all-edge carrier. -/
theorem terminal_regularContact_of_allEdge
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (source : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom : data.incidence.Atom,
      source ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d (definition73RestrictFixedPhase d data.incidence source.1)
        (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal ∈
        (terminalPresentations tree presentations terminal atom).definition73RegularContactStateSet
          epsilon := by
  have reconstructed : definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence source.1)
      (definition73RestrictStarPhase d data.incidence source.1) = source.1 := by
    exact congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence
        (definition73RestrictFixedPhase d data.incidence source.1)).apply_symm_apply
          ⟨source.1, fun _ => rfl⟩)
  apply terminal_regularContact_of_original tree d presentations epsilon
  intro atom
  simpa only [reconstructed] using regular atom

/-- Every actual original raw bottom fiber supplies terminal contact
almost everywhere, retaining zero fibers and the original boundary. -/
theorem ae_rawBottomBoundaryKernel_terminal_regularContact
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    ∀ᵐ source ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom,
      ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
        terminalState tree d (definition73RestrictFixedPhase d data.incidence source.1)
          (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal ∈
          (terminalPresentations tree presentations terminal atom).definition73RegularContactStateSet
            epsilon := by
  filter_upwards [schedule.ae_definition73RawBottomBoundaryKernel_contact
    wellFormed.linePathWellFormed presentations epsilon bottom] with source regular
  exact terminal_regularContact_of_allEdge tree d presentations epsilon source regular

/-- The same statement under the genuine original scheduled joint law;
its correlated terminal image is not replaced by independent volume. -/
theorem ae_scheduledRegularJointMeasure_terminal_regularContact
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
        terminalState tree d (definition73RestrictFixedPhase d data.incidence source.1)
          (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal ∈
          (terminalPresentations tree presentations terminal atom).definition73RegularContactStateSet
            epsilon := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    wellFormed.linePathWellFormed presentations epsilon] with source regular
  exact terminal_regularContact_of_allEdge tree d presentations epsilon source regular

end

end Boltzmann.Molecule.ActualCutTreeRegularContact
