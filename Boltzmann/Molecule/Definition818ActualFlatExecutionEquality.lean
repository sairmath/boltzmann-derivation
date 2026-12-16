module

public import Boltzmann.Molecule.Definition818ActualTerminalExecutionBlocks
public import Boltzmann.Molecule.Definition818ActualTerminalLeafExecution
public import Boltzmann.Molecule.Definition818ActualOrderedCutEvaluator

/-!
# Actual flat terminal execution equals the dependent cut evaluator

Formalization of Definition 8.16 / (8.7) and the tree induction
of Proposition 8.18, locked arXiv:2408.07818v3, printed page 74.

Every actual terminal component is updated in its existing global order.
At a cut, the free block is executed before the fixed block, whose boundary
is reconstructed from THAT SAME completed free tuple. The actual inverse
terminal chart retains the whole original joint Q, including isolated
empty-edge components and all real clocks. The equality holds for every
initial terminal tuple, without a measurable-Q, positivity or all-C premise.

The separate original-source corollary uses exactly the existing all-C,
positive-epsilon and measurable finite-profile hypotheses. Both results
concern ordinary profile integration, not native singular contraction,
general C/O source closure or the full physical Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.ActualFlatExecutionEquality

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalPrefixKernel
open ActualTerminalExecutionOrder ActualTerminalOrderedExecution
open ActualTerminalExecutionBlocks ActualTerminalLeafExecution
open ActualOrderedCutEvaluator FiniteDependentUpdateIntegral FixedProfileFluxKernel
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

/-- The constructed flat execution is exactly the actual recursive
free-before-fixed evaluator, for every starting terminal configuration.
The proof preserves the complete test and every dependent boundary. -/
theorem terminalOrderedIntegral_eq_orderedCutEvaluator
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (initialInputs : (part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)
      (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞),
      terminalOrderedIntegral tree d presentations epsilon profiles finiteProfiles
        (fun state => Q ((terminalMeasurableEquiv tree d).symm state.2))
        (originalFixed, initialInputs) =
      orderedCutEvaluator tree d presentations epsilon profiles originalFixed Q := by
  induction tree with
  | leaf data wellFormed =>
      intro presentations epsilon profiles finiteProfiles originalFixed initialInputs Q
      exact terminalOrderedIntegral_leaf data wellFormed d presentations epsilon profiles
        finiteProfiles
        (fun state => Q ((terminalMeasurableEquiv (.leaf data wellFormed) d).symm state.2))
        originalFixed initialInputs
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro presentations epsilon profiles finiteProfiles originalFixed initialInputs Q
      let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations
      let freePresentations :=
        generalCutOutputBranchPresentationFamily data wellFormed selection true whole
      let fixedPresentations :=
        generalCutOutputBranchPresentationFamily data wellFormed selection false whole
      let freeProfiles := fun atom => profiles
        (generalCutOutputAtomEquiv data wellFormed selection true atom).val
      let fixedProfiles := fun atom => profiles
        (generalCutOutputAtomEquiv data wellFormed selection false atom).val
      let freeFinite : ∀ atom point, freeProfiles atom point ≠ ∞ :=
        fun atom point => finiteProfiles
          (generalCutOutputAtomEquiv data wellFormed selection true atom).val point
      let fixedFinite : ∀ atom point, fixedProfiles atom point ≠ ∞ :=
        fun atom point => finiteProfiles
          (generalCutOutputAtomEquiv data wellFormed selection false atom).val point
      let freeInputs : (part : TerminalComponent free) →
          Definition73RealAssociatedVariables d (terminalData free part).incidence :=
        fun part => initialInputs (Sum.inl part)
      let fixedInputs : (part : TerminalComponent fixed) →
          Definition73RealAssociatedVariables d (terminalData fixed part).incidence :=
        fun part => initialInputs (Sum.inr part)
      have joined : Sum.rec freeInputs fixedInputs = initialInputs := by
        funext part
        cases part <;> rfl
      let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
      let freeBoundary :=
        generalCutFreeFixedParameters data wellFormed selection d originalFixed
      let fixedBoundary := fun outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wellFormed selection true).incidence =>
        generalCutOutputFixedParameters data wellFormed selection d false
          (generalCutAnchoredParameters data wellFormed selection d originalFixed outer)
      let source := terminalConfigurationKernel (.cut selection free fixed) d presentations
        epsilon profiles finiteProfiles
      let sourceQ : (Definition73FixedPhaseConfiguration d data.incidence ×
          ((part : TerminalComponent (.cut selection free fixed)) →
            Definition73RealAssociatedVariables d
              (terminalData (.cut selection free fixed) part).incidence)) → ℝ≥0∞ :=
        fun state => Q ((terminalMeasurableEquiv (.cut selection free fixed) d).symm state.2)
      let fixedBlock := orderedUpdateIntegral source
        ((terminalExecutionOrder fixed).map Sum.inr) sourceQ
      let continuation := fun outer : Definition73RealAssociatedVariables d
          (generalCutOutputData data wellFormed selection true).incidence =>
        orderedCutEvaluator fixed d fixedPresentations epsilon fixedProfiles
          (fixedBoundary outer) (fun inner => Q (chart.symm (outer, inner)))
      have fixedBlock_eq :
          (fun state : Definition73FixedPhaseConfiguration d
              (generalCutOutputData data wellFormed selection true).incidence ×
              ((part : TerminalComponent free) →
                Definition73RealAssociatedVariables d (terminalData free part).incidence) =>
            fixedBlock (originalFixed, Sum.rec state.2 fixedInputs)) =
          fun state => continuation ((terminalMeasurableEquiv free d).symm state.2) := by
        funext state
        apply (orderedUpdateIntegral_cut_inr selection free fixed d presentations epsilon
          profiles finiteProfiles (terminalExecutionOrder fixed) originalFixed state.2
          fixedInputs sourceQ).trans
        change terminalOrderedIntegral fixed d fixedPresentations epsilon fixedProfiles
            fixedFinite (fun current => sourceQ (originalFixed, Sum.rec state.2 current.2))
            (fixedBoundary ((terminalMeasurableEquiv free d).symm state.2), fixedInputs) =
          continuation ((terminalMeasurableEquiv free d).symm state.2)
        have tests :
            (fun current : Definition73FixedPhaseConfiguration d
                (generalCutOutputData data wellFormed selection false).incidence ×
                ((part : TerminalComponent fixed) →
                  Definition73RealAssociatedVariables d (terminalData fixed part).incidence) =>
              sourceQ (originalFixed, Sum.rec state.2 current.2)) =
            fun current => Q (chart.symm
              ((terminalMeasurableEquiv free d).symm state.2,
                (terminalMeasurableEquiv fixed d).symm current.2)) := by
          funext current
          let values : (part : TerminalComponent (.cut selection free fixed)) →
              Definition73RealAssociatedVariables d
                (terminalData (.cut selection free fixed) part).incidence :=
            Sum.rec state.2 current.2
          have readback := terminalMeasurableEquiv_symm_cut
            (data := data) (wellFormed := wellFormed) selection free fixed d values
          exact congrArg Q readback
        rw [tests]
        exact ihFixed fixedPresentations epsilon fixedProfiles fixedFinite
          (fixedBoundary ((terminalMeasurableEquiv free d).symm state.2)) fixedInputs
          (fun inner => Q (chart.symm
            ((terminalMeasurableEquiv free d).symm state.2, inner)))
      change terminalOrderedIntegral (.cut selection free fixed) d presentations epsilon
          profiles finiteProfiles sourceQ (originalFixed, initialInputs) =
        orderedCutEvaluator free d freePresentations epsilon freeProfiles freeBoundary continuation
      calc
        terminalOrderedIntegral (.cut selection free fixed) d presentations epsilon profiles
            finiteProfiles sourceQ (originalFixed, initialInputs) =
            terminalOrderedIntegral (.cut selection free fixed) d presentations epsilon profiles
              finiteProfiles sourceQ (originalFixed, Sum.rec freeInputs fixedInputs) := by
                rw [joined]
        _ = orderedUpdateIntegral source ((terminalExecutionOrder free).map Sum.inl)
            fixedBlock (originalFixed, Sum.rec freeInputs fixedInputs) :=
          terminalOrderedIntegral_cut_blocks d presentations epsilon profiles finiteProfiles
            selection free fixed sourceQ (originalFixed, Sum.rec freeInputs fixedInputs)
        _ = terminalOrderedIntegral free d freePresentations epsilon freeProfiles freeFinite
            (fun state => fixedBlock (originalFixed, Sum.rec state.2 fixedInputs))
            (freeBoundary, freeInputs) :=
          orderedUpdateIntegral_cut_inl selection free fixed d presentations epsilon profiles
            finiteProfiles (terminalExecutionOrder free) originalFixed freeInputs fixedInputs
            fixedBlock
        _ = terminalOrderedIntegral free d freePresentations epsilon freeProfiles freeFinite
            (fun state => continuation ((terminalMeasurableEquiv free d).symm state.2))
            (freeBoundary, freeInputs) :=
          congrArg (fun test => terminalOrderedIntegral free d freePresentations epsilon
            freeProfiles freeFinite test (freeBoundary, freeInputs)) fixedBlock_eq
        _ = orderedCutEvaluator free d freePresentations epsilon freeProfiles
            freeBoundary continuation :=
          ihFree freePresentations epsilon freeProfiles freeFinite freeBoundary freeInputs
            continuation

/-- Under the already proved all-C source hypotheses, this SAME global
terminal execution equals the original normalized profile integral.
No terminal source-equivalence or boundary-alignment premise is supplied. -/
theorem terminalOrderedIntegral_eq_original
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    terminalOrderedIntegral tree d presentations epsilon profiles finiteProfiles
      (fun state => Q ((terminalMeasurableEquiv tree d).symm state.2))
      (originalFixed, initialInputs) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      ∫⁻ input, Q input ∂fixedProfileFluxKernel presentations epsilon profiles originalFixed := by
  rw [terminalOrderedIntegral_eq_orderedCutEvaluator tree d presentations epsilon profiles
    finiteProfiles originalFixed initialInputs Q]
  exact orderedCutEvaluator_eq_original tree d allC presentations positive profiles
    measurableProfiles finiteProfiles originalFixed Q measurableQ

end

end Boltzmann.Molecule.ActualFlatExecutionEquality
