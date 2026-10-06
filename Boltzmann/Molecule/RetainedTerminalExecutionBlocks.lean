module

public import Boltzmann.Molecule.RetainedTerminalLocalLaws
public import Boltzmann.Molecule.Definition818FiniteDependentUpdateIntegral
public import Mathlib.Data.Sum.Basic

/-!
# Actual retained terminal child-update blocks

The existing chronological coordinate-update integral is specialized to
the independently defined retained terminal laws, not ordinary profiles.
Every free block holds the entire fixed tuple; every fixed block receives
the SAME completed free tuple in its existing anchored boundary. The joint
test still receives the original external fixed tuple. Empty lists and
repeated terminals preserve their actual masses, with no independence,
normalization, source identity or measurable-test premise.

This is literal execution algebra. Top-only source applicability and the
complete raw-coordinate recovery are supplied separately in the consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedTerminalExecutionBlocks

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart RetainedTerminalLocalLaws
open FiniteDependentUpdateIntegral GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))
  (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)

/-- The genuine retained free-child updates preserve every held fixed
coordinate and the SAME external original fixed tuple in the joint test. -/
theorem orderedUpdateIntegral_cut_inl
    (order : List (TerminalComponent free))
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (freeInputs : (part : TerminalComponent free) →
      Definition73RealAssociatedVariables d (terminalData free part).incidence)
    (fixedInputs : (part : TerminalComponent fixed) →
      Definition73RealAssociatedVariables d (terminalData fixed part).incidence)
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent (.cut selection free fixed)) →
        Definition73RealAssociatedVariables d
          (terminalData (.cut selection free fixed) part).incidence)) → ℝ≥0∞) :
    let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic selection presentations
    orderedUpdateIntegral
        (retainedTerminalConfigurationKernel (.cut selection free fixed) d presentations epsilon)
        (order.map Sum.inl) Q (originalFixed, Sum.rec freeInputs fixedInputs) =
      orderedUpdateIntegral
        (retainedTerminalConfigurationKernel free d
          (generalCutOutputBranchPresentationFamily data wf selection true whole) epsilon) order
        (fun state => Q (originalFixed, Sum.rec state.2 fixedInputs))
        (generalCutFreeFixedParameters data wf selection d originalFixed, freeInputs) := by
  dsimp only
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  let childPresentations := generalCutOutputBranchPresentationFamily data wf selection true whole
  let source := retainedTerminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
  let child := retainedTerminalConfigurationKernel free d childPresentations epsilon
  let boundary := generalCutFreeFixedParameters data wf selection d originalFixed
  change orderedUpdateIntegral source (order.map Sum.inl) Q
      (originalFixed, Sum.rec freeInputs fixedInputs) =
    orderedUpdateIntegral child order
      (fun state => Q (originalFixed, Sum.rec state.2 fixedInputs)) (boundary, freeInputs)
  induction order generalizing freeInputs with
  | nil => rfl
  | cons terminal rest ih =>
      have sameLaw : source (Sum.inl terminal)
          (originalFixed, Sum.rec freeInputs fixedInputs) =
          child terminal (boundary, freeInputs) :=
        retainedTerminalConfigurationKernel_cut_inl d presentations epsilon
          selection free fixed terminal originalFixed (Sum.rec freeInputs fixedInputs)
      change (∫⁻ value, orderedUpdateIntegral source (rest.map Sum.inl) Q
          (originalFixed, Function.update (Sum.rec freeInputs fixedInputs) (Sum.inl terminal) value)
          ∂source (Sum.inl terminal) (originalFixed, Sum.rec freeInputs fixedInputs)) =
        ∫⁻ value, orderedUpdateIntegral child rest
          (fun state => Q (originalFixed, Sum.rec state.2 fixedInputs))
          (boundary, Function.update freeInputs terminal value) ∂child terminal (boundary, freeInputs)
      rw [sameLaw]
      apply lintegral_congr
      intro value
      let joined : (part : TerminalComponent (.cut selection free fixed)) →
          Definition73RealAssociatedVariables d
            (terminalData (.cut selection free fixed) part).incidence :=
        Sum.rec freeInputs fixedInputs
      have updated : @Function.update (TerminalComponent (.cut selection free fixed))
          (fun part => Definition73RealAssociatedVariables d
            (terminalData (.cut selection free fixed) part).incidence)
          (Classical.decEq _) joined (Sum.inl terminal) value =
          Sum.rec (Function.update freeInputs terminal value) fixedInputs := by
        funext part
        cases part with
        | inl part =>
            exact Function.update_apply_of_injective joined Sum.inl_injective terminal value part
        | inr part =>
            exact @Function.update_of_ne (TerminalComponent (.cut selection free fixed))
              (fun part => Definition73RealAssociatedVariables d
                (terminalData (.cut selection free fixed) part).incidence)
              (Classical.decEq _) (Sum.inr part) (Sum.inl terminal)
              Sum.inr_ne_inl value joined
      exact (congrArg (fun values => orderedUpdateIntegral source (rest.map Sum.inl) Q
        (originalFixed, values)) updated).trans (ih (Function.update freeInputs terminal value))

/-- Fixed-child updates receive the boundary anchored to the SAME held
complete free tuple, without replacing the original test's fixed input. -/
theorem orderedUpdateIntegral_cut_inr
    (order : List (TerminalComponent fixed))
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (freeInputs : (part : TerminalComponent free) →
      Definition73RealAssociatedVariables d (terminalData free part).incidence)
    (fixedInputs : (part : TerminalComponent fixed) →
      Definition73RealAssociatedVariables d (terminalData fixed part).incidence)
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent (.cut selection free fixed)) →
        Definition73RealAssociatedVariables d
          (terminalData (.cut selection free fixed) part).incidence)) → ℝ≥0∞) :
    let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic selection presentations
    orderedUpdateIntegral
        (retainedTerminalConfigurationKernel (.cut selection free fixed) d presentations epsilon)
        (order.map Sum.inr) Q (originalFixed, Sum.rec freeInputs fixedInputs) =
      orderedUpdateIntegral
        (retainedTerminalConfigurationKernel fixed d
          (generalCutOutputBranchPresentationFamily data wf selection false whole) epsilon) order
        (fun state => Q (originalFixed, Sum.rec freeInputs state.2))
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed
            ((terminalMeasurableEquiv free d).symm freeInputs)), fixedInputs) := by
  dsimp only
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  let childPresentations := generalCutOutputBranchPresentationFamily data wf selection false whole
  let source := retainedTerminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
  let child := retainedTerminalConfigurationKernel fixed d childPresentations epsilon
  let boundary := generalCutOutputFixedParameters data wf selection d false
    (generalCutAnchoredParameters data wf selection d originalFixed
      ((terminalMeasurableEquiv free d).symm freeInputs))
  change orderedUpdateIntegral source (order.map Sum.inr) Q
      (originalFixed, Sum.rec freeInputs fixedInputs) =
    orderedUpdateIntegral child order
      (fun state => Q (originalFixed, Sum.rec freeInputs state.2)) (boundary, fixedInputs)
  induction order generalizing fixedInputs with
  | nil => rfl
  | cons terminal rest ih =>
      have sameLaw : source (Sum.inr terminal)
          (originalFixed, Sum.rec freeInputs fixedInputs) =
          child terminal (boundary, fixedInputs) :=
        retainedTerminalConfigurationKernel_cut_inr d presentations epsilon
          selection free fixed terminal originalFixed (Sum.rec freeInputs fixedInputs)
      change (∫⁻ value, orderedUpdateIntegral source (rest.map Sum.inr) Q
          (originalFixed, Function.update (Sum.rec freeInputs fixedInputs) (Sum.inr terminal) value)
          ∂source (Sum.inr terminal) (originalFixed, Sum.rec freeInputs fixedInputs)) =
        ∫⁻ value, orderedUpdateIntegral child rest
          (fun state => Q (originalFixed, Sum.rec freeInputs state.2))
          (boundary, Function.update fixedInputs terminal value) ∂child terminal (boundary, fixedInputs)
      rw [sameLaw]
      apply lintegral_congr
      intro value
      let joined : (part : TerminalComponent (.cut selection free fixed)) →
          Definition73RealAssociatedVariables d
            (terminalData (.cut selection free fixed) part).incidence :=
        Sum.rec freeInputs fixedInputs
      have updated : @Function.update (TerminalComponent (.cut selection free fixed))
          (fun part => Definition73RealAssociatedVariables d
            (terminalData (.cut selection free fixed) part).incidence)
          (Classical.decEq _) joined (Sum.inr terminal) value =
          Sum.rec freeInputs (Function.update fixedInputs terminal value) := by
        funext part
        cases part with
        | inl part =>
            exact @Function.update_of_ne (TerminalComponent (.cut selection free fixed))
              (fun part => Definition73RealAssociatedVariables d
                (terminalData (.cut selection free fixed) part).incidence)
              (Classical.decEq _) (Sum.inl part) (Sum.inr terminal)
              Sum.inl_ne_inr value joined
        | inr part =>
            exact Function.update_apply_of_injective joined Sum.inr_injective terminal value part
      exact (congrArg (fun values => orderedUpdateIntegral source (rest.map Sum.inr) Q
        (originalFixed, values)) updated).trans (ih (Function.update fixedInputs terminal value))

end

end Boltzmann.Molecule.RetainedTerminalExecutionBlocks
