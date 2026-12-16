module

public import Boltzmann.Molecule.Definition818ActualTerminalOrderedExecution
public import Mathlib.Data.Sum.Basic

/-!
# Actual child-block transport of terminal update execution

Formalization of the chronological cut-tree induction in
Proposition 8.18, locked arXiv:2408.07818v3, printed page 74.

Any list of actual free-child updates is its child execution with the
entire fixed-child tuple held unchanged. Any list of actual fixed-child
updates is its child execution at the boundary anchored to the SAME
unchanged complete free tuple. The original external fixed tuple remains
the argument of the original joint Q; it is not replaced by the child's
external tuple. Dependent Sum.rec reassembles the literal terminal states.

These are pointwise nested-integral equalities, proved with the actual
one-step laws and lintegral_congr. Lists may be empty or repeat terminals;
Q need not be measurable. No independence, unit mass, source identity,
positivity, all-C, fullness or physical/singular measure assertion is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.ActualTerminalExecutionBlocks

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalPrefixKernel
open ActualTerminalOrderedExecution FiniteDependentUpdateIntegral
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))
  (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)
  (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
  (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)

/-- Any actual free block is the free-child execution with the SAME
original Q and the complete fixed-child tuple retained pointwise. -/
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
    let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations
    orderedUpdateIntegral
        (terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
          profiles finiteProfiles) (order.map Sum.inl) Q
        (originalFixed, Sum.rec freeInputs fixedInputs) =
      orderedUpdateIntegral
        (terminalConfigurationKernel free d
          (generalCutOutputBranchPresentationFamily data wellFormed selection true whole)
          epsilon
          (fun atom => profiles (generalCutOutputAtomEquiv
            data wellFormed selection true atom).val)
          (fun atom point => finiteProfiles
            (generalCutOutputAtomEquiv data wellFormed selection true atom).val point)) order
        (fun state => Q (originalFixed, Sum.rec state.2 fixedInputs))
        (generalCutFreeFixedParameters data wellFormed selection d originalFixed, freeInputs) := by
  dsimp only
  let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection presentations
  let childPresentations :=
    generalCutOutputBranchPresentationFamily data wellFormed selection true whole
  let childProfiles := fun atom => profiles
    (generalCutOutputAtomEquiv data wellFormed selection true atom).val
  let childFinite : ∀ atom point, childProfiles atom point ≠ ∞ :=
    fun atom point => finiteProfiles
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val point
  let source := terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
    profiles finiteProfiles
  let child := terminalConfigurationKernel free d childPresentations epsilon
    childProfiles childFinite
  let boundary := generalCutFreeFixedParameters data wellFormed selection d originalFixed
  change orderedUpdateIntegral source (order.map Sum.inl) Q
      (originalFixed, Sum.rec freeInputs fixedInputs) =
    orderedUpdateIntegral child order
      (fun state => Q (originalFixed, Sum.rec state.2 fixedInputs)) (boundary, freeInputs)
  induction order generalizing freeInputs with
  | nil => rfl
  | cons terminal rest induction =>
      have sameLaw : source (Sum.inl terminal)
          (originalFixed, Sum.rec freeInputs fixedInputs) =
          child terminal (boundary, freeInputs) :=
        terminalConfigurationKernel_cut_inl d presentations epsilon profiles finiteProfiles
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
          (Classical.decEq _) joined
          (Sum.inl terminal) value = Sum.rec (Function.update freeInputs terminal value)
            fixedInputs := by
        funext part
        cases part with
        | inl part =>
            exact Function.update_apply_of_injective joined
              Sum.inl_injective terminal value part
        | inr part =>
            exact @Function.update_of_ne (TerminalComponent (.cut selection free fixed))
              (fun part => Definition73RealAssociatedVariables d
                (terminalData (.cut selection free fixed) part).incidence)
              (Classical.decEq _) (Sum.inr part) (Sum.inl terminal)
              Sum.inr_ne_inl value joined
      exact (congrArg
        (fun values => orderedUpdateIntegral source (rest.map Sum.inl) Q
          (originalFixed, values))
        updated).trans
          (induction (Function.update freeInputs terminal value))

/-- Any actual fixed block is the fixed-child execution at the boundary
anchored to the SAME held free tuple, retaining original b in the joint Q. -/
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
    let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations
    orderedUpdateIntegral
        (terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
          profiles finiteProfiles) (order.map Sum.inr) Q
        (originalFixed, Sum.rec freeInputs fixedInputs) =
      orderedUpdateIntegral
        (terminalConfigurationKernel fixed d
          (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
          epsilon
          (fun atom => profiles (generalCutOutputAtomEquiv
            data wellFormed selection false atom).val)
          (fun atom point => finiteProfiles
            (generalCutOutputAtomEquiv data wellFormed selection false atom).val point)) order
        (fun state => Q (originalFixed, Sum.rec freeInputs state.2))
        (generalCutOutputFixedParameters data wellFormed selection d false
          (generalCutAnchoredParameters data wellFormed selection d originalFixed
            ((terminalMeasurableEquiv free d).symm freeInputs)), fixedInputs) := by
  dsimp only
  let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection presentations
  let childPresentations :=
    generalCutOutputBranchPresentationFamily data wellFormed selection false whole
  let childProfiles := fun atom => profiles
    (generalCutOutputAtomEquiv data wellFormed selection false atom).val
  let childFinite : ∀ atom point, childProfiles atom point ≠ ∞ :=
    fun atom point => finiteProfiles
      (generalCutOutputAtomEquiv data wellFormed selection false atom).val point
  let source := terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
    profiles finiteProfiles
  let child := terminalConfigurationKernel fixed d childPresentations epsilon
    childProfiles childFinite
  let boundary := generalCutOutputFixedParameters data wellFormed selection d false
    (generalCutAnchoredParameters data wellFormed selection d originalFixed
      ((terminalMeasurableEquiv free d).symm freeInputs))
  change orderedUpdateIntegral source (order.map Sum.inr) Q
      (originalFixed, Sum.rec freeInputs fixedInputs) =
    orderedUpdateIntegral child order
      (fun state => Q (originalFixed, Sum.rec freeInputs state.2)) (boundary, fixedInputs)
  induction order generalizing fixedInputs with
  | nil => rfl
  | cons terminal rest induction =>
      have sameLaw : source (Sum.inr terminal)
          (originalFixed, Sum.rec freeInputs fixedInputs) =
          child terminal (boundary, fixedInputs) :=
        terminalConfigurationKernel_cut_inr d presentations epsilon profiles finiteProfiles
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
          (Classical.decEq _) joined
          (Sum.inr terminal) value = Sum.rec freeInputs
            (Function.update fixedInputs terminal value) := by
        funext part
        cases part with
        | inl part =>
            exact @Function.update_of_ne (TerminalComponent (.cut selection free fixed))
              (fun part => Definition73RealAssociatedVariables d
                (terminalData (.cut selection free fixed) part).incidence)
              (Classical.decEq _) (Sum.inl part) (Sum.inr terminal)
              Sum.inl_ne_inr value joined
        | inr part =>
            exact Function.update_apply_of_injective joined
              Sum.inr_injective terminal value part
      exact (congrArg
        (fun values => orderedUpdateIntegral source (rest.map Sum.inr) Q
          (originalFixed, values))
        updated).trans
          (induction (Function.update fixedInputs terminal value))

end

end Boltzmann.Molecule.ActualTerminalExecutionBlocks
