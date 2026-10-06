module

public import Boltzmann.Molecule.Definition818ActualTerminalPrefixKernel
public import Boltzmann.Molecule.Definition818ActualTerminalExecutionOrder
public import Boltzmann.Molecule.Definition818FiniteDependentUpdateIntegral

/-!
# Actual component-by-component execution in the printed terminal order

Definition 8.16 / (8.7) and the induction of Proposition 8.18 on page 74.
Each step is the existing normalized actual local law at its constructed
causal boundary. The entire external fixed tuple and current terminal
tuple are retained; only the currently integrated coordinate is updated.
The order is the previously proved global free-before-fixed enumeration.

This constructs the flat execution without a supplied alignment premise.
Its cut-block decomposition is literal chronological concatenation, not
interchange or independent product. Equality with the recursive evaluator is proved in
Definition818ActualFlatExecutionEquality.
Ordinary-profile formalization. No singular Delta or physical-Q assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalOrderedExecution

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalBoundaryCausality ActualTerminalLocalLaws
open ActualTerminalPrefixKernel ActualTerminalExecutionOrder FiniteDependentUpdateIntegral
open GeneralCutFreeFixedParameters ActualTerminalCoordinateChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed) (d : ℕ)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (epsilon : ℝ)
  (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
  (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)

/-- The flat nested integral uses all actual terminal components exactly
once, and every local law is constructed from the actual causal prefix. -/
def terminalOrderedIntegral
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)) → ℝ≥0∞)
    (state : Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)) : ℝ≥0∞ :=
  orderedUpdateIntegral
    (terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles)
    (terminalExecutionOrder tree) Q state

/-- Its continuation is jointly measurable, including the unchanged
original fixed tuple, by the proved local-kernel construction. -/
theorem measurable_terminalOrderedIntegral
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)) → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    Measurable (terminalOrderedIntegral tree d presentations epsilon profiles
      finiteProfiles Q) := by
  letI : ∀ terminal, IsSFiniteKernel
      (terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles terminal) :=
    fun terminal => isSFiniteKernel_terminalConfigurationKernel tree d presentations epsilon
      profiles finiteProfiles terminal
  exact measurable_orderedUpdateIntegral _ _ measurableQ

/-- One actual step evaluates the SAME test on the literal updated tuple
against the SAME terminal law and original causal fixed parameters. -/
theorem terminalStep_eq_localIntegral
    (terminal : TerminalComponent tree)
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)) → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    orderedUpdateIntegral
        (terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles)
        [terminal] Q (originalFixed, inputs) =
      ∫⁻ value, Q (originalFixed, Function.update inputs terminal value)
        ∂terminalLocalKernel tree d presentations epsilon profiles finiteProfiles terminal
          (terminalFixedParameters tree d originalFixed inputs terminal) := by
  change (∫⁻ value, Q (originalFixed, Function.update inputs terminal value)
    ∂terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles terminal
      (originalFixed, inputs)) = _
  rw [terminalConfigurationKernel_apply]

section Cut

variable (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

/-- The global flat execution separates into its full free block and
full fixed block. The second block still sees the actual output of the
first; this statement neither swaps nor independently samples the blocks. -/
theorem terminalOrderedIntegral_cut_blocks
    (Q : (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent (.cut selection free fixed)) →
        Definition73RealAssociatedVariables d
          (terminalData (.cut selection free fixed) part).incidence)) → ℝ≥0∞)
    (state : Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent (.cut selection free fixed)) →
        Definition73RealAssociatedVariables d
          (terminalData (.cut selection free fixed) part).incidence)) :
    terminalOrderedIntegral (.cut selection free fixed) d presentations epsilon profiles
        finiteProfiles Q state =
      orderedUpdateIntegral
        (terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
          profiles finiteProfiles)
        ((terminalExecutionOrder free).map Sum.inl)
        (orderedUpdateIntegral
          (terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
            profiles finiteProfiles)
          ((terminalExecutionOrder fixed).map Sum.inr) Q) state := by
  unfold terminalOrderedIntegral
  rw [terminalExecutionOrder_cut]
  exact orderedUpdateIntegral_append
    (terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon
      profiles finiteProfiles) _ _ Q state

/-- Every free-block local measure is literally the child local law at
the inherited boundary and unchanged free-child terminal configuration. -/
theorem terminalConfigurationKernel_cut_inl
    (terminal : TerminalComponent free)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent (.cut selection free fixed)) →
      Definition73RealAssociatedVariables d
        (terminalData (.cut selection free fixed) part).incidence) :
    let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations
    terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon profiles
        finiteProfiles (.inl terminal) (originalFixed, inputs) =
      terminalConfigurationKernel free d
        (generalCutOutputBranchPresentationFamily data wellFormed selection true whole) epsilon
        (fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val)
        (fun atom point => finiteProfiles
          (generalCutOutputAtomEquiv data wellFormed selection true atom).val point) terminal
        (generalCutFreeFixedParameters data wellFormed selection d originalFixed,
          fun part => inputs (.inl part)) := by
  dsimp only
  rw [terminalConfigurationKernel_apply, terminalConfigurationKernel_apply]
  rfl

/-- Every fixed-block local measure uses the child boundary anchored to
THAT SAME complete free tuple. No earlier mass or fixed coordinate is lost. -/
theorem terminalConfigurationKernel_cut_inr
    (terminal : TerminalComponent fixed)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : (part : TerminalComponent (.cut selection free fixed)) →
      Definition73RealAssociatedVariables d
        (terminalData (.cut selection free fixed) part).incidence) :
    let whole := generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations
    terminalConfigurationKernel (.cut selection free fixed) d presentations epsilon profiles
        finiteProfiles (.inr terminal) (originalFixed, inputs) =
      terminalConfigurationKernel fixed d
        (generalCutOutputBranchPresentationFamily data wellFormed selection false whole) epsilon
        (fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
        (fun atom point => finiteProfiles
          (generalCutOutputAtomEquiv data wellFormed selection false atom).val point) terminal
        (generalCutOutputFixedParameters data wellFormed selection d false
          (generalCutAnchoredParameters data wellFormed selection d originalFixed
            ((terminalMeasurableEquiv free d).symm (fun part => inputs (.inl part)))),
          fun part => inputs (.inr part)) := by
  dsimp only
  rw [terminalConfigurationKernel_apply, terminalConfigurationKernel_apply]
  rfl

end Cut

end

end Boltzmann.Molecule.ActualTerminalOrderedExecution
