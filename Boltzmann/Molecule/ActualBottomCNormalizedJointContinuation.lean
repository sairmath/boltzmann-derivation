module

public import Boltzmann.Molecule.NormalizedTerminalUpdateIntegral
public import Boltzmann.Molecule.ActualBottomCFlatTerminalConsumer
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Actual bottom-C normalized continuation of a complete joint test

The actual normal-C LAST/co-singleton source feeds the existing normalized
complete terminal word. Its test retains BOTH the supplied free raw state
and the complete recovered original raw state. Joint measurability of this
continuation follows from the existing chronological s-finite kernel,
comapped along the actual copied boundary and the supplied initial tuple.

Only the original epsilon factor is split into the actual free and fixed
factors. The fixed factor is already distributed over the SAME terminal
word. No source, support, boundary-matching or continuation-measurability
premise is introduced. Original free empty components and signed clocks
remain. This is the local C-LAST source, not general mixed/P8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomCNormalizedJointContinuation

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalCNativeSource ActualNormalThreeAngularChart
open ActualNormalCNativeAngular
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalExecutionOrder FiniteDependentUpdateIntegral
open NormalizedTerminalUpdateIntegral
open NonfullFixedCoordinateTransfer RetainedBottomStarFiber
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => generalCutOutputData source wf S false
local notation "Fixed" => MoleculeData.incidence B
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false

private theorem fixed_end_isBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    ∀ edge : (Fixed).Edge, edge ∈ (Fixed).fixedEndEdges → (Fixed).IsBottomEnd edge :=
  ActualSingleFixedNativeChart.fixedEnd_isBottomEnd
    (nativeAtom source wf site shape)
    (nativePresentations source wf site full kind shape presentations)
    (fixedShape source wf site full kind shape schedule last presentations
      (nativeAtom source wf site shape))

/-- The normalized terminal word retains the actual free variable inside
the SAME complete joint Q, with the literal current copied bottom boundary. -/
def normalizedJointContinuation
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) {d : ℕ} (epsilon : ℝ)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) : ℝ≥0∞ :=
  let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
  let boundary := fixedBottomToAllFixed B bottom (copiedBottom source wf site full state)
  orderedUpdateIntegral
    (normalizedRetainedTerminalConfigurationKernel tree d
      (nativePresentations source wf site full kind shape presentations) epsilon)
    (terminalExecutionOrder tree)
    (fun current => Q (state, recoverOriginalCutPair source wf S d
      (state, (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
        ((terminalMeasurableEquiv tree d).symm current.2, boundary))))
    (boundary, initialInputs)

/-- Measurability includes the dependence of Q on the entire actual free
state. The copied boundary, raw recovery and chronological continuation
are proved measurable here, not assumed from a source-support identity. -/
theorem measurable_normalizedJointContinuation
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) {d : ℕ} (epsilon : ℝ)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (normalizedJointContinuation source wf site full kind shape
      schedule last presentations tree epsilon initialInputs Q) := by
  let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
  let boundary : Definition73AllEdgeRealAssociatedVariables d (Free) →
      Definition73FixedPhaseConfiguration d (Fixed) := fun state =>
    fixedBottomToAllFixed B bottom (copiedBottom source wf site full state)
  have hboundary : Measurable boundary :=
    (measurable_fixedBottomToAllFixed B bottom).comp
      (measurable_copiedBottom source wf site full)
  let Config := Definition73FixedPhaseConfiguration d (Fixed) ×
    ((part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
  let laws := normalizedRetainedTerminalConfigurationKernel tree d
    (nativePresentations source wf site full kind shape presentations) epsilon
  letI : ∀ part, IsSFiniteKernel (laws part) := fun part =>
    isSFiniteKernel_normalizedRetainedTerminalConfigurationKernel tree d
      (nativePresentations source wf site full kind shape presentations) epsilon part
  let chart := @nonfullFixedCoordinateMeasurableEquiv (Fixed) d
  let body : Definition73AllEdgeRealAssociatedVariables d (Free) × Config → ℝ≥0∞ :=
    fun pair => Q (pair.1, recoverOriginalCutPair source wf S d
      (pair.1, chart.symm
        ((terminalMeasurableEquiv tree d).symm pair.2.2, boundary pair.1)))
  have hbody : Measurable body :=
    hQ.comp (measurable_fst.prodMk
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_fst.prodMk (chart.symm.measurable.comp
          (((terminalMeasurableEquiv tree d).symm.measurable.comp measurable_snd.snd).prodMk
            (hboundary.comp measurable_fst))))))
  let start : Definition73AllEdgeRealAssociatedVariables d (Free) → Config :=
    fun state => (boundary state, initialInputs)
  have hstart : Measurable start := hboundary.prodMk measurable_const
  let K := (chronologicalKernel laws (terminalExecutionOrder tree)).comap start hstart
  have integrated : Measurable (fun state => ∫⁻ current, body (state, current) ∂K state) :=
    hbody.lintegral_kernel_prod_right' (κ := K)
  have same : normalizedJointContinuation source wf site full kind shape
      schedule last presentations tree epsilon initialInputs Q =
      (fun state => ∫⁻ current, body (state, current) ∂K state) := by
    funext state
    change orderedUpdateIntegral laws (terminalExecutionOrder tree)
      (fun current => body (state, current)) (start state) = _
    simpa only [K, Kernel.comap_apply, Function.comp_def] using
      (lintegral_chronologicalKernel laws (terminalExecutionOrder tree)
        (hbody.comp (f := fun current : Config => (state, current))
          (measurable_const.prodMk measurable_id)) (start state)).symm
  rw [same]
  exact integrated

/-- Genuine original/free JOINT source with the original epsilon factor
distributed into the same normalized fixed-terminal word. No factor is
canceled and no local or global mass is assumed finite or equal to one. -/
theorem lintegral_original_joint_eq_free_normalized_continuation
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
      (∫⁻ original, Q (actualFreeReader source wf site original, original)
        ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ∫⁻ state, normalizedJointContinuation source wf site full kind shape
          schedule last presentations tree epsilon initialInputs Q state
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  unfold normalizedJointContinuation
  dsimp only
  rw [ActualBottomCFlatTerminalConsumer.lintegral_original_joint_eq_free_terminal_execution
    source wf site full kind shape schedule last presentations tree
    originalSchedule originalPresentations hd he initialInputs hQ]
  have scalar : ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) := by
    have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d (Free) epsilon :=
      zpow_nonneg he.le _
    rw [← generalCutOutput_associatedEpsilonFactor_mul source wf S d he.ne',
      ENNReal.ofReal_mul nonnegative]
  rw [scalar, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro state
  exact (orderedUpdateIntegral_normalized_terminalExecutionOrder tree d
    (nativePresentations source wf site full kind shape presentations) he _ _ initialInputs).symm

end

end Boltzmann.Molecule.ActualBottomCNormalizedJointContinuation
