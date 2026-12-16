module

public import Boltzmann.Estimates.Section14OriginalFixedChildCutWord

/-!
# EACH original root keeps its literal mixed Q through the fixed-child word

Apply the existing Point4 source comparison once to the actual original
weighted mixed input, then use the proved two-step actual fixed-child law.
The original V, signed layer domain, root Gaussian and SAME case mask stay
inside the full recovered test. Consumer: physical source side of14.28/P6.1.
The two correlated raw bottom images remain; native terminal substitution
and the final rate are separate remaining obligations.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14PhysicalFixedChildCutWord
open Classical MeasureTheory ProbabilityTheory Kinetic
open RetainedFixedTopDisintegration Section14RootSegment
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment
open TerminalCutSchedule
open GeneralCutOutputBoundaryKernels GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open Section14OriginalFixedChildCutWord
open scoped ENNReal ProbabilityTheory
noncomputable section

private def weightedInput {d : ℕ} (source : MoleculeData) (tau : PositiveLayerWidth)
    (root : source.incidence.Edge) (speed rootWeight : ℝ)
    (f remainder : PhasePoint d → ℝ) (V : Finset source.incidence.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) : ℝ≥0∞ :=
  if ∀ edge : source.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed then
    ENNReal.ofReal (Real.exp (rootWeight * ‖(state.1 root).2‖ ^ 2) *
      |source.section14SubleadingInputQ tau f remainder V state|)
  else 0

private theorem measurable_weightedInput {d : ℕ} (source : MoleculeData)
    (tau : PositiveLayerWidth) (root : source.incidence.Edge) (speed rootWeight : ℝ)
    (f remainder : PhasePoint d → ℝ) (V : Finset source.incidence.Edge)
    (measurableF : Measurable f) (measurableR : Measurable remainder) :
    Measurable (weightedInput source tau root speed rootWeight f remainder V) := by
  have cutoff : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
      ∀ edge : source.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun edge => measurableSet_le (by fun_prop) measurable_const)
  have gaussian : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      Real.exp (rootWeight * ‖(state.1 root).2‖ ^ 2)) := by fun_prop
  exact (ENNReal.measurable_ofReal.comp
    (gaussian.fun_mul (measurable_subleadingInputQ source tau f remainder measurableF measurableR V).abs)).ite
      cutoff measurable_const

variable (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative parameters M)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Unique" => And.left (And.right (And.right (And.right member)))
local notation "Connected" => section14_exact_T_connected member
local notation "Boundary" => M.section14RootBoundary Unique Connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop Unique Connected hasAtom
local notation "Target" => M.section14RegularizedData Unique Connected hasAtom (And.left (And.right (And.right member)))
local notation "TargetWf" => M.section14RegularizedData_wellFormed Unique Connected hasAtom
  (And.left (And.right (And.right member))) (Eq.trans (And.left member) (Eq.symm (And.left (And.right member))))

/-- The SAME original mixed input and mask at EACH original fixed root
have the literal actual fixed-child two-step raw word, with both source
correlations retained and no additional source identity premise. -/
theorem original_mixed_input_two_fixed_child_cut_word
    (first next : Finset (Target).incidence.Atom)
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : FixedTopPhase d (Boundary).data.incidence)
    (tau : PositiveLayerWidth) (speed beta : ℝ)
    (f remainder : PhasePoint d → ℝ) (V : Finset (Boundary).data.incidence.Edge)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (mask : Definition73AllEdgeRealAssociatedVariables d (Target).incidence → ℝ≥0∞)
    (measurableMask : Measurable mask) :
    let Q := weightedInput (Boundary).data tau (Root).1.1 speed
      (Boltzmann.layerBeta parameters.L beta parameters.ell) f remainder V
    let schedule := Section14RootSegment.schedule Root originalSchedule
    let p := presentations Root original
    let native := retainedFixedTopKernel schedule (TargetWf).linePathWellFormed p epsilon
      (fun _ => fixed Root)
    let remaining := generalCutOutputData Target TargetWf first false
    let remainingWf := generalCutOutputData_wellFormed Target TargetWf first false
    let second := Finset.univ.filter (fun atom : remaining.incidence.Atom =>
      (generalCutOutputAtomEquiv Target TargetWf first false atom).val ∈ next)
    let firstSchedule := originalRankWholeCutSchedule Target TargetWf first schedule
    let remainingSchedule := generalCutOutputSchedule Target TargetWf first false firstSchedule
    let secondSchedule := originalRankWholeCutSchedule remaining remainingWf second remainingSchedule
    let firstP := generalCutOriginalBranchPresentationFamily (TargetWf).linePathWellFormed (TargetWf).parentAcyclic first p
    let remainingP := generalCutOutputBranchPresentationFamily Target TargetWf first false firstP
    let secondP := generalCutOriginalBranchPresentationFamily remainingWf.linePathWellFormed remainingWf.parentAcyclic second remainingP
    let recover := fun free secondFree secondFixed =>
      recoverOriginalCutPair Target TargetWf first d
        (free, recoverOriginalCutPair remaining remainingWf second d (secondFree, secondFixed))
    (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
      ∫⁻ firstBottom, ∫⁻ free, ∫⁻ secondBottom, ∫⁻ secondFree, ∫⁻ secondFixed,
        Q (stateRecover Root (recover free secondFree secondFixed)) * mask (recover free secondFree secondFixed)
        ∂(generalCutOutputSchedule remaining remainingWf second false secondSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily remaining remainingWf second false secondP) epsilon
          (generalCutOutputBottomConfiguration remaining remainingWf second false secondBottom)
        ∂(generalCutOutputSchedule remaining remainingWf second true secondSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily remaining remainingWf second true secondP) epsilon
          (generalCutOutputBottomConfiguration remaining remainingWf second true secondBottom)
        ∂((remainingSchedule.definition73RawBottomBoundaryKernel remainingP epsilon
          (generalCutOutputBottomConfiguration Target TargetWf first false firstBottom)).map
          (generalCutTransportedBottom remainingWf.linePathWellFormed remainingWf.parentAcyclic second d))
        ∂(generalCutOutputSchedule Target TargetWf first true firstSchedule).definition73RawBottomBoundaryKernel
          (generalCutOutputBranchPresentationFamily Target TargetWf first true firstP) epsilon
          (generalCutOutputBottomConfiguration Target TargetWf first true firstBottom)
        ∂(native.map (generalCutTransportedBottom (TargetWf).linePathWellFormed (TargetWf).parentAcyclic first d)) := by
  intro Q schedule p native remaining remainingWf second firstSchedule remainingSchedule secondSchedule firstP remainingP secondP recover
  have measurableQ : Measurable Q := measurable_weightedInput (Boundary).data tau (Root).1.1 speed
    (Boltzmann.layerBeta parameters.L beta parameters.ell) f remainder V measurableF measurableR
  let test := fun state : Definition73AllEdgeRealAssociatedVariables d (Target).incidence =>
    Q (stateRecover Root state) * mask state
  have measurableTest : Measurable test :=
    (measurableQ.comp (measurable_stateRecover Root d)).fun_mul measurableMask
  have initial : (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
      ∫⁻ state, test state ∂native := by
    have same := retainedFixedTopKernel_nativeComparison Root originalSchedule
      (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
      (M.section14RootSegment_uniqueFixed Unique Connected hasAtom) original positive fixed
    change _ = ∫⁻ state, test state ∂retainedFixedTopKernel
      (Section14RootSegment.schedule Root originalSchedule)
      (incidence_linePathWellFormed Root (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic)
      (presentations Root original) epsilon (fun _ => fixed Root)
    rw [same]
    trans ∫⁻ state, test (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed
    · apply lintegral_congr
      intro state
      dsimp only [test]
      rw [stateRecover_stateCopy]
    · exact (lintegral_map measurableTest (measurable_stateCopy Root d)).symm
  exact initial.trans (original_fixed_top_two_fixed_child_cuts Target TargetWf first next schedule p
    positive (fun _ => fixed Root) measurableTest)

end
end Boltzmann.Molecule.Section14PhysicalFixedChildCutWord
