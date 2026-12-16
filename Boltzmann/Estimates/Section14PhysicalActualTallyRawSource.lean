module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Section14ActualTallyRetainedSource
public import Boltzmann.Molecule.Definition814FixedTopGeneralCutBoundary
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery
public import Boltzmann.Molecule.Section14RootSegmentRecoveredSource
public import Boltzmann.Molecule.Section14RootSegmentInput
public import Boltzmann.Molecule.Section14TreeClassEmbedding

/-!
# The literal original mixed Q in its complete actual tally raw source

Apply the existing EVERY-root Point4 native comparison to the SAME
original velocity-localized and root-weighted mixed Q and case mask.
The complete actual tally raw kernel is defined before this test and
recovers the complete original regularized state. Its outer BOTTOM law
remains the SAME original retained source marginal, including all C/O
heads, empty leaves and signed clocks. Consumer: physical14.28/P6.1.
No independent terminal native word or final rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14PhysicalActualTallyRawSource
open Classical MeasureTheory ProbabilityTheory Kinetic
open RetainedFixedTopDisintegration Section14RootSegment
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment
open GeneralCutOutputAtomKernel GeneralCutOutputBoundaryKernels
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutRawStateRecovery
open Section14ActualTallyRawSource Section14ActualTallyRetainedSource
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

/-- The complete actual tally source carries the literal original weighted
mixed Q and SAME mask at EACH root. No independent terminal law is assumed. -/
theorem original_mixed_input_actual_tally_raw_source
    (T : (Target).incidence.proposition1217Tally)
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
    let native := retainedFixedTopKernel (Section14RootSegment.schedule Root originalSchedule)
      (TargetWf).linePathWellFormed (presentations Root original) epsilon (fun _ => fixed Root)
    (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
      ∫⁻ bottom, ∫⁻ state, Q (stateRecover Root state) * mask state
        ∂actual_tally_raw_source Target TargetWf T (Section14RootSegment.schedule Root originalSchedule)
          (presentations Root original) epsilon bottom
        ∂(native.map (fun state => definition73BottomEndPhaseRestriction state.1)) := by
  intro Q native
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
  exact initial.trans (retained_tally_source_lintegral Target TargetWf T
    (Section14RootSegment.schedule Root originalSchedule) (presentations Root original)
    positive (fun _ => fixed Root) measurableTest)

end
end Boltzmann.Molecule.Section14PhysicalActualTallyRawSource
