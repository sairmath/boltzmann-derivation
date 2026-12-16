module

public import Boltzmann.Estimates.Section14FirstCutNativePhysicalIntegral
public import Boltzmann.Estimates.Section14CanonicalNextCutNativeSource
public import Boltzmann.Estimates.Section14PhysicalFixedChildCutWord

/-!
# Original weighted mixed Q in the actual first native source

Use Point4's existing original-root comparison for the SAME weighted
mixed input and actual case mask, then consume the proved complete first
native source. The original Gaussian, V, speed cutoff, signed layer
domain and full recovered test remain inside the integral. This is the
physical14.28/P6.1/Theorem1 consumer of that source, for a selected last C.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14PhysicalFirstCutNativeSource

open Classical MeasureTheory ProbabilityTheory Kinetic
open RetainedFixedTopDisintegration Section14RootSegment
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open TerminalCutSchedule TerminalFreeFixedBoundary TerminalCutTopCoordinates
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open Section14FirstCutAllFixedSource Section14FirstCutNativePhysicalIntegral
open GeneralCutRawStateRecovery BackwardPrefixSuccessor RegularJointBackwardAssembly
open TerminalFreeBackwardKernel Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutBackwardPhysicalSource
open Section14NextCutAllFixedSource Section14NextCutFreeNativeInput
open Section14CanonicalNextCutNativeSource
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem root_segment_fixed_top {B : RawIncidence}
    (root : FixedTopEdge B) (path : B.LinePathWellFormed)
    (unique : ∀ edge : B.Edge, B.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (edge : (incidence root).Edge) (member : edge ∈ (incidence root).fixedEndEdges) :
    (incidence root).IsTopEnd edge := by
  have form : (raw root).edgeForm edge = .nonemptyEnd .fixed :=
    ((incidence root).mem_fixedEndEdges edge).mp member
  obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
  · rw [raw_edgeForm_named] at form
    apply (unchanged_isTopEnd_iff root original).mpr
    rw [unique original.val form]
    exact root.1.property
  · cases side with
    | bottom => rw [raw_edgeForm_named] at form; cases form
    | top => exact split_top_isTopEnd root path original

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

private theorem target_fixed_top (edge : (Target).incidence.Edge)
    (fixed : edge ∈ (Target).incidence.fixedEndEdges) : (Target).incidence.IsTopEnd edge :=
  root_segment_fixed_top Root (Boundary).wellFormed.linePathWellFormed
    (M.section14RootSegment_uniqueFixed Unique Connected hasAtom) edge fixed

/-- EACH original supplied root keeps the literal weighted mixed Q and
actual case mask in the SAME recovered first native source. Terminality
and selected-C are explicit conditions on the original-rank schedule. -/
theorem original_mixed_input_first_native_source
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    (last : Fin (Target).incidence.atomCount)
    (hlast : last.val + 1 = (Target).incidence.atomCount)
    (selectedC : (Target).incidence.atomKind
      ((Section14RootSegment.schedule Root originalSchedule).atomAt last) = .C)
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
    let selection := ({schedule.atomAt last} : Finset (Target).incidence.Atom)
    let free := generalCutOutputData Target TargetWf selection true
    let freeWf := generalCutOutputData_wellFormed Target TargetWf selection true
    let freeSchedule := terminalOutputSchedule Target TargetWf schedule last true
    let freeP := terminalFreePresentations Target TargetWf schedule last p
    let copied := fun (freeState : Definition73AllEdgeRealAssociatedVariables d free.incidence) =>
      fun edge : Definition73FixedEdge (generalCutOutputData Target TargetWf selection false).incidence =>
      generalCutFixedPhaseFromFree Target TargetWf selection d
        (fixedTopToAllFixed Target (target_fixed_top parameters M member hasAtom) (fun _ => fixed Root))
        (definition73RestrictStarPhase d free.incidence freeState.1)
        (generalCutOutputFixedEdge Target TargetWf selection false edge)
    (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
      ∫⁻ freeState, ∫⁻ fixedState,
        Q (stateRecover Root (recoverOriginalCutPair Target TargetWf selection d (freeState, fixedState))) *
          mask (recoverOriginalCutPair Target TargetWf selection d (freeState, fixedState))
        ∂allFixedKernel Target TargetWf schedule last hlast
          (target_fixed_top parameters M member hasAtom) p epsilon (copied freeState)
        ∂retainedFixedTopKernel freeSchedule freeWf.linePathWellFormed freeP epsilon
          (terminalFreeFixedTop Target TargetWf schedule last hlast (fun _ => fixed Root)) := by
  intro Q schedule p selection free freeWf freeSchedule freeP copied
  have measurableQ : Measurable Q := measurable_weightedInput (Boundary).data tau (Root).1.1 speed
    (Boltzmann.layerBeta parameters.L beta parameters.ell) f remainder V measurableF measurableR
  let test := fun state : Definition73AllEdgeRealAssociatedVariables d (Target).incidence =>
    Q (stateRecover Root state) * mask state
  have measurableTest : Measurable test :=
    (measurableQ.comp (measurable_stateRecover Root d)).fun_mul measurableMask
  have same := retainedFixedTopKernel_nativeComparison Root originalSchedule
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed Unique Connected hasAtom) original positive fixed
  have initial : (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
      ∫⁻ state, test state ∂retainedFixedTopKernel schedule (TargetWf).linePathWellFormed p epsilon
        (fun _ => fixed Root) := by
    rw [same]
    trans ∫⁻ state, test (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed
    · apply lintegral_congr
      intro state
      dsimp only [test]
      rw [stateRecover_stateCopy]
    · exact (lintegral_map measurableTest (measurable_stateCopy Root d)).symm
  exact initial.trans (first_cut_native_physical_integral Target TargetWf schedule last hlast
    (target_fixed_top parameters M member hasAtom) p selectedC positive (fun _ => fixed Root) measurableTest)

/-- EACH original root preserves its literal weighted Q through the first
native cut and the SAME actual remainder's next terminal selected-C source.
All copied tuples are chosen by their own actual free states before Q. -/
theorem original_mixed_input_next_backward_source
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    (last : Fin (Target).incidence.atomCount)
    (hlast : last.val + 1 = (Target).incidence.atomCount)
    (selectedC : (Target).incidence.atomKind
      ((Section14RootSegment.schedule Root originalSchedule).atomAt last) = .C)
    (nextLast : Fin (generalCutOutputData Target TargetWf
      {(Section14RootSegment.schedule Root originalSchedule).atomAt last} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData Target TargetWf
      {(Section14RootSegment.schedule Root originalSchedule).atomAt last} false).incidence.atomCount)
    (nextC : (generalCutOutputData Target TargetWf
      {(Section14RootSegment.schedule Root originalSchedule).atomAt last} false).incidence.atomKind
        ((terminalOutputSchedule Target TargetWf (Section14RootSegment.schedule Root originalSchedule)
          last false).atomAt nextLast) = .C)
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
    let selection := ({schedule.atomAt last} : Finset (Target).incidence.Atom)
    let free := generalCutOutputData Target TargetWf selection true
    let freeWf := generalCutOutputData_wellFormed Target TargetWf selection true
    let freeSchedule := terminalOutputSchedule Target TargetWf schedule last true
    let freeP := terminalFreePresentations Target TargetWf schedule last p
    let source := generalCutOutputData Target TargetWf selection false
    let sourceWf := generalCutOutputData_wellFormed Target TargetWf selection false
    let sourceSchedule := terminalOutputSchedule Target TargetWf schedule last false
    let sourceP := terminalFixedPresentations Target TargetWf schedule last p
    let copied := fun (freeState : Definition73AllEdgeRealAssociatedVariables d free.incidence) =>
      fun edge : Definition73FixedEdge source.incidence =>
      generalCutFixedPhaseFromFree Target TargetWf selection d
        (fixedTopToAllFixed Target (target_fixed_top parameters M member hasAtom) (fun _ => fixed Root))
        (definition73RestrictStarPhase d free.incidence freeState.1)
        (generalCutOutputFixedEdge Target TargetWf selection false edge)
    let targetWf := generalCutOutputData_wellFormed source sourceWf {sourceSchedule.atomAt nextLast} false
    let targetSchedule := terminalOutputSchedule source sourceWf sourceSchedule nextLast false
    let targetP := terminalFixedPresentations source sourceWf sourceSchedule nextLast sourceP
    let top := fun freeState other =>
      (allFixedSplit Target TargetWf schedule last hlast
        (target_fixed_top parameters M member hasAtom)).symm (copied freeState, other)
    let recovered := fun freeState other step targetState =>
      recoverOriginalCutPair Target TargetWf selection d
        (freeState, recoverOriginalCutPair source sourceWf {sourceSchedule.atomAt nextLast} d
          (terminalFreeStepState source sourceWf sourceSchedule nextLast nextTerminal sourceP
            (top freeState other) step, targetState))
    (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
      ∫⁻ freeState, (∫⁻ other : Section14FirstCutComplementVolume.OtherPhase Target TargetWf schedule last d,
        ∫⁻ step, ∫⁻ targetState,
          Q (stateRecover Root (recovered freeState other step targetState)) *
            mask (recovered freeState other step targetState)
          ∂backwardRegularStateKernel targetSchedule targetWf.linePathWellFormed targetP epsilon
            (firstCutLive source sourceWf sourceSchedule nextLast
              (firstCutStandardFixed source sourceWf sourceSchedule nextLast nextTerminal sourceP
                (copied freeState) (top freeState other) step) step.2)
          ∂actualReverseLiveKernel sourceSchedule sourceWf.linePathWellFormed sourceP nextLast epsilon
            (top freeState other))
        ∂retainedFixedTopKernel freeSchedule freeWf.linePathWellFormed freeP epsilon
          (terminalFreeFixedTop Target TargetWf schedule last hlast (fun _ => fixed Root)) := by
  intro Q schedule p selection free freeWf freeSchedule freeP source sourceWf sourceSchedule sourceP
    copied targetWf targetSchedule targetP top recovered
  have measurableQ : Measurable Q := measurable_weightedInput (Boundary).data tau (Root).1.1 speed
    (Boltzmann.layerBeta parameters.L beta parameters.ell) f remainder V measurableF measurableR
  have first := original_mixed_input_first_native_source parameters M member hasAtom
    originalSchedule original last hlast selectedC d positive fixed tau speed beta f remainder V
    measurableF measurableR mask measurableMask
  refine first.trans ?_
  apply lintegral_congr
  intro freeState
  let test := fun sourceState : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
    Q (stateRecover Root (recoverOriginalCutPair Target TargetWf selection d (freeState, sourceState))) *
      mask (recoverOriginalCutPair Target TargetWf selection d (freeState, sourceState))
  have hreader : Measurable (fun sourceState : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      recoverOriginalCutPair Target TargetWf selection d (freeState, sourceState)) :=
    (measurable_recoverOriginalCutPair Target TargetWf selection d).comp
      (measurable_const.prodMk measurable_id)
  have htest : Measurable test :=
    (measurableQ.comp ((measurable_stateRecover Root d).comp hreader)).fun_mul
      (measurableMask.comp hreader)
  have native := all_fixed_remainder_source_lintegral Target TargetWf schedule last hlast
    (target_fixed_top parameters M member hasAtom) p epsilon (copied freeState) htest
  refine native.trans ?_
  apply lintegral_congr
  intro other
  exact next_cut_backward_physical_source Target TargetWf schedule last hlast
    (target_fixed_top parameters M member hasAtom) sourceSchedule nextLast nextTerminal sourceP nextC
    positive (copied freeState) other htest

/-- EACH original supplied root retains its exact weighted Q and mask
through two actual native cuts. Each full free state chooses its OWN next
copied tuple before the genuine all-fixed remainder source. -/
theorem original_mixed_input_second_native_source
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    (last : Fin (Target).incidence.atomCount)
    (hlast : last.val + 1 = (Target).incidence.atomCount)
    (selectedC : (Target).incidence.atomKind
      ((Section14RootSegment.schedule Root originalSchedule).atomAt last) = .C)
    (nextLast : Fin (generalCutOutputData Target TargetWf
      {(Section14RootSegment.schedule Root originalSchedule).atomAt last} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData Target TargetWf
      {(Section14RootSegment.schedule Root originalSchedule).atomAt last} false).incidence.atomCount)
    (nextC : (generalCutOutputData Target TargetWf
      {(Section14RootSegment.schedule Root originalSchedule).atomAt last} false).incidence.atomKind
        ((terminalOutputSchedule Target TargetWf (Section14RootSegment.schedule Root originalSchedule)
          last false).atomAt nextLast) = .C)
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
    let selection := ({schedule.atomAt last} : Finset (Target).incidence.Atom)
    let free := generalCutOutputData Target TargetWf selection true
    let freeWf := generalCutOutputData_wellFormed Target TargetWf selection true
    let freeSchedule := terminalOutputSchedule Target TargetWf schedule last true
    let freeP := terminalFreePresentations Target TargetWf schedule last p
    let source := generalCutOutputData Target TargetWf selection false
    let sourceWf := generalCutOutputData_wellFormed Target TargetWf selection false
    let sourceSchedule := terminalOutputSchedule Target TargetWf schedule last false
    let sourceP := terminalFixedPresentations Target TargetWf schedule last p
    let copied := fun (freeState : Definition73AllEdgeRealAssociatedVariables d free.incidence) =>
      fun edge : Definition73FixedEdge source.incidence =>
      generalCutFixedPhaseFromFree Target TargetWf selection d
        (fixedTopToAllFixed Target (target_fixed_top parameters M member hasAtom) (fun _ => fixed Root))
        (definition73RestrictStarPhase d free.incidence freeState.1)
        (generalCutOutputFixedEdge Target TargetWf selection false edge)
    let nextSelection := ({sourceSchedule.atomAt nextLast} : Finset source.incidence.Atom)
    let nextFree := generalCutOutputData source sourceWf nextSelection true
    let nextFreeWf := generalCutOutputData_wellFormed source sourceWf nextSelection true
    let nextFreeSchedule := terminalOutputSchedule source sourceWf sourceSchedule nextLast true
    let nextFreeP := terminalFreePresentations source sourceWf sourceSchedule nextLast sourceP
    let nextCopied := fun freeState (nextFreeState : Definition73AllEdgeRealAssociatedVariables d nextFree.incidence) =>
      fun edge : Definition73FixedEdge (generalCutOutputData source sourceWf nextSelection false).incidence =>
      generalCutFixedPhaseFromFree source sourceWf nextSelection d (copied freeState)
        (definition73RestrictStarPhase d nextFree.incidence nextFreeState.1)
        (generalCutOutputFixedEdge source sourceWf nextSelection false edge)
    let recovered := fun freeState nextFreeState targetState =>
      recoverOriginalCutPair Target TargetWf selection d
        (freeState, recoverOriginalCutPair source sourceWf nextSelection d (nextFreeState, targetState))
    (∫⁻ state, Q state * mask (stateCopy Root state)
      ∂retainedFixedTopKernel originalSchedule (Boundary).wellFormed.linePathWellFormed original epsilon fixed) =
      ∫⁻ freeState, (∫⁻ nextFreeState, ∫⁻ targetState,
        Q (stateRecover Root (recovered freeState nextFreeState targetState)) *
          mask (recovered freeState nextFreeState targetState)
        ∂nextAllFixedKernel Target TargetWf schedule last hlast
          (target_fixed_top parameters M member hasAtom) sourceSchedule nextLast nextTerminal nextC sourceP epsilon
            (nextCopied freeState nextFreeState)
        ∂retainedFixedTopKernel nextFreeSchedule nextFreeWf.linePathWellFormed nextFreeP epsilon
          (terminalFreeFixedTop source sourceWf sourceSchedule nextLast nextTerminal
            (sourceFixedTopInput Target TargetWf schedule last (copied freeState))))
        ∂retainedFixedTopKernel freeSchedule freeWf.linePathWellFormed freeP epsilon
          (terminalFreeFixedTop Target TargetWf schedule last hlast (fun _ => fixed Root)) := by
  intro Q schedule p selection free freeWf freeSchedule freeP source sourceWf sourceSchedule sourceP
    copied nextSelection nextFree nextFreeWf nextFreeSchedule nextFreeP nextCopied recovered
  have measurableQ : Measurable Q := measurable_weightedInput (Boundary).data tau (Root).1.1 speed
    (Boltzmann.layerBeta parameters.L beta parameters.ell) f remainder V measurableF measurableR
  have first := original_mixed_input_first_native_source parameters M member hasAtom
    originalSchedule original last hlast selectedC d positive fixed tau speed beta f remainder V
    measurableF measurableR mask measurableMask
  refine first.trans ?_
  apply lintegral_congr
  intro freeState
  let test := fun sourceState : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
    Q (stateRecover Root (recoverOriginalCutPair Target TargetWf selection d (freeState, sourceState))) *
      mask (recoverOriginalCutPair Target TargetWf selection d (freeState, sourceState))
  have hreader : Measurable (fun sourceState : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      recoverOriginalCutPair Target TargetWf selection d (freeState, sourceState)) :=
    (measurable_recoverOriginalCutPair Target TargetWf selection d).comp
      (measurable_const.prodMk measurable_id)
  have htest : Measurable test :=
    (measurableQ.comp ((measurable_stateRecover Root d).comp hreader)).fun_mul
      (measurableMask.comp hreader)
  exact all_fixed_native_next_source Target TargetWf schedule last hlast
    (target_fixed_top parameters M member hasAtom) p nextLast nextTerminal nextC positive (copied freeState) htest

end
end Boltzmann.Molecule.Section14PhysicalFirstCutNativeSource
