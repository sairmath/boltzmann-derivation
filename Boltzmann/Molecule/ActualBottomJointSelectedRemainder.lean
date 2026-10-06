module

public import Boltzmann.Molecule.ActualBottomCNormalizedJointContinuation
public import Boltzmann.Molecule.NormalizedSelectedPairingTonelli
public import Boltzmann.Molecule.ActualSelectedSpineIncomingNormalization
public import Boltzmann.Molecule.ActualNormalizedBottomAngularPrefix

/-!
# Actual C-LAST joint source through the SAME selected O remainder

One selected whole-three terminal in the actual retained fixed child is
extracted through its normalized prefix. The entire joint original/free
test remains in the normalized rest at the literal angular update. The
actual free source then uses its existing selected O Mask; only the
independent selected C angle moves outside that unchanged native O word.

The SAME selected O orientations and incoming witness are returned.
All geometric choices and the actual terminal-word split precede analytic
inputs. Joint measurability is derived from the real coordinate readers and
s-finite update kernels. No source, support, boundary matching, finite mass
or supplied continuation-measurability premise occurs. This is the C844
one-C/fixed-tree plus selected-free-O splice, not general mixed/P8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomJointSelectedRemainder

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeReadback
open ActualNormalCNativeState ActualNormalCNativeSource ActualNormalCNativeAngular
open ActualNormalThreeAngularChart ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalExecutionOrder
open ActualTerminalBoundaryCausality ActualTerminalBoundaryMeasurability
open FiniteDependentUpdateIntegral FiniteDependentAngularExtraction
open NormalizedTerminalUpdateIntegral ActualNormalizedBottomAngularPrefix
open ActualBottomCNormalizedJointContinuation
open NonfullFixedCoordinateTransfer RetainedBottomStarFiber
open ActualNativeFreeSpine ActualGeneralFreeFullness ActualSelectedFreeSpineAngular
open ActualSelectedSpineNormalization ReviewerC845NormalizedPairingTonelli
open ActualSelectedSpineIncomingNormalization
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem measurable_angularData
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (first : FixedBottomEdge (terminalData tree terminal).incidence)
    {d : ℕ} (epsilon : ℝ) :
    Measurable (terminalAngularFlux tree terminal (d := d) first) ∧
      Measurable (terminalAngularUpdate tree terminal one chosen first (d := d) epsilon) := by
  let M := (terminalData tree terminal).incidence
  let Input := AngularVariables d ×
    (Definition73FixedPhaseConfiguration d data.incidence ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence))
  let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let boundary : Input → FixedBottomPhase d M := fun point =>
    allFixedToFixedBottom d M (terminalFixedParameters tree d point.2.1 point.2.2 terminal)
  let anchor : Input → PhasePoint d := fun point => boundary point first
  let second : Input → PhasePoint d := fun point =>
    ((anchor point).1 + point.1.1 • ((anchor point).2 - point.1.2.2) -
      epsilon • (point.1.2.1 : Velocity d), point.1.2.2)
  have hBoundary : Measurable boundary :=
    (measurable_allFixedToFixedBottom d M).comp
      ((measurable_terminalFixedParameters_apply tree d terminal).comp measurable_snd)
  have hAnchor : Measurable anchor := (measurable_pi_apply first).comp hBoundary
  have hTime : Measurable (fun point : Input => point.1.1) := measurable_fst.fst
  have hVelocity : Measurable (fun point : Input => point.1.2.2) := measurable_fst.snd.snd
  have hNormal : Measurable (fun point : Input => (point.1.2.1 : Velocity d)) :=
    measurable_subtype_coe.comp measurable_fst.snd.fst
  have hRelative : Measurable (fun point : Input => (anchor point).2 - point.1.2.2) :=
    hAnchor.snd.sub hVelocity
  have hSecond : Measurable second :=
    ((hAnchor.fst.add (hTime.smul hRelative)).sub (hNormal.const_smul epsilon)).prodMk hVelocity
  have hFlux : Measurable (terminalAngularFlux tree terminal (d := d) first) :=
    ENNReal.measurable_ofReal.comp ((hRelative.inner hNormal).min measurable_const).neg
  have hSeed : Measurable (fun point : Input =>
      definition73BottomSeed ((bottomSplit d M).symm
        (boundary point, fun _ : ComplementBottomEdge M => second point))) :=
    measurable_definition73BottomSeed.comp
      ((bottomSplit d M).symm.measurable.comp
        (hBoundary.prodMk (measurable_pi_lambda _ fun _ => hSecond)))
  have hSerial : Measurable (fun point : Input =>
      definition73SerialOutput (M.atomKind atom) epsilon
        (point.1.1, (anchor point, second point))) :=
    (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
      (hTime.prodMk (hAnchor.prodMk hSecond))
  have hRaw : Measurable (fun point : Input =>
      (chosen atom).updateAllEdgePhaseTimeState
        (definition73BottomSeed ((bottomSplit d M).symm
          (boundary point, fun _ : ComplementBottomEdge M => second point)))
        (definition73SerialOutput (M.atomKind atom) epsilon
          (point.1.1, (anchor point, second point)), point.1.1)) :=
    (chosen atom).measurable_updateAllEdgePhaseTimeState.comp
      (hSeed.prodMk (hSerial.prodMk hTime))
  refine ⟨hFlux, ?_⟩
  exact (measurable_coordinateUpdate terminal).comp
    (measurable_snd.prodMk
      (((measurable_definition73RestrictStarPhase d M).comp hRaw.fst).prodMk hRaw.snd))

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "Free" => MoleculeData.incidence A
local notation "freeWF" => generalCutOutputData_wellFormed source wf S true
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

/-- The actual normalized B prefix, selected current flux/update, and
normalized B rest on the SAME complete original/free joint test. -/
def selectedBottomRemainder
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) (terminal : TerminalComponent tree)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (first : FixedBottomEdge (terminalData tree terminal).incidence)
    (before rest : List (TerminalComponent tree)) {d : ℕ} (epsilon : ℝ)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞)
    (theta : AngularVariables d)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free)) : ℝ≥0∞ :=
  let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
  let boundary := fixedBottomToAllFixed B bottom (copiedBottom source wf site full state)
  let K := normalizedRetainedTerminalConfigurationKernel tree d
    (nativePresentations source wf site full kind shape presentations) epsilon
  let recoveredQ := fun current : Definition73FixedPhaseConfiguration d (Fixed) ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence) =>
    Q (state, recoverOriginalCutPair source wf S d
    (state, (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
      ((terminalMeasurableEquiv tree d).symm current.2, boundary)))
  orderedUpdateIntegral K before
    (fun current => terminalAngularFlux tree terminal first (theta, current) *
      orderedUpdateIntegral K rest recoveredQ
        (terminalAngularUpdate tree terminal one chosen first epsilon (theta, current)))
    (boundary, initialInputs)

/-- Joint C-angle/free-state measurability is derived from the current
boundary and both actual normalized subwords, not supplied by the caller. -/
theorem measurable_selectedBottomRemainder
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) (terminal : TerminalComponent tree)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (first : FixedBottomEdge (terminalData tree terminal).incidence)
    (before rest : List (TerminalComponent tree)) {d : ℕ} (epsilon : ℝ)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun point : AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (Free) =>
      selectedBottomRemainder source wf site full kind shape schedule last presentations
        tree terminal one chosen first before rest epsilon initialInputs Q point.1 point.2) := by
  let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
  let boundary := fun state : Definition73AllEdgeRealAssociatedVariables d (Free) =>
    fixedBottomToAllFixed B bottom (copiedBottom source wf site full state)
  have hBoundary : Measurable boundary :=
    (measurable_fixedBottomToAllFixed B bottom).comp (measurable_copiedBottom source wf site full)
  let Config := Definition73FixedPhaseConfiguration d (Fixed) ×
    ((part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
  let K := normalizedRetainedTerminalConfigurationKernel tree d
    (nativePresentations source wf site full kind shape presentations) epsilon
  letI : ∀ part, IsSFiniteKernel (K part) := fun part =>
    isSFiniteKernel_normalizedRetainedTerminalConfigurationKernel tree d
      (nativePresentations source wf site full kind shape presentations) epsilon part
  let chart := @nonfullFixedCoordinateMeasurableEquiv (Fixed) d
  let recovered : Definition73AllEdgeRealAssociatedVariables d (Free) × Config → ℝ≥0∞ :=
    fun point => Q (point.1, recoverOriginalCutPair source wf S d
      (point.1, chart.symm ((terminalMeasurableEquiv tree d).symm point.2.2, boundary point.1)))
  have hRecovered : Measurable recovered :=
    hQ.comp (measurable_fst.prodMk
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_fst.prodMk (chart.symm.measurable.comp
          (((terminalMeasurableEquiv tree d).symm.measurable.comp measurable_snd.snd).prodMk
            (hBoundary.comp measurable_fst))))))
  have hRest := measurable_orderedUpdateIntegral_parameter K rest hRecovered
  let body : (AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (Free)) × Config → ℝ≥0∞ := fun point =>
    terminalAngularFlux tree terminal first (point.1.1, point.2) *
      orderedUpdateIntegral K rest (fun current => recovered (point.1.2, current))
        (terminalAngularUpdate tree terminal one chosen first epsilon (point.1.1, point.2))
  have hData := measurable_angularData tree terminal one chosen first (d := d) epsilon
  have hBody : Measurable body :=
    (hData.1.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hRest.comp (measurable_fst.snd.prodMk
        (hData.2.comp (measurable_fst.fst.prodMk measurable_snd))))
  have hBefore := measurable_orderedUpdateIntegral_parameter K before hBody
  have actual := hBefore.comp
    (f := fun point : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) =>
      (point, (boundary point.2, initialInputs)))
    (measurable_id.prodMk ((hBoundary.comp measurable_snd).prodMk measurable_const))
  simpa only [selectedBottomRemainder, body, recovered, boundary, bottom, K, chart,
    Function.comp_def] using actual

/-- Choose the selected terminal family, actual order split and selected-O
geometry BEFORE analytic inputs. The single selected C angle is outside
the SAME kept native O word; all unselected B operators remain inside it. -/
theorem exists_original_joint_eq_selected_remainder
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (tree : CutTree B fixedWF) (terminal : TerminalComponent tree)
    (wholeThree : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    {treeA : CutTree A freeWF} {spineA : FreeSpine treeA} (maskA : Mask spineA) :
    ∃ one : (terminalData tree terminal).incidence.atomCount = 1,
      let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
        (Fin.cast one.symm (0 : Fin 1))
      ∃ chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
        ∃ bottom_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
          (terminalData tree terminal).incidence.IsBottomEnd edge ↔
            edge = (chosen atom).bottomEdgeAtSlot 0 ∨ edge = (chosen atom).bottomEdgeAtSlot 1,
        ∃ fixed_shape : ∀ edge : (terminalData tree terminal).incidence.Edge,
          edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
            edge = (chosen atom).bottomEdgeAtSlot 0,
        ∃ before rest : List (TerminalComponent tree),
          terminalExecutionOrder tree = before ++ terminal :: rest ∧
          ∃ (choicesA : Choices maskA) (orientationsA : Orientations maskA),
          IncomingWitness maskA choicesA orientationsA ∧
          ∀ (originalSchedule : (M).Definition73AtomLinearization)
            (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
            (d : ℕ) (_hd : 0 < d) (epsilon : ℝ) (_he : 0 < epsilon)
            (initialInputs : (part : TerminalComponent tree) →
              Definition73RealAssociatedVariables d (terminalData tree part).incidence)
            (Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
              Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞), Measurable Q →
          let first : FixedBottomEdge (terminalData tree terminal).incidence :=
            ⟨⟨(chosen atom).bottomEdgeAtSlot 0,
              (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
            (∫⁻ original, Q (actualFreeReader source wf site original, original)
              ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
            ∫⁻ thetaC, ∫⁻ thetaO,
              normalizedPairing maskA choicesA
                (generalCutOutput_free_isFull source wf S full) d epsilon thetaO
                (selectedBottomRemainder source wf site full kind shape schedule last presentations
                  tree terminal one chosen first before rest epsilon initialInputs Q thetaC)
              ∂selectedAngleMeasure maskA d ∂angularMeasure d := by
  let bottom := fixed_end_isBottom source wf site full kind shape schedule last presentations
  obtain ⟨one, chosen, bottom_shape, fixed_shape, angular⟩ :=
    exists_terminal_normalized_angular_prefix tree
      (le_of_eq (fixed_one source wf site shape)) (fixed_noEmpty source wf site)
      bottom terminal wholeThree
  obtain ⟨before, rest, order⟩ :=
    List.mem_iff_append.mp (mem_terminalExecutionOrder tree terminal)
  let fullA := generalCutOutput_free_isFull source wf S full
  obtain ⟨choicesA, orientationsA, incomingA, freeSource⟩ :=
    exists_original_eq_normalized_selected_angular_with_incoming maskA fullA
      (freeSchedule source wf site schedule)
      (freePresentations source wf site (chosenPresentations source wf site full kind shape presentations))
  refine ⟨one, chosen, bottom_shape, fixed_shape, before, rest, order,
    choicesA, orientationsA, incomingA, ?_⟩
  intro originalSchedule originalPresentations d hd epsilon he initialInputs Q hQ
  dsimp only
  let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let first : FixedBottomEdge (terminalData tree terminal).incidence :=
    ⟨⟨(chosen atom).bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  let K := normalizedRetainedTerminalConfigurationKernel tree d
    (nativePresentations source wf site full kind shape presentations) epsilon
  let R := normalizedJointContinuation source wf site full kind shape schedule last presentations
    tree epsilon initialInputs Q
  let H : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞ :=
    fun point => selectedBottomRemainder source wf site full kind shape schedule last presentations
      tree terminal one chosen first before rest epsilon initialInputs Q point.1 point.2
  have hR : Measurable R := measurable_normalizedJointContinuation source wf site full kind shape
    schedule last presentations tree epsilon initialInputs hQ
  have hH : Measurable H := measurable_selectedBottomRemainder source wf site full kind shape
    schedule last presentations tree terminal one chosen first before rest epsilon initialInputs hQ
  have expansion (state : Definition73AllEdgeRealAssociatedVariables d (Free)) :
      R state = ∫⁻ theta, H (theta, state) ∂angularMeasure d := by
    let boundary := fixedBottomToAllFixed B bottom (copiedBottom source wf site full state)
    let Config := Definition73FixedPhaseConfiguration d (Fixed) ×
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    let recoveredQ : Config → ℝ≥0∞ := fun current => Q (state, recoverOriginalCutPair source wf S d
      (state, (@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm
        ((terminalMeasurableEquiv tree d).symm current.2, boundary)))
    have hRead : Measurable recoveredQ := hQ.comp (measurable_const.prodMk
      ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk
          ((@nonfullFixedCoordinateMeasurableEquiv (Fixed) d).symm.measurable.comp
            (((terminalMeasurableEquiv tree d).symm.measurable.comp measurable_snd).prodMk
              measurable_const)))))
    change orderedUpdateIntegral K (terminalExecutionOrder tree) recoveredQ
      (boundary, initialInputs) = _
    rw [order]
    exact angular d hd (nativePresentations source wf site full kind shape presentations)
      epsilon he before rest recoveredQ hRead boundary initialInputs
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        ∫⁻ state, R state
          ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
            (freePresentations source wf site
              (chosenPresentations source wf site full kind shape presentations)) epsilon :=
      lintegral_original_joint_eq_free_normalized_continuation source wf site full kind shape
        schedule last presentations tree originalSchedule originalPresentations hd he initialInputs hQ
    _ = ∫⁻ thetaO, normalizedPairing maskA choicesA fullA d epsilon thetaO R
        ∂selectedAngleMeasure maskA d := freeSource d hd epsilon he R hR
    _ = ∫⁻ thetaO, ∫⁻ thetaC,
        normalizedPairing maskA choicesA fullA d epsilon thetaO
          (fun state => H (thetaC, state)) ∂angularMeasure d ∂selectedAngleMeasure maskA d := by
      apply lintegral_congr
      intro thetaO
      rw [show R = (fun state => ∫⁻ thetaC, H (thetaC, state) ∂angularMeasure d) from
        funext expansion]
      exact normalizedPairing_lintegral maskA d epsilon fullA choicesA thetaO (angularMeasure d) hH
    _ = _ := lintegral_lintegral_swap
      (f := fun thetaO thetaC => normalizedPairing maskA choicesA fullA d epsilon thetaO
        (fun state => H (thetaC, state)))
      ((measurable_normalizedPairing_parameter maskA d epsilon fullA choicesA hH).comp
        measurable_swap).aemeasurable

end

end Boltzmann.Molecule.ActualBottomJointSelectedRemainder
