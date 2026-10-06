module

public import Boltzmann.Molecule.ActualNormalCWeightedSupport
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomSource
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt

/-!
# Actual fixed-child ordered output and clock of the C restoration

This bounded consumer identifies the genuine ordered outgoing C pair and
signed clock on the actual fixed child, under the SAME weighted support as
C2261. Its presentation family is the actual ordered original-to-cut-to-
fixed transport of the SAME chosen original family, not an independently
chosen family assumed aligned. The only support predicate in the pointwise
statement is the existing original affected-bond diagonal.

This is the output/time block and the literal second incoming phase required
by the existing one-fixed-bottom local update chart. It does not claim
complete fixed raw-state equality: the first incoming phase at that chart's
fixed-first anchor remains the precise next coordinate obligation. No
O-style input/output equality or source identity is assumed to fill that gap.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCFixedReadback

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutPhaseReader GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCLastStep
open ActualNormalCBottomAngular ActualNormalCFreeRawAngular ActualNormalCWeightedSupport
open ActualNormalThreeAngularChart
open BackwardSpectatorReconstruction

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

/-- Every actual fixed-child atom is the omitted original site. -/
theorem fixedAtom_original (atom : (Fixed).Atom) :
    (generalCutOutputAtomEquiv source wf S false atom).val = site := by
  have outside := of_decide_eq_false
    (generalCutOutputAtomEquiv source wf S false atom).property
  by_contra different
  exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)

/-- The SAME actual ordered original-to-whole-to-fixed presentation lift. -/
def fixedPresentations (presentations : (M).Definition73AtomBranchPresentationFamily) :
    (Fixed).Definition73AtomBranchPresentationFamily :=
  generalCutOutputBranchPresentationFamily source wf S false
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
      wf.parentAcyclic S presentations)

/-- Actual original-to-whole-to-fixed full raw reader. -/
def actualFixedReader {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (M)) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed) :=
  generalCutOutputState source wf S false
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S state)

/-- The actual ordered fixed input and output pairs read the SAME original
site under the existing diagonal predicate, including mixed C/O elsewhere. -/
theorem actualFixedReader_phasePairs {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d (M))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d state.1)
    (atom : (Fixed).Atom) :
    (fixedPresentations source wf site presentations atom).incomingPhasePair
        (actualFixedReader source wf site state).1 =
      (presentations site).incomingPhasePair state.1 ∧
    (fixedPresentations source wf site presentations atom).outgoingPhasePair
        (actualFixedReader source wf site state).1 =
      (presentations site).outgoingPhasePair state.1 := by
  have whole := generalCutOutput_phasePairs source wf S false
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic S presentations)
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S state) atom
  have original := generalCutOriginalBranchPresentation_phasePairs
    wf.linePathWellFormed wf.parentAcyclic S
    (presentations (generalCutOutputAtomEquiv source wf S false atom).val) state.1 diagonal
  refine ⟨(whole.1.trans original.1).trans ?_, (whole.2.trans original.2).trans ?_⟩
  · exact congrArg (fun originalAtom : (M).Atom =>
      (presentations originalAtom).incomingPhasePair state.1)
        (fixedAtom_original source wf site atom)
  · exact congrArg (fun originalAtom : (M).Atom =>
      (presentations originalAtom).outgoingPhasePair state.1)
        (fixedAtom_original source wf site atom)

/-- The actual fixed clock is the same original site's signed real clock. -/
theorem actualFixedReader_time {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (M)) (atom : (Fixed).Atom) :
    (actualFixedReader source wf site state).2 atom = state.2 site :=
  congrArg state.2 (fixedAtom_original source wf site atom)

theorem actualFixedReader_outputCoordinates {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d (M))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d state.1)
    (atom : (Fixed).Atom) :
    (fixedPresentations source wf site presentations atom).kernelOutputCoordinates
      (actualFixedReader source wf site state) =
      (presentations site).kernelOutputCoordinates state :=
  Prod.ext (actualFixedReader_phasePairs source wf site presentations state diagonal atom).2
    (actualFixedReader_time source wf site state atom)

/-- The true last original site reads exactly the appended ordered output
AND its clock. No incoming/output identification is used for the C atom. -/
theorem rawStepDecode_lastOutput
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) :
    (presentations site).kernelOutputCoordinates
      (rawStepDecode source wf site full kind shape schedule last presentations phase history output) =
      output := by
  have read := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (M) ×
        ((M).Atom → Definition73LocalPhaseTimeOutput d) => tuple.2 site)
    (terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount
        ((reconstructPrefix source wf site full kind shape schedule presentations phase history).2,
          output)))
  let index : Fin ((Free).atomCount + 1) :=
    ⟨(schedule.indexOf site).val, Nat.lt_of_lt_of_le (schedule.indexOf site).isLt
      (Nat.le_of_eq (free_count_succ source wf site schedule last).symm)⟩
  have lastIndex : index = Fin.last (Free).atomCount :=
    Fin.ext (free_atomCount source wf site schedule last).symm
  change (presentations site).kernelOutputCoordinates
      (rawStepDecode source wf site full kind shape schedule last presentations phase history output) =
    Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
      (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.2
      output index at read
  rw [lastIndex, Fin.snoc_last] at read
  exact read

/-- The chosen second input is an actual free bottom of the omitted line.
Its phase is read directly from the extended bottom tuple, without assuming
that the original prefix live reader equals the supplied assembled live. -/
theorem rawStepDecode_secondInput
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) :
    ((sitePresentation source wf site full kind shape).incomingPhasePair
      (rawStepDecode source wf site full kind shape schedule last presentations phase history output).1).2 =
        phase := by
  let omitted := missingLine source wf site full kind shape
  let bottom := wf.linePathWellFormed.lineEnds.bottomEndOf omitted
  have absent : omitted ∉ Set.range (freeLineEmbedding source wf site full kind shape) := by
    rintro ⟨line, equal⟩
    have collision : Sum.inl line = (Sum.inr () : (Free).Line ⊕ Unit) :=
      (lineSumEquiv source wf site full kind shape).injective
        ((lineSumEquiv_inl source wf site full kind shape line).trans equal)
    cases collision
  have read := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (M) ×
        ((M).Atom → Definition73LocalPhaseTimeOutput d) => tuple.1 bottom)
    (terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount
        ((reconstructPrefix source wf site full kind shape schedule presentations phase history).2,
          output)))
  change (rawStepDecode source wf site full kind shape schedule last presentations phase history output).1
      bottom.val =
    (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.1
      bottom at read
  have bottomRead :
      (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.1
        bottom = phase := by
    have evaluate (tuple : Definition73BottomEndPhaseConfiguration d (M)) :
        definition73BottomEndToLinePhaseMeasurableEquiv wf.linePathWellFormed.lineEnds d
          tuple omitted = tuple bottom := by
      have evaluation := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : (M).Line => PhasePoint d)
        wf.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm tuple
        (wf.linePathWellFormed.lineEnds.lineEquivBottomEnd omitted)
      rw [Equiv.symm_apply_apply] at evaluation
      exact evaluation
    rw [← evaluate
      (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.1]
    dsimp only [reconstructPrefix, historyExtend, bottomExtend]
    rw [MeasurableEquiv.apply_symm_apply, lineExtend_omitted _ _ _ _ absent]
    exact assembleLive_missing source wf site full kind shape _ phase
  let p := sitePresentation source wf site full kind shape
  have bottomMem : (M).IsBottomEnd ((M).portEdge p.bottomSecond) := by
    apply ((M).isBottomEnd_iff _).mpr
    refine ⟨((M).mem_endEdges _).mpr (Or.inl ?_), Or.inr ⟨p.bottomSecond, ?_, ?_⟩⟩
    · exact (lineSumEquiv_spec source wf site full kind shape).2.2.1
    · exact ((M).mem_portsOfEdge _ _).mpr rfl
    · exact (((M).mem_bottomPortsAt _ _).mp p.bottomSecond_mem).2
  have edgeRead : bottom.val = (M).portEdge p.bottomSecond :=
    (wf.linePathWellFormed.lineEnds.existsUnique_bottomEnd omitted).unique
      ⟨bottom.property, wf.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf omitted⟩
      ⟨bottomMem, (missingLine_eq_bottomSecond source wf site full kind shape).symm⟩
  change (rawStepDecode source wf site full kind shape schedule last presentations phase history output).1
    ((M).portEdge p.bottomSecond) = phase
  rw [← edgeRead]
  exact read.trans bottomRead

/-- The precise partner phase used by the C2257 angular restoration. -/
def partnerPhase (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :
    PhasePoint d :=
  let anchor := rawAnchor source wf site full kind shape pair.2
  (anchor.1 + pair.1.1 • (anchor.2 - pair.1.2.2) -
    epsilon • (pair.1.2.1 : Velocity d), pair.1.2.2)

/-- The genuine local C angular output used by the existing retained-
bottom chart: true ordered serial phases, with the SAME signed time. -/
def localAngularOutput (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :
    Definition73LocalPhaseTimeOutput d :=
  (definition73SerialOutput .C epsilon
    (pair.1.1, (rawAnchor source wf site full kind shape pair.2,
      partnerPhase source wf site full kind shape epsilon pair)), pair.1.1)

/-- C2257's full original restoration has the actual C angular output at
the last site. This is unconditional, before the cut-reader support step. -/
theorem restoration_siteOutput
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :
    (chosenPresentations source wf site full kind shape presentations site).kernelOutputCoordinates
      (restoration source wf site full kind shape schedule last presentations epsilon pair) =
      localAngularOutput source wf site full kind shape epsilon pair := by
  dsimp only [restoration, ActualNormalCFreeRawAngular.restore, angularRawDecode]
  rw [rawStepDecode_lastOutput]
  simp only [freeAnchor_historyOfRaw, localAngularOutput, partnerPhase]

/-- The original chosen second incoming phase is exactly the partner
phase used by the angular construction, including its full position. -/
theorem restoration_secondInput
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :
    ((chosenPresentations source wf site full kind shape presentations site).incomingPhasePair
      (restoration source wf site full kind shape schedule last presentations epsilon pair).1).2 =
      partnerPhase source wf site full kind shape epsilon pair := by
  rw [chosenPresentations_site]
  dsimp only [restoration, ActualNormalCFreeRawAngular.restore, angularRawDecode]
  rw [rawStepDecode_secondInput]
  simp only [freeAnchor_historyOfRaw, partnerPhase]

/-- Exact fixed-child output/time block at each actual fixed atom under
the existing diagonal, with the same actual transported chosen family. -/
theorem actualFixedReader_restoration_output_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (restoration source wf site full kind shape schedule last presentations epsilon pair).1)
    (atom : (Fixed).Atom) :
    (fixedPresentations source wf site
      (chosenPresentations source wf site full kind shape presentations) atom).kernelOutputCoordinates
        (actualFixedReader source wf site
          (restoration source wf site full kind shape schedule last presentations epsilon pair)) =
      localAngularOutput source wf site full kind shape epsilon pair :=
  (actualFixedReader_outputCoordinates source wf site
    (chosenPresentations source wf site full kind shape presentations)
    (restoration source wf site full kind shape schedule last presentations epsilon pair)
    diagonal atom).trans
      (restoration_siteOutput source wf site full kind shape schedule last presentations epsilon pair)

/-- The exact ordered C output/time AND second incoming phase hold at the
ACTUAL fixed child under C2261's SAME weighted source. This consumer uses
no ambient-volume transfer and no supplied fixed-reader equality. The first
incoming anchor is deliberately not asserted here. -/
theorem ae_weightedSource_fixedCoordinates
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      ∀ atom : (Fixed).Atom,
        (fixedPresentations source wf site
          (chosenPresentations source wf site full kind shape presentations) atom).kernelOutputCoordinates
            (actualFixedReader source wf site
              (restoration source wf site full kind shape schedule last presentations epsilon pair)) =
          localAngularOutput source wf site full kind shape epsilon pair ∧
        ((fixedPresentations source wf site
          (chosenPresentations source wf site full kind shape presentations) atom).incomingPhasePair
            (actualFixedReader source wf site
              (restoration source wf site full kind shape schedule last presentations epsilon pair)).1).2 =
          partnerPhase source wf site full kind shape epsilon pair := by
  filter_upwards [ae_weightedSource_originalAffectedBondDiagonal source wf site full kind shape
    schedule last presentations hd he] with pair diagonal
  intro atom
  refine ⟨actualFixedReader_restoration_output_of_diagonal source wf site full kind shape
    schedule last presentations epsilon pair diagonal atom, ?_⟩
  exact (congrArg Prod.snd (actualFixedReader_phasePairs source wf site
    (chosenPresentations source wf site full kind shape presentations)
    (restoration source wf site full kind shape schedule last presentations epsilon pair)
    diagonal atom).1).trans
      (restoration_secondInput source wf site full kind shape schedule last presentations epsilon pair)

end

end Boltzmann.Molecule.ActualNormalCFixedReadback
