module

public import Boltzmann.Molecule.ActualFirstBackwardPair
public import Boltzmann.Molecule.ActualNormalCBottomAngular

/-!
# Actual chosen first-C top pair at the free bottom anchor

The actual first scheduled atom is the selected site. Its explicitly
chosen presentation reads the assembled original live tuple as the SAME
actual free BOTTOM anchor and the native missing phase. No terminal free
top reader is used. The complete first-history decoder retains all owner
updates, spectators, original bottom labels and the unchanged signed time.
This is a coordinate/measurability producer, not a new source integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCChosenPair

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCIncomingReaders
open ActualNormalCBottomAngular BackwardPrefixBase BackwardPrefixSuccessor

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- The literal first index used by C2277; its bound follows from the
actual selected atom, not an added nonempty-source assumption. -/
def firstIndex (schedule : (M).Definition73AtomLinearization) : Fin (M).atomCount :=
  ⟨0, by have bounded := (schedule.indexOf site).isLt; omega⟩

/-- The literal first index selects the actual omitted site. -/
theorem firstIndex_atom
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) :
    schedule.atomAt (firstIndex source site schedule) = site := by
  have indices : firstIndex source site schedule = schedule.indexOf site := by
    apply Fin.ext
    exact first.symm
  rw [indices, schedule.atomAt_indexOf]

/-- The actual free BOTTOM phase on the connecting strand, not the free
terminal/live-after-tail phase used in the opposite orientation. -/
def bottomAnchor
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) : PhasePoint d :=
  definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom
    (firstFreeLine source wf site full kind shape)

theorem measurable_bottomAnchor
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (bottomAnchor source wf site full kind shape (d := d)) :=
  (measurable_pi_apply (firstFreeLine source wf site full kind shape)).comp
    (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).measurable

/-- The exact ordered pair supplied to the first reverse-contact kernel.
The geometric presentation is installed in the source family explicitly. -/
theorem actualTopOutputPair_chosen_assembleBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) (phase : PhasePoint d) :
    actualTopOutputPair schedule
        (chosenPresentations source wf site full kind shape presentations)
        (firstIndex source site schedule)
        (assembleLive source wf site full kind shape
          (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase) =
      (bottomAnchor source wf site full kind shape bottom, phase) := by
  unfold actualTopOutputPair actualBottomOwnerPair
  rw [firstIndex_atom source site schedule first, chosenPresentations_site]
  exact Prod.ext (assembleLive_first source wf site full kind shape _ phase)
    (assembleLive_second source wf site full kind shape _ phase)

/-- Literal complete first history for the native reverse-pair output.
All untouched line phases enter backwardZeroHistory, hence every original
bottom label survives; the stored top pair uses the actual free bottom. -/
def firstHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    Definition73GrowingHistoryPrefix d (M) 1 :=
  let p := sitePresentation source wf site full kind shape
  let top := assembleLive source wf site full kind shape
    (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase
  let previous := Function.update
    (Function.update top ((M).lineOfEdge ((M).portEdge p.bottomFirst)) output.2.1)
    ((M).lineOfEdge ((M).portEdge p.bottomSecond)) output.2.2
  definition73GrowingHistoryAppend 0
    (backwardZeroHistory wf.linePathWellFormed previous,
      ((bottomAnchor source wf site full kind shape bottom, phase), output.1))

private def firstHistoryLiveData
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (pair : (Definition73BottomEndPhaseConfiguration d (Free) × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d))) :
    (Definition73LinePhaseConfiguration d (M) × (PhasePoint d × PhasePoint d)) ×
      (ℝ × (PhasePoint d × PhasePoint d)) :=
  ((assembleLive source wf site full kind shape
      (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d pair.1.1)
      pair.1.2,
    (bottomAnchor source wf site full kind shape pair.1.1, pair.1.2)), pair.2)

private theorem measurable_firstHistoryLiveData
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (firstHistoryLiveData source wf site full kind shape (d := d)) := by
  let X := (Definition73BottomEndPhaseConfiguration d (Free) × PhasePoint d) ×
    (ℝ × (PhasePoint d × PhasePoint d))
  let E : Definition73BottomEndPhaseConfiguration d (Free) →
      Definition73LinePhaseConfiguration d (Free) :=
    definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
  have hE : Measurable E :=
    (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).measurable
  have hbottom : Measurable (fun pair : X => E pair.1.1) :=
    hE.comp (f := fun pair : X => pair.1.1) measurable_fst.fst
  have htop : Measurable (fun pair : X =>
      assembleLive source wf site full kind shape (E pair.1.1) pair.1.2) :=
    (measurable_assembleLive source wf site full kind shape).comp
      (f := fun pair : X => (E pair.1.1, pair.1.2))
      (hbottom.prodMk measurable_fst.snd)
  have hanchor : Measurable (fun pair : X =>
      bottomAnchor source wf site full kind shape pair.1.1) :=
    (measurable_bottomAnchor source wf site full kind shape).comp
      (f := fun pair : X => pair.1.1) measurable_fst.fst
  exact (htop.prodMk (hanchor.prodMk measurable_fst.snd)).prodMk measurable_snd

private def firstHistoryFromLive {d : ℕ} (owners : (M).Line × (M).Line)
    (input : (Definition73LinePhaseConfiguration d (M) × (PhasePoint d × PhasePoint d)) ×
      (ℝ × (PhasePoint d × PhasePoint d))) : Definition73GrowingHistoryPrefix d (M) 1 :=
  definition73GrowingHistoryAppend 0
    (backwardZeroHistory wf.linePathWellFormed
      (Function.update (Function.update input.1.1 owners.1 input.2.2.1)
        owners.2 input.2.2.2), (input.1.2, input.2.1))

private theorem measurable_firstHistoryFromLive {d : ℕ}
    (owners : (M).Line × (M).Line) :
    Measurable (firstHistoryFromLive source wf (d := d) owners) := by
  let Y := (Definition73LinePhaseConfiguration d (M) × (PhasePoint d × PhasePoint d)) ×
    (ℝ × (PhasePoint d × PhasePoint d))
  let previous : Y → Definition73LinePhaseConfiguration d (M) := fun input =>
    Function.update (Function.update input.1.1 owners.1 input.2.2.1)
      owners.2 input.2.2.2
  have hfirst : Measurable (fun input : Y =>
      Function.update input.1.1 owners.1 input.2.2.1) :=
    measurable_update'.comp
      (f := fun input : Y => (input.1.1, input.2.2.1))
      (measurable_fst.fst.prodMk measurable_snd.snd.fst)
  have hprevious : Measurable previous :=
    measurable_update'.comp
      (f := fun input : Y =>
        (Function.update input.1.1 owners.1 input.2.2.1, input.2.2.2))
      (hfirst.prodMk measurable_snd.snd.snd)
  have hzero : Measurable (fun input : Y =>
      backwardZeroHistory wf.linePathWellFormed (previous input)) :=
    (measurable_backwardZeroHistory wf.linePathWellFormed).comp
      (f := previous) hprevious
  exact (measurable_definition73GrowingHistoryAppend (d := d) 0).comp
    (f := fun input : Y =>
      (backwardZeroHistory wf.linePathWellFormed (previous input), (input.1.2, input.2.1)))
    (hzero.prodMk (measurable_fst.snd.prodMk measurable_snd.fst))

theorem measurable_firstHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ} :
    Measurable (fun pair :
        (Definition73BottomEndPhaseConfiguration d (Free) × PhasePoint d) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
      firstHistory source wf site full kind shape pair.1.1 pair.1.2 pair.2) := by
  let p := sitePresentation source wf site full kind shape
  let owners : (M).Line × (M).Line :=
    ((M).lineOfEdge ((M).portEdge p.bottomFirst),
      (M).lineOfEdge ((M).portEdge p.bottomSecond))
  exact (measurable_firstHistoryFromLive source wf (d := d) owners).comp
    (f := firstHistoryLiveData source wf site full kind shape)
    (measurable_firstHistoryLiveData source wf site full kind shape)

/-- Pointwise agreement with C2277's literal complete-history decoder at
the actual first index. No chart/reader equality is an input premise. -/
theorem firstHistory_eq_actualDecoder
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    let P := chosenPresentations source wf site full kind shape presentations
    let index := firstIndex source site schedule
    let owners := actualBottomOwnerPair schedule P index
    let top := assembleLive source wf site full kind shape
      (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase
    firstHistory source wf site full kind shape bottom phase output =
      definition73GrowingHistoryAppend 0
        (backwardZeroHistory wf.linePathWellFormed
          (Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2),
          (actualTopOutputPair schedule P index top, output.1)) := by
  dsimp only
  rw [actualTopOutputPair_chosen_assembleBottom source wf site full kind shape
    schedule first presentations bottom phase]
  unfold actualBottomOwnerPair
  rw [firstIndex_atom source site schedule first, chosenPresentations_site]
  rfl

end

end Boltzmann.Molecule.ActualTopCChosenPair
