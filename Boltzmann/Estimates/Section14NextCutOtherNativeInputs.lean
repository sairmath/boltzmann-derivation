module

public import Boltzmann.Estimates.Section14NextCutFixedNativeInputs

/-!
# SAME OWN next Other phases at the actual standard native input

Literal retained TOPs read the original first-R ALL-fixed Other phase.
Their source coordinates are omitted by the actual free step, so the
standard live input reads exactly1239's OWN next Other block for EACH
native small step and signed clock. This is the complementary readback
needed by physical14.28/P6.1/Theorem1 OWN native remainder source gluing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutOtherNativeInputs

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open TerminalFixedTopSpectator TerminalOutputTopVolume TerminalFixedLine
open TerminalFreeLineEmbedding BackwardSpectatorReconstruction
open Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutAllFixedSource Section14FirstCutComplementLines Section14FirstCutComplementVolume
open Section14NextCutAllFixedSource Section14NextCutOtherVolume Section14NextCutFixedNativeInputs

noncomputable section

private abbrev firstR (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData data wf {schedule.atomAt last} false

private abbrev firstRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData_wellFormed data wf {schedule.atomAt last} false

private abbrev nextRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} false

private abbrev nextFreeWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} true

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
  (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
  (nextLast : Fin (firstR data wf schedule last).incidence.atomCount)

variable {d : ℕ}

private def oldAllocated (line : FixedSourceOtherLine data wf schedule last nextSchedule nextLast) :
    AllocatedOriginalComplementTop (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false :=
  ⟨⟨line.val.val, by
    intro fixed
    exact line.val.property ⟨⟨((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf line.val.val).val, fixed⟩,
      (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.lineOfEdge_topEndOf line.val.val⟩⟩, decide_eq_false line.property⟩

private theorem own_other_forward
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextTerminal : nextLast.val + 1 = (firstR data wf schedule last).incidence.atomCount)
    (selectedC : (firstR data wf schedule last).incidence.atomKind (nextSchedule.atomAt nextLast) = .C)
    (line : FixedSourceOtherLine data wf schedule last nextSchedule nextLast) :
    (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC line).val =
      (inheritedOutputComplementLine (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false
        (oldAllocated data wf schedule last nextSchedule nextLast line)).val := by
  unfold nextFixedOtherLineEquiv
  rfl

/-- EACH standard native input retains the SAME actual OWN next Other
phase block; all source owners and frozen inputs are proved concretely. -/
theorem next_standard_other_native_readback
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextTerminal : nextLast.val + 1 = (firstR data wf schedule last).incidence.atomCount)
    (selectedC : (firstR data wf schedule last).incidence.atomKind (nextSchedule.atomAt nextLast) = .C)
    (presentations : (firstR data wf schedule last).incidence.Definition73AtomBranchPresentationFamily)
    (originalFixed : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence)
    (other : OtherPhase data wf schedule last d)
    (small : Definition73LinePhaseConfiguration d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) (clock : ℝ) :
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (originalFixed, other)
    let step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small)
    let fixed := firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations originalFixed top step
    ∀ line : NextOtherLine data wf schedule last nextSchedule nextLast,
      firstCutLive (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast fixed step.2 line.val =
        (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d other).2 line := by
  dsimp only
  let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (originalFixed, other)
  let past := lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small
  let step : ℝ × Definition73LinePhaseConfiguration d (firstR data wf schedule last).incidence := (clock, past)
  let fixed := firstCutStandardFixed (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations originalFixed top step
  intro line
  obtain ⟨original, rfl⟩ :=
    (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC).surjective line
  let allocated := oldAllocated data wf schedule last nextSchedule nextLast original
  have owner : outputOldLine (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false
      (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC original).val =
        original.val.val := by
    rw [own_other_forward data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC]
    have read := terminalFixed_inheritedTop_oldLine (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast
      (inheritedOutputTop (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false ⟨(MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf allocated.val.val, allocated.property⟩)
      ((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf allocated.val.val)
      (inheritedOutputTop_readback (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false ⟨(MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf allocated.val.val, allocated.property⟩)
    change outputOldLine (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false
      ((generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false).incidence.lineOfEdge
        (inheritedOutputTop (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false
          ⟨(MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf allocated.val.val, allocated.property⟩).val) = allocated.val.val
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using read
  have omitted := terminalFixed_allocatedComplement_not_free (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal allocated
  change original.val.val ∉ Set.range (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) at omitted
  have previousRead := lineExtend_omitted (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small original.val.val omitted
  have inverse := allFixedSplit_apply data wf schedule last hlast fixedAreTop top
  have applied := (allFixedSplit data wf schedule last hlast fixedAreTop).apply_symm_apply (originalFixed, other)
  change allFixedSplit data wf schedule last hlast fixedAreTop top = (originalFixed, other) at applied
  rw [inverse] at applied
  have rootRead := congrArg (fun pair => pair.2 original.val) applied
  have nativeRead := next_other_fixed_readback data wf schedule last nextSchedule nextLast hlast fixedAreTop
    nextTerminal selectedC other original
  have project := congrFun (next_standard_live_projection data wf schedule last hlast fixedAreTop
    nextSchedule nextLast nextTerminal selectedC presentations originalFixed other small clock)
    (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC original).val
  exact project.trans ((congrArg past owner).trans (previousRead.trans (rootRead.trans nativeRead.symm)))

end
end Boltzmann.Molecule.Section14NextCutOtherNativeInputs
