module

public import Boltzmann.Estimates.Section14FirstCutComplementVolume
public import Boltzmann.Molecule.Definition814TerminalFreeNativeStep

/-!
# SAME actual free native input for the first mixed cut

The actual scalar-one complement chart retains the true free coordinate
block and the SAME ALL-fixed-complement block. The free top restriction
reads only the original fixed tuple and its actual free complementary
coordinates; the complete native free-step decoder is consequently the
SAME state for EACH supplied complementary remainder tuple.
This is the necessary free-side input for assembling the original physical
14.28/P6.1/Theorem1 cut source, without an allC hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutFreeNativeInput

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open TerminalOutputTopVolume
open TerminalFreeLineEmbedding TerminalFreeFixedBoundary TerminalFreeTopSplit
open Section14FirstCutComplementLines Section14FirstCutComplementVolume
open TerminalFreeNativeStep TerminalFreeBackwardKernel TerminalFixedTopRawSurface
open TerminalCutSchedule LiveLineRestriction BackwardSpectatorReconstruction
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixRestriction

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  {d : ℕ}

local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf chosen true)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf chosen true)
local notation "embedding" => terminalFreeLineEmbedding data wf schedule last hlast
local notation "split" => firstCutComplementSplit data wf schedule last hlast fixedAreTop d

private theorem free_top_chart
    (top : Definition73LinePhaseConfiguration d data.incidence) :
    topSplit freePath (lineRestrict embedding top) =
      (terminalFreeFixedTop data wf schedule last hlast (topSplit hp top).1,
        (split (topSplit hp top).2).1) := by
  apply Prod.ext
  · simp only [topSplit_apply]
    funext edge
    change top (embedding ((Free).lineOfEdge edge.val.val)) =
      top (data.incidence.lineOfEdge
        ((hp).lineEnds.topEndOf (embedding ((Free).lineOfEdge edge.val.val))).val)
    rw [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf]
  · simp only [topSplit_apply]
    funext output
    obtain ⟨line, rfl⟩ := (freeComplementLineEquiv data wf schedule last hlast).surjective output
    have owner := terminalFree_inheritedComplement_owner data wf schedule last hlast
      (freeAllocatedOriginalComplementEquiv data wf chosen line)
    have phase := first_cut_complement_free_readback data wf schedule last hlast fixedAreTop
      (fun source : ComplementTopLine hp => top source.val) line
    exact (congrArg top owner).trans phase.symm

/-- EACH supplied remainder complementary tuple gives exactly the same
actual free top, with the original fixed input and true free volume block. -/
theorem first_cut_free_native_top_readback
    (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    (fixedOther : OtherPhase data wf schedule last d) :
    lineRestrict embedding ((topSplit hp).symm (fixed, (split).symm (freeOther, fixedOther))) =
      (topSplit freePath).symm
        (terminalFreeFixedTop data wf schedule last hlast fixed, freeOther) := by
  apply (topSplit freePath).injective
  rw [free_top_chart data wf schedule last hlast fixedAreTop,
    MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply,
    MeasurableEquiv.apply_symm_apply]

variable (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "freeSchedule" => terminalOutputSchedule data wf schedule last true
local notation "freePresentations" => terminalFreePresentations data wf schedule last presentations
local notation "freeIndex" => Fin.cast (Eq.symm (terminalFree_atomCount data wf schedule last)) (0 : Fin 1)

/-- The complete existing free native decoder reads the SAME selected step
for EACH actual remainder complement tuple. Its signed clock is unchanged. -/
theorem first_cut_free_native_step_readback
    (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    (fixedOther : OtherPhase data wf schedule last d)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) :
    let top := (topSplit (d := d) wf.linePathWellFormed).symm
      (fixed, (split).symm (freeOther, fixedOther))
    terminalFreeNativeStepState data wf schedule last hlast presentations
        fixed freeOther (clock, small) =
      terminalFreeStepState data wf schedule last hlast presentations
        top (clock, lineExtend (M := data.incidence) (N := Free) (d := d) embedding top small) := by
  dsimp only
  let top : Definition73LinePhaseConfiguration d data.incidence :=
    (topSplit (d := d) wf.linePathWellFormed).symm
      (fixed, (split).symm (freeOther, fixedOther))
  have restricted := first_cut_free_native_top_readback data wf schedule last hlast
    fixedAreTop fixed freeOther fixedOther
  have pairRead :
      actualTopOutputPair (M := Free) (d := d) freeSchedule freePresentations freeIndex
        ((topSplit (d := d) freePath).symm
          (terminalFreeFixedTop data wf schedule last hlast fixed, freeOther)) =
      actualTopOutputPair (M := data.incidence) (d := d) schedule presentations last top := by
    rw [← restricted]
    exact actualTopOutputPair_lineRestrict (M := data.incidence) (N := Free) (d := d)
      embedding schedule presentations last freeSchedule freePresentations freeIndex
      (terminalFree_owners data wf schedule last hlast presentations) top
  rw [terminalFreeStepState_eq_original_append]
  rw [lineRestrict_lineExtend (M := data.incidence) (N := Free) (d := d) embedding top small]
  change terminalRawChart (M := Free) (d := d) freeSchedule freePath freePresentations freeIndex
      (Eq.symm (terminalFree_atomCount data wf schedule last))
      (definition73GrowingHistoryAppend (M := Free) (d := d) 0
        (backwardZeroHistory (M := Free) (d := d) freePath small,
          (actualTopOutputPair (M := Free) (d := d) freeSchedule freePresentations freeIndex
            ((topSplit (d := d) freePath).symm
              (terminalFreeFixedTop data wf schedule last hlast fixed, freeOther)), clock))) = _
  rw [pairRead]


end
end Boltzmann.Molecule.Section14FirstCutFreeNativeInput
