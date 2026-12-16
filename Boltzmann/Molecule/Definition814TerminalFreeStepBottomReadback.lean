module

public import Boltzmann.Molecule.Definition814TerminalFreeBackwardKernel
public import Boltzmann.Molecule.Definition814TerminalActualAnchorGeometry

/-!
# Pointwise free-step bottoms and actual cut-anchor phases

Every literal bottom of the actual free output reads the supplied reverse
step's live phase at that bottom's ORIGINAL owner. The proof exposes the
existing terminal chart's bottom block and the existing zero-history seed;
it includes every free empty line and does not restrict to kernel support.

The actual same-class free anchor is a bottom end by terminal cut geometry,
so its phase is the same supplied live coordinate. Every free atom clock
is the complete signed step clock. No epsilon, positivity, all-C, fullness,
source identity or measure hypothesis occurs. These are local coordinates
for the fixed-chart bridge, not native cut-source composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeStepBottomReadback

open Classical MeasureTheory
open RawIncidence.OvSegment
open AffectedSegmentPorts
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutAnchorFree
open TerminalCutSchedule TerminalFreeLineEmbedding TerminalFreeBackwardKernel
open TerminalActualAnchorGeometry LiveLineRestriction
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem backwardZeroHistory_bottom (hpath : M.LinePathWellFormed)
    (live : Definition73LinePhaseConfiguration d M) (bottom : M.BottomEnd) :
    (backwardZeroHistory hpath live).1 bottom = live (M.lineOfEdge bottom.val) := by
  have evaluate := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : M.Line => PhasePoint d) hpath.lineEnds.lineEquivBottomEnd.symm
    ((definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).symm live) bottom
  change definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d
      ((definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d).symm live)
      (M.lineOfEdge bottom.val) = (backwardZeroHistory hpath live).1 bottom at evaluate
  rw [MeasurableEquiv.apply_symm_apply] at evaluate
  exact evaluate.symm

private theorem terminalRawChart_bottom
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (last : index.val + 1 = M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M (index.val + 1)) (bottom : M.BottomEnd) :
    (terminalRawChart schedule hpath presentations index last history).1 bottom.val =
      history.1 bottom := by
  exact congrArg
    (fun full : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) => full.1 bottom)
    (terminalRawChart_coordinates schedule hpath presentations index last history)

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection true)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)

/-- EVERY actual free bottom, including an empty-line bottom, reads its
supplied recovered live coordinate at the literal original owner. -/
theorem terminalFreeStepState_bottom
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence)
    (bottom : (Free).BottomEnd) :
    (terminalFreeStepState data wellFormed schedule last hlast presentations top step).1 bottom.val =
      step.2 (terminalFreeLineEmbedding data wellFormed schedule last hlast
        ((Free).lineOfEdge bottom.val)) := by
  rw [terminalFreeStepState_eq_original_append]
  exact (terminalRawChart_bottom freeSchedule freePath
    (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
    (Eq.symm (terminalFree_atomCount data wellFormed schedule last))
    (definition73GrowingHistoryAppend 0
      (backwardZeroHistory freePath
        (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step.2),
        (actualTopOutputPair schedule presentations last top, step.1))) bottom).trans
    (backwardZeroHistory_bottom freePath
      (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step.2) bottom)

/-- The literal actual free anchor, not an independently chosen edge,
reads the supplied step live phase at its exact original owner. -/
theorem terminalFreeStepState_anchor
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence)
    (edgeClass : AffectedOriginalClass wellFormed.linePathWellFormed selection) :
    (terminalFreeStepState data wellFormed schedule last hlast presentations top step).1
        (generalCutAnchorFreeStar data wellFormed selection edgeClass).val =
      step.2 (terminalFreeLineEmbedding data wellFormed schedule last hlast
        ((Free).lineOfEdge (generalCutAnchorFreeStar data wellFormed selection edgeClass).val)) :=
  terminalFreeStepState_bottom data wellFormed schedule last hlast presentations top step
    ⟨(generalCutAnchorFreeStar data wellFormed selection edgeClass).val,
      terminalAnchorFree_isBottomEnd data wellFormed schedule last hlast edgeClass⟩

/-- The actual free atom's complete real clock is retained unchanged,
independently of every supplied phase and without a support restriction. -/
theorem terminalFreeStepState_time
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence) (atom : (Free).Atom) :
    (terminalFreeStepState data wellFormed schedule last hlast presentations top step).2 atom =
      step.1 := by
  rw [terminalFreeStepState_eq_original_append]
  have read := congrArg
    (fun full : Definition73BottomEndPhaseConfiguration d (Free) ×
      ((Free).Atom → Definition73LocalPhaseTimeOutput d) => (full.2 atom).2)
    (terminalRawChart_coordinates freeSchedule freePath
      (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
      (Eq.symm (terminalFree_atomCount data wellFormed schedule last))
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory freePath
          (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step.2),
          (actualTopOutputPair schedule presentations last top, step.1))))
  simpa only [definition73AtomOutputHistoryMeasurableEquiv_apply,
    RawIncidence.Definition73AtomBranchPresentation.kernelOutputCoordinates,
    definition73GrowingHistoryAppend, Fin.snoc_zero] using read

end

end Boltzmann.Molecule.TerminalFreeStepBottomReadback
