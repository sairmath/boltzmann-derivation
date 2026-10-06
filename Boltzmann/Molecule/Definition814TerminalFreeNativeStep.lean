module

public import Boltzmann.Molecule.Definition814TerminalFreeBackwardKernel
public import Boltzmann.Molecule.Definition814TerminalFreeTopSplit
public import Boltzmann.Molecule.Definition73BackwardSpectatorReconstruction

/-!
# The actual native free-step decoder has no fixed-complement parameter

Use the actual free output's own inverse top split, its literal original
fixed-top input, and its independently supplied native complementary tuple.
The existing one-atom terminal raw chart then decodes a zero-history bottom
seed and the actual ordered free output pair with the SAME signed clock.

This definition has no original fixed-complement tuple at all. For EVERY
such tuple, assembling the original top and restoring omitted original
live coordinates gives exactly this same free raw state through the C685
decoder. The proof uses the actual C686 top restriction and the pointwise
line restriction/extension inverse, never a reference or default fixed
tuple and never a point chosen from a positive-mass fiber.

The native decoder is jointly measurable in all its genuine parameters.
All-C is needed only for the actual original/output top-split comparison,
not for the decoder or its measurability. No fixed-ends-are-top, support,
positivity, fullness or source-measure premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalFreeNativeStep

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFreeLineEmbedding TerminalFreeFixedBoundary
open RetainedFixedTopDisintegration TerminalOutputTopVolume TerminalFreeTopSplit
open TerminalFixedTopRawSurface TerminalFreeBackwardKernel
open LiveLineRestriction BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixRestriction
open BackwardSpectatorReconstruction

noncomputable section

private theorem measurable_native_section
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (f : A → B → C → D)
    (hf : Measurable (fun pair : (A × B) × C => f pair.1.1 pair.1.2 pair.2))
    (a : A) (b : B) : Measurable (f a b) :=
  hf.comp (measurable_prodMk_left (x := (a, b)))

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  {d : ℕ}

local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "freePresentations" => terminalFreePresentations data wellFormed schedule last presentations
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)
local notation "embedding" => terminalFreeLineEmbedding data wellFormed schedule last hlast

/-- Decode directly on the actual free carrier. Neither its top input
nor its full zero-history bottom seed contains any fixed-complement tuple. -/
def terminalFreeNativeStepState
    (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    (step : ℝ × Definition73LinePhaseConfiguration d (Free)) :
    Definition73AllEdgeRealAssociatedVariables d (Free) :=
  terminalRawChart (M := Free) (d := d) freeSchedule freePath freePresentations freeIndex
    (Eq.symm (terminalFree_atomCount data wellFormed schedule last))
    (definition73GrowingHistoryAppend (M := Free) (d := d) 0
      (backwardZeroHistory (M := Free) (d := d) freePath step.2,
        (actualTopOutputPair (M := Free) (d := d) freeSchedule freePresentations freeIndex
          ((topSplit (d := d) freePath).symm
            (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther)),
          step.1)))

/-- Joint measurability includes the original supplied fixed tuple, the
actual native free complementary tuple, the complete small live state and
the signed clock. There is no fixed-complement parameter to fix or choose. -/
theorem measurable_terminalFreeNativeStepState_joint :
    Measurable (fun pair :
      (FixedTopPhase d data.incidence × ComplementTopPhase d freePath) ×
        (ℝ × Definition73LinePhaseConfiguration d (Free)) =>
      terminalFreeNativeStepState (d := d) data wellFormed schedule last hlast presentations
        pair.1.1 pair.1.2 pair.2) := by
  let Input := (FixedTopPhase d data.incidence × ComplementTopPhase d freePath) ×
    (ℝ × Definition73LinePhaseConfiguration d (Free))
  have topMeasurable : Measurable (fun pair : Input =>
      (topSplit (d := d) freePath).symm
        (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast pair.1.1,
          pair.1.2)) :=
    (topSplit (d := d) freePath).symm.measurable.comp
      (((measurable_terminalFreeFixedTop data wellFormed schedule last hlast d).comp
        (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
  have bottomMeasurable : Measurable (fun pair : Input =>
      backwardZeroHistory (M := Free) (d := d) freePath pair.2.2) :=
    (measurable_backwardZeroHistory (M := Free) (d := d) freePath).comp
      (measurable_snd.comp measurable_snd)
  have outputMeasurable : Measurable (fun pair : Input =>
      (actualTopOutputPair (M := Free) (d := d) freeSchedule freePresentations freeIndex
        ((topSplit (d := d) freePath).symm
          (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast pair.1.1,
            pair.1.2)), pair.2.1)) :=
    ((measurable_actualTopOutputPair (M := Free) (d := d)
      freeSchedule freePresentations freeIndex).comp topMeasurable).prodMk
        (measurable_fst.comp measurable_snd)
  have historyMeasurable : Measurable (fun pair : Input =>
      definition73GrowingHistoryAppend (M := Free) (d := d) 0
        (backwardZeroHistory (M := Free) (d := d) freePath pair.2.2,
          (actualTopOutputPair (M := Free) (d := d) freeSchedule freePresentations freeIndex
            ((topSplit (d := d) freePath).symm
              (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast pair.1.1,
                pair.1.2)), pair.2.1))) :=
    (measurable_definition73GrowingHistoryAppend (M := Free) (d := d) 0).comp
      (bottomMeasurable.prodMk outputMeasurable)
  exact (terminalRawChart (M := Free) (d := d) freeSchedule freePath freePresentations freeIndex
    (Eq.symm (terminalFree_atomCount data wellFormed schedule last))).measurable.comp
      historyMeasurable

/-- Fixing only the genuine native top inputs leaves a measurable reader
of the entire free live tuple and its signed local clock. -/
theorem measurable_terminalFreeNativeStepState
    (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath) :
    Measurable (terminalFreeNativeStepState (d := d) data wellFormed schedule last hlast
      presentations fixed freeOther) :=
  measurable_native_section
    (A := FixedTopPhase d data.incidence) (B := ComplementTopPhase d freePath)
    (C := ℝ × Definition73LinePhaseConfiguration d (Free))
    (D := Definition73AllEdgeRealAssociatedVariables d (Free))
    (terminalFreeNativeStepState (d := d) data wellFormed schedule last hlast presentations)
    (measurable_terminalFreeNativeStepState_joint (d := d)
      data wellFormed schedule last hlast presentations) fixed freeOther

variable (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)

local notation "split" => terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d

/-- EVERY original fixed-complement tuple gives the same native free raw
state. The preceding original live state restores spectators from the
assembled original top, while the actual retained free live is exactly small. -/
theorem terminalFreeNativeStepState_eq_extendedStep
    (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    (fixedOther : ComplementTopPhase d fixedPath)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) :
    let top := (topSplit (d := d) wellFormed.linePathWellFormed).symm
      (fixed, (split).symm (freeOther, fixedOther))
    terminalFreeNativeStepState data wellFormed schedule last hlast presentations
        fixed freeOther (clock, small) =
      terminalFreeStepState data wellFormed schedule last hlast presentations
        top (clock, lineExtend (M := data.incidence) (N := Free) (d := d) embedding top small) := by
  dsimp only
  let top : Definition73LinePhaseConfiguration d data.incidence :=
    (topSplit (d := d) wellFormed.linePathWellFormed).symm
      (fixed, (split).symm (freeOther, fixedOther))
  have restricted := terminalFree_restrict_nativeOutputInput data wellFormed schedule last hlast
    allC fixed freeOther fixedOther
  have pairRead :
      actualTopOutputPair (M := Free) (d := d) freeSchedule freePresentations freeIndex
        ((topSplit (d := d) freePath).symm
          (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther)) =
      actualTopOutputPair (M := data.incidence) (d := d) schedule presentations last top := by
    rw [← restricted]
    exact actualTopOutputPair_lineRestrict (M := data.incidence) (N := Free) (d := d)
      embedding schedule presentations last freeSchedule freePresentations freeIndex
      (terminalFree_owners data wellFormed schedule last hlast presentations) top
  rw [terminalFreeStepState_eq_original_append]
  rw [lineRestrict_lineExtend (M := data.incidence) (N := Free) (d := d) embedding top small]
  change terminalRawChart (M := Free) (d := d) freeSchedule freePath freePresentations freeIndex
      (Eq.symm (terminalFree_atomCount data wellFormed schedule last))
      (definition73GrowingHistoryAppend (M := Free) (d := d) 0
        (backwardZeroHistory (M := Free) (d := d) freePath small,
          (actualTopOutputPair (M := Free) (d := d) freeSchedule freePresentations freeIndex
            ((topSplit (d := d) freePath).symm
              (terminalFreeFixedTop data wellFormed schedule last hlast fixed, freeOther)), clock))) = _
  rw [pairRead]

end

end Boltzmann.Molecule.TerminalFreeNativeStep
