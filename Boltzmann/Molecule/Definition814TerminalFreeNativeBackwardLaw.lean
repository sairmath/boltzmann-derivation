module

public import Boltzmann.Molecule.Definition814TerminalFreeNativeStep

/-!
# The actual free native step law is its independently recursive full law

The actual free output has one atom, proved by the original terminal-cut
construction. The public explicit singleton recursion theorem identifies
its OWN actual reverse local law, mapped through its existing terminal raw
chart, with its OWN full backward regular-state law. The map is exactly
the native C700 decoder, with the same free top, small live tuple and clock.

Both the map identity and its arbitrary whole-state test consumers use only
the genuine original fixed input and actual native free complement tuple.
There is no fixed-complement argument, reference tuple, positivity witness,
all-C, fixed-ends-are-top, support or source-composition premise. Arbitrary
real epsilon, arbitrary dimension and every empty spectator are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeNativeBackwardLaw

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFreeLineEmbedding TerminalFreeFixedBoundary
open RetainedFixedTopDisintegration TerminalFreeBackwardKernel TerminalFreeNativeStep
open BackwardPrefixSuccessor RegularJointBackwardAssembly
open scoped ENNReal

noncomputable section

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
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "freePresentations" => terminalFreePresentations data wellFormed schedule last presentations
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)

/-- The output's OWN true local law and native decoder recover its OWN
independently recursive full raw law, with no original fixed-complement input. -/
theorem terminalFreeNativeBackwardLaw_map
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath) :
    (actualReverseLiveKernel (M := Free) (d := d) freeSchedule freePath freePresentations freeIndex
      epsilon ((topSplit (d := d) freePath).symm
        (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther))).map
      (terminalFreeNativeStepState (d := d) data wellFormed schedule last hlast presentations
        fixed freeOther) =
    backwardRegularStateKernel (M := Free) (d := d) freeSchedule freePath freePresentations
      epsilon ((topSplit (d := d) freePath).symm
        (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther)) := by
  exact singletonBackwardRegularState_map_explicit (M := Free) (d := d)
    freeSchedule freePath freePresentations
    (terminalFree_atomCount data wellFormed schedule last) epsilon
    ((topSplit (d := d) freePath).symm
      (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther))

/-- The SAME arbitrary measurable test of the entire actual free raw
state is preserved, including empty-line phases and every signed clock. -/
theorem lintegral_terminalFreeNativeBackwardLaw
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel (M := Free) (d := d)
      freeSchedule freePath freePresentations epsilon ((topSplit (d := d) freePath).symm
        (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther))) =
      ∫⁻ step, Q (terminalFreeNativeStepState (d := d)
        data wellFormed schedule last hlast presentations fixed freeOther step)
        ∂actualReverseLiveKernel (M := Free) (d := d) freeSchedule freePath freePresentations
          freeIndex epsilon ((topSplit (d := d) freePath).symm
            (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther)) := by
  rw [← terminalFreeNativeBackwardLaw_map data wellFormed schedule last hlast presentations
    epsilon fixed freeOther]
  exact lintegral_map hQ (measurable_terminalFreeNativeStepState (d := d)
    data wellFormed schedule last hlast presentations fixed freeOther)

/-- Joint tests may retain both native top parameters and the entire raw
state. The supplied fixed tuple is unchanged and no output coordinate is
replaced by a marginalized or independently sampled one. -/
theorem lintegral_terminalFreeNativeBackwardLaw_joint
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (freeOther : ComplementTopPhase d freePath)
    {Q : (FixedTopPhase d data.incidence × ComplementTopPhase d freePath) ×
      Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q ((fixed, freeOther), state)
      ∂backwardRegularStateKernel (M := Free) (d := d) freeSchedule freePath freePresentations
        epsilon ((topSplit (d := d) freePath).symm
          (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther))) =
      ∫⁻ step, Q ((fixed, freeOther), terminalFreeNativeStepState (d := d)
        data wellFormed schedule last hlast presentations fixed freeOther step)
        ∂actualReverseLiveKernel (M := Free) (d := d) freeSchedule freePath freePresentations
          freeIndex epsilon ((topSplit (d := d) freePath).symm
            (terminalFreeFixedTop (d := d) data wellFormed schedule last hlast fixed, freeOther)) :=
  lintegral_terminalFreeNativeBackwardLaw data wellFormed schedule last hlast presentations
    epsilon fixed freeOther (Q := fun state => Q ((fixed, freeOther), state))
    (hQ.comp (measurable_const.prodMk measurable_id))

end

end Boltzmann.Molecule.TerminalFreeNativeBackwardLaw
