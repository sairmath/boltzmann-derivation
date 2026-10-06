module

public import Boltzmann.Molecule.Definition814TerminalNormalizedStarIntegral
public import Boltzmann.Molecule.Definition73FullRetainedTopSource
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Existing full-source normalized functional and its actual terminal cut

For a full ORIGINAL all-C molecule, cut its actual final scheduled atom.
The EXISTING original full-real regular associated lower integral equals
the independently constructed free/fixed native iterated integral with
both original Definition 7.3 epsilon factors and the SAME star/time test.

Original fullness is used only to identify the original full-real source
with its unique retained-top fiber. Neither cut output is assumed full.
Positive dimension and epsilon are retained from the original-source
backward assembly. The supplied empty fixed-top tuple is arbitrary; no
bottom phase, real clock, zero fiber or epsilon exponent is discarded.
This is a regular-only terminal all-C identity, not unrestricted Delta or
general Proposition 8.14, and it does not assume the desired source law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.FullTerminalNormalizedCut

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open TerminalCutSchedule TerminalCutTopCoordinates
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open TerminalFreeFixedBoundary RetainedFixedTopDisintegration
open TerminalNormalizedStarIntegral FullRetainedTopSource
open scoped ENNReal

noncomputable section

private theorem full_fixedAreTop {M : RawIncidence} (hfull : M.IsFull)
    (edge : M.Edge) (fixed : edge ∈ M.fixedEndEdges) : M.IsTopEnd edge := by
  exact False.elim (((M.isFull_iff_no_fixedEnd).mp hfull edge)
    ((M.mem_fixedEndEdges edge).mp fixed))

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
  (hfull : data.incidence.IsFull)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "M" => data.incidence
local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed chosen false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)
local notation "C" => generalCutOutputRealAssociatedMeasurableEquiv data wellFormed chosen d

include allC

/-- Existing original full-real normalized functional, SAME observable,
and independently constructed native output laws in the correct order. -/
theorem fullRegularAssociatedLIntegral_terminalCut
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon Q =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        (∫⁻ free,
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) *
            (∫⁻ remainder, Q ((C).symm
              ((definition73RestrictStarPhase d (Free) free.1, free.2),
                (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
              ∂retainedFixedTopKernel
                (terminalOutputSchedule data wellFormed schedule last false) fixedPath
                (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
                (outputFixedTopFromFreeState data wellFormed chosen false
                  (full_fixedAreTop hfull) fixed free))
          ∂retainedFixedTopKernel
            (terminalOutputSchedule data wellFormed schedule last true) freePath
            (terminalFreePresentations data wellFormed schedule last presentations) epsilon
            (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) := by
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [lintegral_fullRegularAssociatedMeasure_eq_retainedFixedTop
    schedule hfull wellFormed.linePathWellFormed presentations hd hepsilon fixed hQ]
  exact lintegral_terminalNormalizedStarIntegral data wellFormed schedule last hlast allC
    (full_fixedAreTop hfull) presentations hepsilon fixed hQ

end

end Boltzmann.Molecule.FullTerminalNormalizedCut
