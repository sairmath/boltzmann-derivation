module

public import Boltzmann.Molecule.Definition818RegularIntegralSplitting
public import Boltzmann.Molecule.Definition814FullTerminalNormalizedCut
public import Boltzmann.Molecule.Definition814TerminalMeasurableIntegral

/-!
# One actual support splitting followed by the terminal singleton cut

Locked source: arXiv:2408.07818v3, Definition 8.9 and the proof of
Proposition 8.18, printed pages 70 and 74, using the actual (8.3)-(8.4)
terminal singleton all-C identity. The finite cells partition only the
support of the SAME original star/real-time observable.

Every branch uses the actual free output's OWN outer law and the actual
fixed output's OWN inner law. Its copied fixed parameter is read from
the SAME free raw state. Both exact epsilon factors occur once, and the
branch test is the literal original `cell.indicator Q` pulled through
the existing inverse star/time chart. No independent product test,
output fullness, assumed source identity, or new kernel is introduced.

The lower equality permits zero and infinite masses and values. The
signed real equality derives every branch's genuine native-cut L1 from
the original source L1. Empty splitting families and empty output
carriers are allowed. Original fullness, positive dimension/radius,
all-C kind and the actual terminal atom remain explicit. This is one
splitting followed by one proved cut, not general Proposition 8.18,
an arbitrary operation sequence, unrestricted Delta or a physical event.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalCutSplitting

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open TerminalCutSchedule TerminalCutTopCoordinates
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open TerminalFreeFixedBoundary RetainedFixedTopDisintegration
open TerminalNativeCutKernel
open scoped ENNReal

noncomputable section

private theorem full_fixedAreTop {M : RawIncidence} (hfull : M.IsFull)
    (edge : M.Edge) (fixed : edge ∈ M.fixedEndEdges) : M.IsTopEnd edge := by
  exact False.elim (((M.isFull_iff_no_fixedEnd).mp hfull edge)
    ((M.mem_fixedEndEdges edge).mp fixed))

variable {d : ℕ} {ι : Type*}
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
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "fixedSchedule" => terminalOutputSchedule data wellFormed schedule last false
local notation "freePresentations" => terminalFreePresentations data wellFormed schedule last presentations
local notation "fixedPresentations" => terminalFixedPresentations data wellFormed schedule last presentations
local notation "SF" => Definition73AllEdgeRealAssociatedVariables d (Free)
local notation "SR" => Definition73AllEdgeRealAssociatedVariables d (Fixed)
local notation "C" => generalCutOutputRealAssociatedMeasurableEquiv data wellFormed chosen d

include allC

/-- The existing original lower functional equals the sum of actual
free-outer/fixed-inner native branch integrals, with no finiteness premise. -/
theorem fullRegularAssociatedLIntegral_terminalCut_sum_indicator
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d M))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q)
    (hcover : Function.support Q ⊆ ⋃ j ∈ pieces, cells j) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon Q =
      ∑ j ∈ pieces,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
          (∫⁻ free,
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon) *
              (∫⁻ remainder, (cells j).indicator Q ((C).symm
                ((definition73RestrictStarPhase d (Free) free.1, free.2),
                  (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
                ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
                  (outputFixedTopFromFreeState data wellFormed chosen false
                    (full_fixedAreTop hfull) fixed free))
            ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
              (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) := by
  refine (schedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator
    hfull wellFormed.linePathWellFormed presentations epsilon pieces cells
      hmeasurable hdisjoint hQ hcover).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  exact FullTerminalNormalizedCut.fullRegularAssociatedLIntegral_terminalCut
    data wellFormed schedule last hlast allC hfull presentations hd hepsilon fixed
      (hQ.indicator (hmeasurable j hj))

/-- Original-source L1 proves every native-cut branch is L1 and gives
the actual normalized signed sum, without branch or output L1 premises. -/
theorem fullRegularAssociatedIntegral_terminalCut_sum_indicator
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d M))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    {Q : Definition73RealAssociatedVariables d M → ℝ}
    (hQ : Measurable Q)
    (hL1 : Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      hfull wellFormed.linePathWellFormed presentations epsilon))
    (hcover : Function.support Q ⊆ ⋃ j ∈ pieces, cells j) :
    (∀ j ∈ pieces, Integrable (fun pair : SF × SR => (cells j).indicator Q ((C).symm
        ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
          (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2))))
      (terminalNativeCutKernel data wellFormed schedule last hlast
        (full_fixedAreTop hfull) presentations epsilon fixed)) ∧
    schedule.definition73FullRegularAssociatedIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon Q =
      ∑ j ∈ pieces,
        definition73AssociatedEpsilonFactor d (Free) epsilon *
          (∫ free, definition73AssociatedEpsilonFactor d (Fixed) epsilon *
            (∫ remainder, (cells j).indicator Q ((C).symm
              ((definition73RestrictStarPhase d (Free) free.1, free.2),
                (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
              ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
                (outputFixedTopFromFreeState data wellFormed chosen false
                  (full_fixedAreTop hfull) fixed free))
            ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
              (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) := by
  have split := schedule.definition73FullRegularAssociatedIntegral_eq_sum_indicator
    hfull wellFormed.linePathWellFormed presentations epsilon pieces cells
      hmeasurable hdisjoint hL1 hcover
  constructor
  · intro j hj
    exact (TerminalMeasurableIntegral.integrable_terminalNativeCut_iff_original
      data wellFormed schedule last hlast allC hfull presentations hd hepsilon fixed
        ((cells j).indicator Q) (hQ.indicator (hmeasurable j hj))).mpr (split.1 j hj)
  · refine split.2.trans ?_
    apply Finset.sum_congr rfl
    intro j hj
    exact TerminalMeasurableIntegral.fullRegularAssociatedIntegral_terminalCut
      data wellFormed schedule last hlast allC hfull presentations hd hepsilon fixed
        ((cells j).indicator Q) (hQ.indicator (hmeasurable j hj)) (split.1 j hj)

end

end Boltzmann.Molecule.TerminalCutSplitting
