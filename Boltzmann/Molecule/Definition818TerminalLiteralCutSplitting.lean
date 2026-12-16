module

public import Boltzmann.Molecule.Definition818TerminalCutSplitting
public import Boltzmann.HardSphere.Definition57InitialLiteralRegularIntegrability

/-!
# Actual initial literal-input subcases after one terminal cut

Locked source: arXiv:2408.07818v3, equations (7.8), (8.3)--(8.4)
and Definition 8.9 / Proposition 8.18 (8.9), printed pages 65--75.
The literal initial input is partitioned only on its own support, and
each term uses the actual output laws and copied fixed parameter.
Normalized initial data prove all branch L1 conditions and the total
normalized upper bound. No extra L1, source identity, compactness or
output fullness is assumed. This is the initial-source terminal singleton
all-C case, not a positive-time estimate, general operation sequence,
unrestricted Delta, physical-event identity or full Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalLiteralCutSplitting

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


variable (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
  {epsilon : ℝ}
  (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)

local notation "literalQ" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)

/-- The genuine normalized initial source supplies every subcase's native
cut L1 and bounds their TOTAL with the unchanged original epsilon factor. -/
theorem terminalLiteralCut_sum_integrable_and_le_of_initial
    (hd : 0 < d) (hepsilon : 0 < epsilon) (small : epsilon ≤ 1)
    (fixed : FixedTopPhase d M)
    (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d M))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    (hcover : Function.support literalQ ⊆ ⋃ j ∈ pieces, cells j)
    (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (initial : ∀ z, fA 0 z = (f0 z).toReal)
    (bottomTime : ∀ edge : data.incidence.BottomEnd,
      definition73BottomEndStartTime lowest tau edge = 0) :
    (∀ j ∈ pieces, Integrable (fun pair : SF × SR => (cells j).indicator literalQ ((C).symm
        ((definition73RestrictStarPhase d (Free) pair.1.1, pair.1.2),
          (definition73RestrictStarPhase d (Fixed) pair.2.1, pair.2.2))))
      (terminalNativeCutKernel data wellFormed schedule last hlast
        (full_fixedAreTop hfull) presentations epsilon fixed)) ∧
      (∑ j ∈ pieces,
        definition73AssociatedEpsilonFactor d (Free) epsilon *
          (∫ free, definition73AssociatedEpsilonFactor d (Fixed) epsilon *
            (∫ remainder, (cells j).indicator literalQ ((C).symm
              ((definition73RestrictStarPhase d (Free) free.1, free.2),
                (definition73RestrictStarPhase d (Fixed) remainder.1, remainder.2)))
              ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
                (outputFixedTopFromFreeState data wellFormed chosen false
                  (full_fixedAreTop hfull) fixed free))
            ∂retainedFixedTopKernel freeSchedule freePath freePresentations epsilon
              (terminalFreeFixedTop data wellFormed schedule last hlast fixed))) ≤
      definition73AssociatedEpsilonFactor d M epsilon := by
  have sourceFacts :=
    schedule.definition73FullRegularAssociatedIntegral_initial_integrable_and_le
      hfull lowest labels tau fA initialLinks presentations f0 initial bottomTime hepsilon small
  have formula := TerminalCutSplitting.fullRegularAssociatedIntegral_terminalCut_sum_indicator
    data wellFormed schedule last hlast allC hfull presentations hd hepsilon fixed
      pieces cells hmeasurable hdisjoint
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks)) sourceFacts.1 hcover
  exact ⟨formula.1, formula.2.symm.trans_le sourceFacts.2⟩

end

end Boltzmann.Molecule.TerminalLiteralCutSplitting

