module

public import Boltzmann.Molecule.ActualMixedTwoFactoryConsumer
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Original literal input through the actual mixed-two native fixed child

The actual mixed-port factory and proved source insertion are applied to
the original equation-(7.8) input with its full real-time zero extension
and original measurable event. Both actual epsilon factors, all free-source
empty coordinates and the dependent copied fixed tuple stay in the formula.
No structural family, source identity, event descent or mass bound is assumed.
This is THIS co-singleton mixed-{2} branch, not full P8.14 or P8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralMixedTwoNative

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery ActualOneAtomMixedOFixedEvaluation
open ReviewerP814MixedTwoNativeInsertion ReviewerP814MixedTwoActualFactoryConsumer
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S false)

/-- The SAME original literal event input has the actual ordered free/native
fixed integral. Its one-atom presentation and complete carriers are produced
from the actual mixed fixed ports, not supplied to the analytic consumer. -/
theorem exists_literal_indicator_eq_native_mixed_fixed
    {d : ℕ} (hfull : source.IsFull)
    (shape : (B).PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (B).Port)
    (upperSide : (B).portSide upper = .top)
    (lowerSide : (B).portSide lower = .bottom)
    (upperFixed : (B).edgeForm ((B).portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : (B).edgeForm ((B).portEdge lower) = .nonemptyEnd .fixed)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      deletion.sourceWellFormed labels epsilon)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (A).Definition73AtomLinearization)
    (scheduleB : (B).Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input))
    ∃ one : (B).atomCount = 1,
      let atom := scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ pB : (B).Definition73AtomBranchPresentationFamily,
      ∃ bottomShape : ∀ edge : (B).Edge, (B).IsBottomEnd edge ↔
        edge = (pB atom).bottomEdgeAtSlot 0 ∨ edge = (pB atom).bottomEdgeAtSlot 1,
      ∃ fixedShape : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
        edge = (pB atom).topEdgeAtSlot 0 ∨ edge = (pB atom).bottomEdgeAtSlot 1,
        (B).atomKind atom = .O ∧
        (pB atom).topPortAtSlot 0 = upper ∧
        (pB atom).bottomPortAtSlot 1 = lower ∧
        schedule.definition73FullRegularAssociatedLIntegral hfull
            deletion.sourceWellFormed.linePathWellFormed presentations epsilon originalQ =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (A) epsilon) *
            (∫⁻ freeState,
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
                (∫⁻ fixedState,
                  originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
                    hfull).symm (recoverOriginalCutPair source
                      deletion.sourceWellFormed S d (freeState, fixedState)))
                  ∂mixedFixedKernel scheduleB
                    (generalCutOutputData_wellFormed source
                      deletion.sourceWellFormed S false).linePathWellFormed
                    pB one bottomShape fixedShape epsilon
                    (generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
                      (generalCutAnchoredParameters source deletion.sourceWellFormed S d
                        (full_original_fixed source hfull d)
                        (definition73RestrictStarPhase d (A) freeState.1, freeState.2))))
              ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon) := by
  intro originalQ
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  obtain ⟨one, pB, bottomShape, fixedShape, hO, upperRead, lowerRead, _, normalized⟩ :=
    exists_actual_mixed_two_source_insertion deletion hfull shape upper lower
      upperSide lowerSide upperFixed lowerFixed schedule targetSchedule scheduleA
      scheduleB presentations targetPresentations pA
  exact ⟨one, pB, bottomShape, fixedShape, hO, upperRead, lowerRead,
    normalized d epsilon he originalQ originalMeasurable⟩

end

end Boltzmann.Molecule.ActualLiteralMixedTwoNative
