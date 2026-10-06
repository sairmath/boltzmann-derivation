module

public import Boltzmann.Molecule.ActualMixedTwoSourceInsertion

/-!
The actual elementary-two mixed-port factory is called here, then its
constructed family and carriers are used in both source-insertion endpoints.
No one-atom, O-kind, branch-family, bottom-carrier, or fixed-carrier
certificate is a caller input. The witnesses are chosen before dimension,
epsilon and the complete original test. Scope remains THIS co-singleton
mixed-two O-deletion cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedTwoActualFactoryConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery ActualOneAtomMixedOFixedEvaluation
open ReviewerP814MixedTwoNativeInsertion ReviewerP814MixedTwoSourceInsertion
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S false)

/-- Actual shape and actual mixed fixed ports construct the native fixed
child and prove both original-source and normalized-functional identities.
All retained C/O atoms, empty spectators, signed clocks, and the same whole
observable remain inside the two ordered integrals. -/
theorem exists_actual_mixed_two_source_insertion
    (full : source.IsFull)
    (shape : (B).PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (B).Port)
    (upperSide : (B).portSide upper = .top)
    (lowerSide : (B).portSide lower = .bottom)
    (upperFixed : (B).edgeForm ((B).portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : (B).edgeForm ((B).portEdge lower) = .nonemptyEnd .fixed)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (A).Definition73AtomLinearization)
    (scheduleB : (B).Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (A).Definition73AtomBranchPresentationFamily) :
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
        (∀ (d : ℕ) (epsilon : ℝ)
          (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞),
          Measurable Q →
          (∫⁻ state, Q state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
            ∫⁻ freeState, ∫⁻ fixedState,
              Q (recoverOriginalCutPair source deletion.sourceWellFormed S d
                (freeState, fixedState))
              ∂mixedFixedKernel scheduleB
                (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false).linePathWellFormed
                pB one bottomShape fixedShape epsilon
                (generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
                  (generalCutAnchoredParameters source deletion.sourceWellFormed S d
                    (full_original_fixed source full d)
                    (definition73RestrictStarPhase d (A) freeState.1, freeState.2)))
              ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon) ∧
        (∀ (d : ℕ) (epsilon : ℝ), 0 < epsilon →
          ∀ (Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞),
          Measurable Q →
          schedule.definition73FullRegularAssociatedLIntegral full
              deletion.sourceWellFormed.linePathWellFormed presentations epsilon Q =
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d (A) epsilon) *
              (∫⁻ freeState,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
                  (∫⁻ fixedState,
                    Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm
                      (recoverOriginalCutPair source deletion.sourceWellFormed S d
                        (freeState, fixedState)))
                    ∂mixedFixedKernel scheduleB
                      (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false).linePathWellFormed
                      pB one bottomShape fixedShape epsilon
                      (generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
                        (generalCutAnchoredParameters source deletion.sourceWellFormed S d
                          (full_original_fixed source full d)
                          (definition73RestrictStarPhase d (A) freeState.1, freeState.2))))
                ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon)) := by
  obtain ⟨one, pB, hO, topRead, bottomRead, fixedShape, bottomShape⟩ :=
    exists_actual_mixed_two_family source deletion.sourceWellFormed S scheduleB
      shape upper lower upperSide lowerSide upperFixed lowerFixed
  refine ⟨one, pB, bottomShape, fixedShape, hO, topRead, bottomRead, ?_, ?_⟩
  · intro d epsilon Q hQ
    exact lintegral_original_eq_native_mixed_fixed deletion full shape schedule targetSchedule
      scheduleA scheduleB presentations targetPresentations pA pB one bottomShape
      fixedShape hO epsilon hQ
  · intro d epsilon hepsilon Q hQ
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact fullRegularAssociatedLIntegral_native_mixed_fixed deletion full shape schedule
      targetSchedule scheduleA scheduleB presentations targetPresentations pA pB one
      bottomShape fixedShape hO hepsilon hQ

end
end Boltzmann.Molecule.ReviewerP814MixedTwoActualFactoryConsumer
