module

public import Boltzmann.Molecule.Definition814TerminalNormalizedStarIntegral
public import Boltzmann.Molecule.Definition814TerminalFixedEndsAreTop

/-!
# Actual recursive terminal peeling in the printed cut order

This operator is constructed independently by repeatedly cutting the actual
last scheduled atom as free and continuing on the actual fixed remainder.
The free output's OWN native retained-top law is outside the recursive
remainder operator. Its exact original epsilon factor occurs once. New
fixed inputs are read from that SAME outer state, and the original arbitrary
star/time observable is pulled through the actual inverse cut chart.

At zero fuel or zero atoms the operator is the existing normalized native
retained-top integral. Every fuel gives the same value as that original
integral, by the pointwise-in-fixed-parameter one-cut theorem. Output
well-formedness, all-C and top-only fixed ends are derived from the actual
construction; no step-law, fullness, dimension-positivity, support,
integrability, or source-identity premise is introduced.

Fuel bounds the number of cuts. This module does not claim that an arbitrary
fuel exhausts the atoms, or identify this restricted sequence with arbitrary
cut selections or all of Proposition 8.18. Empty coordinate carriers, all
signed real clocks, and zero or infinite integral values remain literal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalPeelingIntegral

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalCutSchedule
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding TerminalFreeFixedBoundary
open TerminalFixedEndsAreTop TerminalNormalizedStarIntegral
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}

/-- Genuine free-outer recursive native composition on the ACTUAL successive
fixed outputs. The stopping value is the original normalized retained-top
integral, not a probability normalization or an assumed source law. -/
def terminalPeelingIntegral (fuel : ℕ)
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match fuel with
  | 0 =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q (definition73RestrictStarPhase d data.incidence state.1, state.2)
          ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
            presentations epsilon fixed)
  | fuel + 1 =>
      if nonempty : 0 < data.incidence.atomCount then
        let last : Fin data.incidence.atomCount :=
          ⟨data.incidence.atomCount - 1, by omega⟩
        let hlast : last.val + 1 = data.incidence.atomCount := by
          dsimp only [last]
          omega
        let chosen : Finset data.incidence.Atom := {schedule.atomAt last}
        let free := generalCutOutputData data wellFormed chosen true
        let freeWF := generalCutOutputData_wellFormed data wellFormed chosen true
        let remainder := generalCutOutputData data wellFormed chosen false
        let remainderWF := generalCutOutputData_wellFormed data wellFormed chosen false
        let remainderAllC : ∀ atom : remainder.incidence.Atom,
            remainder.incidence.atomKind atom = .C := by
          intro atom
          rw [generalCutOutput_atomKind]
          exact allC (generalCutOutputAtomEquiv data wellFormed chosen false atom).val
        let remainderFixedTop : ∀ edge : remainder.incidence.Edge,
            edge ∈ remainder.incidence.fixedEndEdges → remainder.incidence.IsTopEnd edge :=
          terminalFixed_fixedEndsAreTop data wellFormed schedule last hlast allC fixedAreTop
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d free.incidence epsilon) *
          (∫⁻ freeState,
            terminalPeelingIntegral fuel remainder remainderWF
              (terminalOutputSchedule data wellFormed schedule last false)
              remainderAllC remainderFixedTop
              (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
              (outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed freeState)
              (fun remaining => Q
                ((generalCutOutputRealAssociatedMeasurableEquiv data wellFormed chosen d).symm
                  ((definition73RestrictStarPhase d free.incidence freeState.1, freeState.2),
                    remaining)))
            ∂retainedFixedTopKernel
              (terminalOutputSchedule data wellFormed schedule last true)
              freeWF.linePathWellFormed
              (terminalFreePresentations data wellFormed schedule last presentations) epsilon
              (terminalFreeFixedTop data wellFormed schedule last hlast fixed))
      else
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ state, Q (definition73RestrictStarPhase d data.incidence state.1, state.2)
            ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
              presentations epsilon fixed)

/-- At EVERY supplied fixed tuple and EVERY fuel, the actual recursive
composition equals the original normalized retained-top integral of the
SAME measurable star/time test. This is the restricted native induction
step from the proof of Proposition 8.18, with no output-fullness premise. -/
theorem terminalPeelingIntegral_eq_normalized (fuel : ℕ) :
    ∀ (data : MoleculeData) (wellFormed : data.WellFormed)
      (schedule : data.incidence.Definition73AtomLinearization)
      (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
      (fixedAreTop : ∀ edge : data.incidence.Edge,
        edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      {epsilon : ℝ} (_ : 0 < epsilon) (fixed : FixedTopPhase d data.incidence)
      {Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞}
      (_ : Measurable Q),
      terminalPeelingIntegral fuel data wellFormed schedule allC fixedAreTop
        presentations epsilon fixed Q =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ state, Q (definition73RestrictStarPhase d data.incidence state.1, state.2)
            ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
              presentations epsilon fixed) := by
  induction fuel with
  | zero =>
      intro data wellFormed schedule allC fixedAreTop presentations epsilon hepsilon fixed Q hQ
      rfl
  | succ fuel inductionHypothesis =>
      intro data wellFormed schedule allC fixedAreTop presentations epsilon hepsilon fixed Q hQ
      by_cases nonempty : 0 < data.incidence.atomCount
      · rw [terminalPeelingIntegral, dite_eq_left nonempty]
        let last : Fin data.incidence.atomCount :=
          ⟨data.incidence.atomCount - 1, by omega⟩
        have hlast : last.val + 1 = data.incidence.atomCount := by
          dsimp only [last]
          omega
        let chosen : Finset data.incidence.Atom := {schedule.atomAt last}
        let free := generalCutOutputData data wellFormed chosen true
        let freeWF := generalCutOutputData_wellFormed data wellFormed chosen true
        let remainder := generalCutOutputData data wellFormed chosen false
        let remainderWF := generalCutOutputData_wellFormed data wellFormed chosen false
        let freeSchedule := terminalOutputSchedule data wellFormed schedule last true
        let remainderSchedule := terminalOutputSchedule data wellFormed schedule last false
        let freePresentations := terminalFreePresentations data wellFormed schedule last presentations
        let remainderPresentations := terminalFixedPresentations data wellFormed schedule last presentations
        let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed chosen d
        let remainderAllC : ∀ atom : remainder.incidence.Atom,
            remainder.incidence.atomKind atom = .C := by
          intro atom
          rw [generalCutOutput_atomKind]
          exact allC (generalCutOutputAtomEquiv data wellFormed chosen false atom).val
        let remainderFixedTop : ∀ edge : remainder.incidence.Edge,
            edge ∈ remainder.incidence.fixedEndEdges → remainder.incidence.IsTopEnd edge :=
          terminalFixed_fixedEndsAreTop data wellFormed schedule last hlast allC fixedAreTop
        let freeLaw : Measure (Definition73AllEdgeRealAssociatedVariables d free.incidence) :=
          retainedFixedTopKernel freeSchedule freeWF.linePathWellFormed freePresentations
            epsilon (terminalFreeFixedTop data wellFormed schedule last hlast fixed)
        let boundary : Definition73AllEdgeRealAssociatedVariables d free.incidence →
            FixedTopPhase d remainder.incidence :=
          outputFixedTopFromFreeState data wellFormed chosen false fixedAreTop fixed
        let sectionQ (freeState : Definition73AllEdgeRealAssociatedVariables d free.incidence) :
            Definition73RealAssociatedVariables d remainder.incidence → ℝ≥0∞ :=
          fun remaining => Q (chart.symm
            ((definition73RestrictStarPhase d free.incidence freeState.1, freeState.2), remaining))
        change ENNReal.ofReal (definition73AssociatedEpsilonFactor d free.incidence epsilon) *
          (∫⁻ freeState, terminalPeelingIntegral fuel remainder remainderWF remainderSchedule
            remainderAllC remainderFixedTop remainderPresentations epsilon
            (boundary freeState) (sectionQ freeState) ∂freeLaw) = _
        calc
          _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d free.incidence epsilon) *
              (∫⁻ freeState,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d remainder.incidence epsilon) *
                  (∫⁻ remaining, sectionQ freeState
                    (definition73RestrictStarPhase d remainder.incidence remaining.1, remaining.2)
                    ∂retainedFixedTopKernel remainderSchedule remainderWF.linePathWellFormed
                      remainderPresentations epsilon (boundary freeState)) ∂freeLaw) := by
            apply congrArg (fun value : ℝ≥0∞ =>
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d free.incidence epsilon) * value)
            apply lintegral_congr
            intro freeState
            have hsection : Measurable (sectionQ freeState) :=
              hQ.comp (chart.symm.measurable.comp
                (measurable_prodMk_left (x :=
                  (definition73RestrictStarPhase d free.incidence freeState.1, freeState.2))))
            exact inductionHypothesis remainder remainderWF remainderSchedule remainderAllC
              remainderFixedTop remainderPresentations hepsilon (boundary freeState) hsection
          _ = _ :=
            (lintegral_terminalNormalizedStarIntegral data wellFormed schedule last hlast allC
              fixedAreTop presentations hepsilon fixed hQ).symm
      · rw [terminalPeelingIntegral, dite_eq_right nonempty]

end

end Boltzmann.Molecule.TerminalPeelingIntegral
