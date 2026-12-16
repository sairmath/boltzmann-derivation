module

public import Boltzmann.Molecule.Definition818TerminalPeelingIntegral

/-!
# Exhaustion of the actual terminal-peeling remainder

The recursive value stores the actual remaining MoleculeData, its inherited
lawful schedule, and its proved well-formedness. A positive-count step uses
the same last index, literal singleton selection, actual fixed output and
inherited schedule as the existing terminalPeelingIntegral. Zero atoms
stop at the SAME data, retaining every empty edge rather than replacing
the molecule by a numerical empty model.

The count formula is proved from terminalFixed_atomCount at each actual
cut. Thus fuel at least the original atom count exhausts the remaining
atoms. An explicit joint successor equation relates this structural
recursion to the existing integral's actual recursive call; no equality
of integral values is used as an execution certificate.

This is exhaustion for the constructed terminal-peeling sequence only,
not arbitrary selected-set cutting or all of Proposition 8.18. The count
theorem itself needs neither all-C nor a fixed-end orientation hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalPeelingExhaustion

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalCutSchedule
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding TerminalFreeFixedBoundary
open TerminalFixedEndsAreTop TerminalPeelingIntegral
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Actual recursive remainder together with its actual inherited schedule
and WF proof. The subtype records a proved property, not a supplied
transition interface or a replacement numerical atom counter. -/
def terminalPeelingRemainder (fuel : ℕ)
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) :
    Σ remainder : MoleculeData,
      {_schedule : remainder.incidence.Definition73AtomLinearization // remainder.WellFormed} :=
  match fuel with
  | 0 => ⟨data, ⟨schedule, wellFormed⟩⟩
  | fuel + 1 =>
      if nonempty : 0 < data.incidence.atomCount then
        let last : Fin data.incidence.atomCount :=
          ⟨data.incidence.atomCount - 1, by omega⟩
        terminalPeelingRemainder fuel
          (generalCutOutputData data wellFormed {schedule.atomAt last} false)
          (generalCutOutputData_wellFormed data wellFormed {schedule.atomAt last} false)
          (terminalOutputSchedule data wellFormed schedule last false)
      else ⟨data, ⟨schedule, wellFormed⟩⟩

/-- The positive-count transition is the literal next fixed-output data
with its proved WF and the original-rank inherited schedule. -/
theorem terminalPeelingRemainder_succ (fuel : ℕ)
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (nonempty : 0 < data.incidence.atomCount) :
    let last : Fin data.incidence.atomCount :=
      ⟨data.incidence.atomCount - 1, by omega⟩
    terminalPeelingRemainder (fuel + 1) data wellFormed schedule =
      terminalPeelingRemainder fuel
        (generalCutOutputData data wellFormed {schedule.atomAt last} false)
        (generalCutOutputData_wellFormed data wellFormed {schedule.atomAt last} false)
        (terminalOutputSchedule data wellFormed schedule last false) := by
  rw [terminalPeelingRemainder, dite_eq_left nonempty]

/-- Empty input preserves its entire actual data and schedule for every
fuel, including all empty lines; only cutting has stopped. -/
theorem terminalPeelingRemainder_of_empty (fuel : ℕ)
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (empty : data.incidence.atomCount = 0) :
    terminalPeelingRemainder fuel data wellFormed schedule = ⟨data, ⟨schedule, wellFormed⟩⟩ := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      have notNonempty : ¬ 0 < data.incidence.atomCount := by omega
      rw [terminalPeelingRemainder, dite_eq_right notNonempty]

/-- Exact atom count of the constructed actual remainder, proved using
the genuine finite carrier of every next fixed output. -/
theorem terminalPeelingRemainder_atomCount (fuel : ℕ) :
    ∀ (data : MoleculeData) (wellFormed : data.WellFormed)
      (schedule : data.incidence.Definition73AtomLinearization),
      (terminalPeelingRemainder fuel data wellFormed schedule).1.incidence.atomCount =
        data.incidence.atomCount - fuel := by
  induction fuel with
  | zero =>
      intro data wellFormed schedule
      rfl
  | succ fuel inductionHypothesis =>
      intro data wellFormed schedule
      by_cases nonempty : 0 < data.incidence.atomCount
      · rw [terminalPeelingRemainder, dite_eq_left nonempty]
        let last : Fin data.incidence.atomCount :=
          ⟨data.incidence.atomCount - 1, by omega⟩
        have hlast : last.val + 1 = data.incidence.atomCount := by
          dsimp only [last]
          omega
        change (terminalPeelingRemainder fuel
          (generalCutOutputData data wellFormed {schedule.atomAt last} false)
          (generalCutOutputData_wellFormed data wellFormed {schedule.atomAt last} false)
          (terminalOutputSchedule data wellFormed schedule last false)).1.incidence.atomCount = _
        rw [inductionHypothesis, terminalFixed_atomCount data wellFormed schedule last hlast]
        dsimp only [last]
        omega
      · rw [terminalPeelingRemainder, dite_eq_right nonempty]
        change data.incidence.atomCount = data.incidence.atomCount - (fuel + 1)
        omega

/-- Fuel at least the original atom count leaves no atom in the actual
recursive remainder. No claim that its edge carrier is empty is made. -/
theorem terminalPeelingRemainder_exhausted (fuel : ℕ)
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (enough : data.incidence.atomCount ≤ fuel) :
    (terminalPeelingRemainder fuel data wellFormed schedule).1.incidence.atomCount = 0 := by
  rw [terminalPeelingRemainder_atomCount]
  exact Nat.sub_eq_zero_of_le enough

/-- Both recursions take the SAME actual next data, WF and schedule.
The integral retains its own free law, boundary and complete inverse-chart
test; this equation is proved by unfolding the existing recursion itself,
not by invoking its equality with the original integral. -/
theorem terminalPeelingIntegral_remainder_transition {d : ℕ} (fuel : ℕ)
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (nonempty : 0 < data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) :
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
    let remainderSchedule := terminalOutputSchedule data wellFormed schedule last false
    let remainderAllC : ∀ atom : remainder.incidence.Atom,
        remainder.incidence.atomKind atom = .C := by
      intro atom
      rw [generalCutOutput_atomKind]
      exact allC (generalCutOutputAtomEquiv data wellFormed chosen false atom).val
    let remainderFixedTop : ∀ edge : remainder.incidence.Edge,
        edge ∈ remainder.incidence.fixedEndEdges → remainder.incidence.IsTopEnd edge :=
      terminalFixed_fixedEndsAreTop data wellFormed schedule last hlast allC fixedAreTop
    terminalPeelingRemainder (fuel + 1) data wellFormed schedule =
        terminalPeelingRemainder fuel remainder remainderWF remainderSchedule ∧
      terminalPeelingIntegral (fuel + 1) data wellFormed schedule allC fixedAreTop
          presentations epsilon fixed Q =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d free.incidence epsilon) *
          (∫⁻ freeState,
            terminalPeelingIntegral fuel remainder remainderWF remainderSchedule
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
              (terminalFreeFixedTop data wellFormed schedule last hlast fixed)) := by
  dsimp only
  constructor
  · rw [terminalPeelingRemainder, dite_eq_left nonempty]
  · rw [terminalPeelingIntegral, dite_eq_left nonempty]

end

end Boltzmann.Molecule.TerminalPeelingExhaustion
