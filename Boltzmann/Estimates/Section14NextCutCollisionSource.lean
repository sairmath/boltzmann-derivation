module

public import Boltzmann.Estimates.Section14FirstCutCollisionKernel

/-!
# The next actual first-remainder C reverse-source exchange

The source is the concrete first ALL-fixed remainder. Its inherited fixed
bottoms are the pure-O fragments proved in1215, so their C-port avoidance
is derived from the original actual cut. The next terminal-singleton cut
retains both inherited frozen fragments and new internal-O copies. Its
live reader commutes with EVERY actual C update, hence with the SAME
genuine reverse-contact draw and signed clock. This supplies the C-letter
exchange for the continued physical14.28 backward-prefix source; full
pending propagation and prefix assembly remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutCollisionSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding
open Section14FirstCutFrozenLines Section14FirstCutCollisionLive Section14FirstCutCollisionKernel
open BackwardPrefixSuccessor
open scoped ENNReal ProbabilityTheory

noncomputable section

private def prefixOriginalIndex
    (source : MoleculeData) (sourceWf : source.WellFormed)
    (schedule : source.incidence.Definition73AtomLinearization) (last : Fin source.incidence.atomCount)
    (terminal : last.val + 1 = source.incidence.atomCount)
    (index : Fin (generalCutOutputData source sourceWf {schedule.atomAt last} false).incidence.atomCount) :
    Fin source.incidence.atomCount :=
  ⟨index.val, by
    have size := terminalFixed_atomCount source sourceWf schedule last terminal
    have bound := index.isLt
    omega⟩

/-- The concrete first remainder's own inherited geometry discharges the
next C-step exchange. No caller source-law or frozen-line premise remains. -/
theorem next_cut_actual_C_reverse_step
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 =
      (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (presentations : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    let source := generalCutOutputData data wf {schedule.atomAt last} false
    let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
    let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
    let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
    let targetSchedule := terminalOutputSchedule source sourceWf nextSchedule nextLast false
    let targetP := terminalFixedPresentations source sourceWf nextSchedule nextLast presentations
    ∀ index : Fin target.incidence.atomCount,
      target.incidence.atomKind (targetSchedule.atomAt index) = .C →
    ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
    ∀ live : Definition73LinePhaseConfiguration d source.incidence,
    (actualReverseLiveKernel nextSchedule sourceWf.linePathWellFormed presentations
      (prefixOriginalIndex source sourceWf nextSchedule nextLast nextTerminal index) epsilon live).map
        (fun step => (step.1, firstCutLive source sourceWf nextSchedule nextLast fixed step.2)) =
      actualReverseLiveKernel targetSchedule targetWf.linePathWellFormed targetP index epsilon
        (firstCutLive source sourceWf nextSchedule nextLast fixed live) := by
  dsimp only
  intro index collision fixed live
  exact first_cut_actual_C_reverse_step_of_inherited
    (generalCutOutputData data wf {schedule.atomAt last} false)
    (generalCutOutputData_wellFormed data wf {schedule.atomAt last} false)
    nextSchedule nextLast nextTerminal
    (actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop)
    presentations index collision epsilon fixed live

end
end Boltzmann.Molecule.Section14NextCutCollisionSource
