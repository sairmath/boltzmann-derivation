module

public import Boltzmann.Estimates.Section14NextCutInheritedPins

/-!
# Complete standard pending pins for the next actual remainder cut

The SAME selected-C source initializes every true fixed-bottom line of
the next remainder. Inherited bottoms consume the source pin from1227;
internal new copies consume the actual same-class free anchor. The exact
terminal-cut classification exhausts these two cases. All pending O
ranges therefore start from the SAME copied tuple and selected-step live
state, without requiring the first remainder's original fixed ends to be
TOP. This is the necessary initial input for the continued physical14.28
backward-prefix exchange.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutInitialPins

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment GeneralCutFixedData
open TerminalFixedLine Section14FirstCutInitialPins Section14FirstCutInternalBottom
open Section14FirstCutAllFixedSource Section14FirstCutOverlapKernel
open Section14NextCutInheritedPins BackwardPrefixSuccessor
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem fixed_bottom_pin_of_inherited
    {d : ℕ} (source : MoleculeData) (sourceWf : source.WellFormed)
    (schedule : source.incidence.Definition73AtomLinearization) (last : Fin source.incidence.atomCount)
    (terminal : last.val + 1 = source.incidence.atomCount)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (fixed : Definition73FixedPhaseConfiguration d source.incidence)
    (top : Definition73LinePhaseConfiguration d source.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d source.incidence)
    (inherited : ∀ edge : Definition73FixedEdge
        (generalCutOutputData source sourceWf {schedule.atomAt last} false).incidence,
      (generalCutOutputData source sourceWf {schedule.atomAt last} false).incidence.IsBottomEnd edge.val →
      ∀ original : Definition73FixedEdge source.incidence,
      generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic {schedule.atomAt last}
        (generalCutOutputFixedEdge source sourceWf {schedule.atomAt last} false edge) = Sum.inl original →
      firstCutStandardFixed source sourceWf schedule last terminal presentations fixed top step edge =
        step.2 (outputOldLine source sourceWf {schedule.atomAt last} false
          ((generalCutOutputData source sourceWf {schedule.atomAt last} false).incidence.lineOfEdge edge.val)))
    (edge : Definition73FixedEdge (generalCutOutputData source sourceWf {schedule.atomAt last} false).incidence)
    (bottom : (generalCutOutputData source sourceWf {schedule.atomAt last} false).incidence.IsBottomEnd edge.val) :
    firstCutStandardFixed source sourceWf schedule last terminal presentations fixed top step edge =
      step.2 (outputOldLine source sourceWf {schedule.atomAt last} false
        ((generalCutOutputData source sourceWf {schedule.atomAt last} false).incidence.lineOfEdge edge.val)) := by
  let r := generalCutOutputRealization source sourceWf {schedule.atomAt last} false
  let oldBottom := r.bottomEndEquiv.symm ⟨edge.val, bottom⟩
  have mapped := r.bottomEndEquiv_edge oldBottom
  rw [Equiv.apply_symm_apply] at mapped
  have decoded : oldBottom.val.val = (r.edgeEquiv.symm edge.val).val := by
    have read := congrArg (fun e => (r.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using read.symm
  have wholeBottom : (generalCutData source sourceWf {schedule.atomAt last}).incidence.IsBottomEnd
      (generalCutOutputFixedEdge source sourceWf {schedule.atomAt last} false edge).val := by
    change (generalCutData source sourceWf {schedule.atomAt last}).incidence.IsBottomEnd
      (r.edgeEquiv.symm edge.val).val
    exact decoded ▸ oldBottom.val.property
  rcases first_cut_fixed_bottom_inherited_or_internal source sourceWf schedule last terminal
      (generalCutOutputFixedEdge source sourceWf {schedule.atomAt last} false edge) wholeBottom with
    original | internal
  · obtain ⟨originalEdge, _originalBottom, tag⟩ := original
    exact inherited edge bottom originalEdge tag
  · obtain ⟨entry, copyRead⟩ := internal
    exact first_cut_standard_internal_bottom_pin source sourceWf schedule last terminal
      presentations fixed top step edge entry copyRead

/-- ALL pending ranges of the actual next cut are initialized almost
surely under the SAME selected-C reverse source at EACH supplied concrete
first-R native input. Neither branch is a caller pin premise. -/
theorem ae_next_cut_standard_pending_pins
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
    (selectedC : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C)
    (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d
      (generalCutOutputData data wf {schedule.atomAt last} false).incidence)
    (other : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d) :
    let source := generalCutOutputData data wf {schedule.atomAt last} false
    let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
    ∀ᵐ step ∂actualReverseLiveKernel nextSchedule sourceWf.linePathWellFormed presentations nextLast epsilon top,
      ∀ count : ℕ, PendingOverlapPins source sourceWf nextSchedule nextLast presentations count
        (firstCutStandardFixed source sourceWf nextSchedule nextLast nextTerminal presentations fixed top step)
        step.2 := by
  dsimp only
  filter_upwards [ae_next_cut_inherited_fixed_bottom_pin data wf schedule last hlast fixedAreTop
    nextSchedule nextLast nextTerminal presentations selectedC epsilon fixed other] with step inherited
  intro count index _below _kind line _owner member
  let source := generalCutOutputData data wf {schedule.atomAt last} false
  let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
  let ends := (generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false).lineEndWellFormed
  have pin := fixed_bottom_pin_of_inherited source sourceWf nextSchedule nextLast nextTerminal
    presentations fixed _ step inherited ⟨(ends.bottomEndOf line).val, member⟩
      (ends.bottomEndOf line).property
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using pin

end
end Boltzmann.Molecule.Section14NextCutInitialPins
