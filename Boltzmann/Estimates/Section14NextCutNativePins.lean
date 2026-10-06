module

public import Boltzmann.Estimates.Section14NextCutFrozenSpectators
public import Boltzmann.Estimates.Section14NextCutInitialPins

/-!
# Pointwise standard BOTTOM pins at the actual next native input

Every inherited BOTTOM consumes its literal source fixed phase, kept by
1242's actual omitted-line extension. New internal copies consume the
same actual free anchor. The exhaustive actual classification proves ALL
next standard BOTTOM pins for EACH native free step, before a source law.
This initializes the physical14.28/P6.1/Theorem1 OWN native remainder chart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutNativePins

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment GeneralCutRaw GeneralCutFixedData GeneralCutInheritedEnds
open TerminalFixedLine TerminalFreeLineEmbedding BackwardSpectatorReconstruction
open Section14FirstCutInitialPins Section14FirstCutInternalBottom Section14FirstCutAllFixedSource
open Section14FirstCutComplementLines Section14FirstCutComplementVolume
open Section14NextCutFrozenSpectators

noncomputable section

private theorem inherited_fixed_named
    (source : MoleculeData) (sourceWf : source.WellFormed)
    (selection : Finset source.incidence.Atom)
    (edge : Definition73FixedEdge (generalCutOutputData source sourceWf selection false).incidence)
    (original : Definition73FixedEdge source.incidence)
    (tag : generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection
      (generalCutOutputFixedEdge source sourceWf selection false edge) = Sum.inl original) :
    generalCutOutputFixedEdge source sourceWf selection false edge =
      (generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection).symm
        (Sum.inl original) := by
  have read := congrArg
    (generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection).symm tag
  rw [Equiv.symm_apply_apply] at read
  exact read

private theorem inherited_bottom_owner
    (source : MoleculeData) (sourceWf : source.WellFormed)
    (selection : Finset source.incidence.Atom)
    (edge : Definition73FixedEdge (generalCutOutputData source sourceWf selection false).incidence)
    (bottom : (generalCutOutputData source sourceWf selection false).incidence.IsBottomEnd edge.val)
    (original : Definition73FixedEdge source.incidence)
    (tag : generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection
      (generalCutOutputFixedEdge source sourceWf selection false edge) = Sum.inl original) :
    source.incidence.IsBottomEnd original.val ∧
      outputOldLine source sourceWf selection false
        ((generalCutOutputData source sourceWf selection false).incidence.lineOfEdge edge.val) =
        source.incidence.lineOfEdge original.val := by
  let r := generalCutOutputRealization source sourceWf selection false
  let oldBottom := r.bottomEndEquiv.symm ⟨edge.val, bottom⟩
  have mapped := r.bottomEndEquiv_edge oldBottom
  rw [Equiv.apply_symm_apply] at mapped
  have decoded : oldBottom.val.val = (r.edgeEquiv.symm edge.val).val := by
    have read := congrArg (fun e => (r.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using read.symm
  have wholeBottom : (generalCutData source sourceWf selection).incidence.IsBottomEnd
      (generalCutOutputFixedEdge source sourceWf selection false edge).val := by
    change (generalCutData source sourceWf selection).incidence.IsBottomEnd
      (r.edgeEquiv.symm edge.val).val
    exact decoded ▸ oldBottom.val.property
  have named := inherited_fixed_named source sourceWf selection edge original tag
  have literal := (congrArg Subtype.val named).trans
    (generalCutFixedEdgeEquiv_symm_original_val
      sourceWf.linePathWellFormed sourceWf.parentAcyclic selection original)
  let originalEnd : ↥source.incidence.endEdges := ⟨original.val,
    (source.incidence.mem_endEdges _).mpr
      (Or.inr (Or.inl ((source.incidence.mem_fixedEndEdges _).mp original.property)))⟩
  have retained : (generalCutOutputFixedEdge source sourceWf selection false edge).val =
      generalCutRetainedEnd sourceWf.linePathWellFormed sourceWf.parentAcyclic selection originalEnd := by
    rw [literal]
    rfl
  have originalBottom : source.incidence.IsBottomEnd original.val := by
    rw [retained] at wholeBottom
    exact (generalCutRetainedEnd_isEndOnSide_iff sourceWf.linePathWellFormed sourceWf.parentAcyclic
      selection originalEnd .bottom).mp wholeBottom
  refine ⟨originalBottom, ?_⟩
  rw [outputOldLine_lineOfEdge]
  change (generalCutRaw sourceWf.linePathWellFormed sourceWf.parentAcyclic selection).lineOfEdge
    (r.edgeEquiv.symm edge.val).val = _
  change (r.edgeEquiv.symm edge.val).val = _ at literal
  rw [literal]
  exact generalCutRaw_untouched_lineOfEdge sourceWf.linePathWellFormed sourceWf.parentAcyclic selection
    (originalFixedUntouched sourceWf.linePathWellFormed selection original)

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

/-- EACH actual extended native step pins every literal target BOTTOM
with its standard copied phase, with inherited and internal cases exhausted. -/
theorem next_cut_native_standard_bottom_pin
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (selectedC : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C)
    (presentations : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomBranchPresentationFamily)
    (fixed : Definition73FixedPhaseConfiguration d (generalCutOutputData data wf {schedule.atomAt last} false).incidence)
    (other : OtherPhase data wf schedule last d)
    (small : Definition73LinePhaseConfiguration d
      (generalCutOutputData (generalCutOutputData data wf {schedule.atomAt last} false)
        (generalCutOutputData_wellFormed data wf {schedule.atomAt last} false) {nextSchedule.atomAt nextLast} true).incidence)
    (clock : ℝ) :
    let source := generalCutOutputData data wf {schedule.atomAt last} false
    let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
    let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
    let step : ℝ × Definition73LinePhaseConfiguration d source.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding source sourceWf nextSchedule nextLast nextTerminal) top small)
    ∀ edge : Definition73FixedEdge target.incidence, target.incidence.IsBottomEnd edge.val →
      firstCutStandardFixed source sourceWf nextSchedule nextLast nextTerminal presentations fixed top step edge =
        step.2 (outputOldLine source sourceWf {nextSchedule.atomAt nextLast} false
          (target.incidence.lineOfEdge edge.val)) := by
  dsimp only
  intro edge bottom
  let source := generalCutOutputData data wf {schedule.atomAt last} false
  let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
  let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
  let step : ℝ × Definition73LinePhaseConfiguration d source.incidence :=
    (clock, lineExtend (terminalFreeLineEmbedding source sourceWf nextSchedule nextLast nextTerminal) top small)
  refine fixed_bottom_pin_of_inherited source sourceWf nextSchedule nextLast nextTerminal presentations
    fixed top step ?_ edge bottom
  intro inheritedEdge inheritedBottom original tag
  have owner := inherited_bottom_owner source sourceWf {nextSchedule.atomAt nextLast}
    inheritedEdge inheritedBottom original tag
  have named := inherited_fixed_named source sourceWf {nextSchedule.atomAt nextLast} inheritedEdge original tag
  change generalCutFixedPhaseFromFree source sourceWf {nextSchedule.atomAt nextLast} d fixed _
    (generalCutOutputFixedEdge source sourceWf {nextSchedule.atomAt nextLast} false inheritedEdge) = _
  rw [named, generalCutFixedPhaseFromFree_original, owner.2]
  exact (next_extended_fixed_bottom_readback data wf schedule last hlast fixedAreTop nextSchedule nextLast
    nextTerminal selectedC fixed other small original owner.1).symm

end
end Boltzmann.Molecule.Section14NextCutNativePins
