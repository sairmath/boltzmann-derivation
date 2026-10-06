module

public import Boltzmann.Estimates.Section14NextCutFreeNativeInput

/-!
# Actual frozen BOTTOM lines remain omitted by the next free step

The first-R fixed BOTTOM has a nonempty true TOP. Its literal port cannot
be selected C, so its owner never lies in the actual next FREE embedding.
Line extension therefore reads the SAME supplied fixed phase pointwise,
including arbitrary native free steps. This supplies the standard native
remainder chart needed by physical14.28/P6.1/Theorem1 source gluing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutFrozenSpectators

open Classical Definition812OrderedCut
open RawIncidence.OvSegment GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalFreeLineEmbedding TerminalOutputComplementTop
open BackwardSpectatorReconstruction
open Section14FirstCutFrozenLines Section14FirstCutAllFixedSource
open Section14FirstCutComplementLines Section14FirstCutComplementVolume

noncomputable section

private theorem frozen_bottom_top_not_free
    (source : MoleculeData) (sourceWf : source.WellFormed)
    (schedule : source.incidence.Definition73AtomLinearization) (last : Fin source.incidence.atomCount)
    (frozen : ∀ edge : Definition73FixedEdge source.incidence,
      source.incidence.IsBottomEnd edge.val → ∀ port : source.incidence.Port,
        source.incidence.atomKind (source.incidence.portAtom port) = .C →
          source.incidence.lineOfEdge (source.incidence.portEdge port) ≠ source.incidence.lineOfEdge edge.val)
    (selectedC : source.incidence.atomKind (schedule.atomAt last) = .C)
    (edge : Definition73FixedEdge source.incidence) (bottom : source.incidence.IsBottomEnd edge.val) :
    ¬ GeneralCutEdgeFree source sourceWf {schedule.atomAt last}
      (generalCutTopEndEmbedding sourceWf.linePathWellFormed sourceWf.parentAcyclic {schedule.atomAt last}
        (sourceWf.linePathWellFormed.lineEnds.topEndOf (source.incidence.lineOfEdge edge.val))).val := by
  let hp := sourceWf.linePathWellFormed
  let oldTop := hp.lineEnds.topEndOf (source.incidence.lineOfEdge edge.val)
  have form := (source.incidence.mem_fixedEndEdges edge.val).mp edge.property
  have bottomNonempty : source.incidence.edgeForm
      (hp.lineEnds.bottomEndOf (source.incidence.lineOfEdge edge.val)).val ≠ .emptyEnd := by
    rw [hp.lineEnds.bottomEndOf_lineOfEdge ⟨edge.val, bottom⟩, form]
    simp
  have topNonempty : source.incidence.edgeForm oldTop.val ≠ .emptyEnd :=
    (hp.exists_traversal_of_bottom_not_emptyEnd _ bottomNonempty).1
  obtain ⟨q, qMember, _qSide⟩ : ∃ q : source.incidence.Port,
      q ∈ source.incidence.portsOfEdge oldTop.val ∧ source.incidence.portSide q = .top := by
    rcases (source.incidence.isTopEnd_iff _).mp oldTop.property with ⟨_, empty | port⟩
    · exact False.elim (topNonempty empty)
    · exact port
  have qEdge := (source.incidence.mem_portsOfEdge _ _).mp qMember
  have qRead := (generalCutRetainedEnd_portEdge_iff hp sourceWf.parentAcyclic {schedule.atomAt last}
    ⟨oldTop.val, ((source.incidence.isTopEnd_iff _).mp oldTop.property).1⟩ q).mpr qEdge
  intro free
  have chosen := free q qRead
  have kind : source.incidence.atomKind (source.incidence.portAtom q) = .C := by
    rw [Finset.mem_singleton.mp chosen]
    exact selectedC
  exact frozen edge bottom q kind (by
    rw [qEdge]
    exact hp.lineEnds.lineOfEdge_topEndOf (source.incidence.lineOfEdge edge.val))

/-- Every actual first-R fixed BOTTOM owner is omitted by the next actual
free line embedding. The ancestor discharges the frozen-port input. -/
theorem next_fixed_bottom_omitted
    (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (selectedC : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C) :
    let source := generalCutOutputData data wf {schedule.atomAt last} false
    let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
    ∀ edge : Definition73FixedEdge source.incidence, source.incidence.IsBottomEnd edge.val →
      source.incidence.lineOfEdge edge.val ∉
        Set.range (terminalFreeLineEmbedding source sourceWf nextSchedule nextLast nextTerminal) := by
  dsimp only
  intro edge bottom
  let source := generalCutOutputData data wf {schedule.atomAt last} false
  let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
  let freeWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} true
  let r := generalCutOutputRealization source sourceWf {nextSchedule.atomAt nextLast} true
  rintro ⟨line, equal⟩
  let retained := r.topEndEquiv.symm (freeWf.linePathWellFormed.lineEnds.topEndOf line)
  have allocated := (generalCutOutput_component_mem_iff source sourceWf {nextSchedule.atomAt nextLast}
    true retained.val.val).mp retained.property
  have read := terminalFreeLineEmbedding_topEnd source sourceWf nextSchedule nextLast nextTerminal line
  change retained.val = _ at read
  rw [read] at allocated
  change terminalFreeLineEmbedding source sourceWf nextSchedule nextLast nextTerminal line =
    source.incidence.lineOfEdge edge.val at equal
  rw [equal] at allocated
  exact frozen_bottom_top_not_free source sourceWf nextSchedule nextLast
    (actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop)
    selectedC edge bottom (of_decide_eq_true allocated)

/-- EACH actual extended native free step keeps the supplied phase on
every frozen source BOTTOM line, before imposing a reverse-source law. -/
theorem next_extended_fixed_bottom_readback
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
    (fixed : Definition73FixedPhaseConfiguration d (generalCutOutputData data wf {schedule.atomAt last} false).incidence)
    (other : OtherPhase data wf schedule last d)
    (small : Definition73LinePhaseConfiguration d
      (generalCutOutputData (generalCutOutputData data wf {schedule.atomAt last} false)
        (generalCutOutputData_wellFormed data wf {schedule.atomAt last} false) {nextSchedule.atomAt nextLast} true).incidence) :
    let source := generalCutOutputData data wf {schedule.atomAt last} false
    let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
    ∀ edge : Definition73FixedEdge source.incidence, source.incidence.IsBottomEnd edge.val →
      lineExtend (terminalFreeLineEmbedding source sourceWf nextSchedule nextLast nextTerminal)
        top small (source.incidence.lineOfEdge edge.val) = fixed edge := by
  dsimp only
  intro edge bottom
  have omitted := next_fixed_bottom_omitted data wf schedule last hlast fixedAreTop
    nextSchedule nextLast nextTerminal selectedC edge bottom
  rw [lineExtend_omitted _ _ _ _ omitted]
  have read := allFixedSplit_apply data wf schedule last hlast fixedAreTop
    ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other))
  rw [MeasurableEquiv.apply_symm_apply] at read
  exact (congrArg (fun pair => pair.1 edge) read).symm

end
end Boltzmann.Molecule.Section14NextCutFrozenSpectators
