module

public import Boltzmann.Estimates.Section14FirstCutCollisionKernel
public import Boltzmann.Estimates.Section14FirstCutOverlapHistory

/-!
# The pending original O inputs in the actual first-cut reverse step

Only fixed-bottom owners of still-pending actual O atoms are pinned.
Principal owners read the original tuple directly. Under this concrete
finite input predicate, the original O clock maps to the SAME actual
remainder O clock, retaining its signed time and all live spectators.
The predicate must still be established and propagated by the physical
backward-prefix source; this local exchange does not assume that source
identity or claim whole14.28.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutOverlapKernel

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment GeneralCutRaw GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFixedLine TerminalFixedLineEmbedding
open Section14FirstCutHistoryCoordinates Section14FirstCutCollisionLive
open Section14FirstCutOverlapHistory BackwardPrefixSuccessor LiveLineJointReversal OverlapClockKernel

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last

variable {d : ℕ}

/-- Only the literal frozen owners of actual O atoms below count are pinned.
No condition is imposed on other fixed inputs or on a phase-volume slice. -/
def PendingOverlapPins
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) : Prop :=
  ∀ index : Fin (Fixed).atomCount, index.val < count →
    (Fixed).atomKind ((fixedSchedule).atomAt index) = .O →
    ∀ line : (Fixed).Line,
      (line = (actualBottomOwnerPair fixedSchedule (fixedP presentations) index).1 ∨
        line = (actualBottomOwnerPair fixedSchedule (fixedP presentations) index).2) →
      ∀ member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges,
        fixed ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩ =
          live (outputOldLine data wf selection false line)

/-- Removing the completed step leaves only the still-pending pins. -/
theorem pending_overlap_pins_mono
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (lower upper : ℕ) (le : lower ≤ upper)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations upper fixed live) :
    PendingOverlapPins data wf schedule last presentations lower fixed live := by
  intro index below kind line owner member
  exact pins index (lt_of_lt_of_le below le) kind line owner member

private theorem inherited_bottom_projection
    (bottom : (Fixed).BottomEnd) (original : data.incidence.BottomEnd)
    (inherited : ((generalCutOutputRealization data wf selection false).bottomEndEquiv.symm bottom).val =
      generalCutBottomEndEmbedding hp ha selection original) :
    outputOldLine data wf selection false ((Fixed).lineOfEdge bottom.val) =
      data.incidence.lineOfEdge original.val := by
  let r := generalCutOutputRealization data wf selection false
  have edgeDecode : (r.edgeEquiv.symm bottom.val).val = (r.bottomEndEquiv.symm bottom).val.val := by
    have mapped := r.bottomEndEquiv_edge (r.bottomEndEquiv.symm bottom)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  rw [outputOldLine_lineOfEdge]
  change (generalCutRaw hp ha selection).lineOfEdge (r.edgeEquiv.symm bottom.val).val = _
  rw [edgeDecode, inherited]
  exact generalCutRaw_untouched_lineOfEdge hp ha selection
    (generalCutEndUntouched hp selection
      ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩)

private theorem live_read_of_pin
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) (line : (Fixed).Line)
    (pin : ∀ member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges,
      fixed ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩ =
        live (outputOldLine data wf selection false line)) :
    firstCutLive data wf schedule last fixed live line =
      live (outputOldLine data wf selection false line) := by
  by_cases member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges
  · simp only [firstCutLive, firstCutBottomReader, dite_eq_left member]
    exact pin member
  · obtain ⟨original, _, inherited⟩ := nonfixed_remainder_bottom_inherited
      data wf schedule last ((fixedPath).lineEnds.bottomEndOf line) member
    let history : Definition73GrowingHistoryPrefix d data.incidence 0 :=
      ((fun bottom => live (data.incidence.lineOfEdge bottom.val)), fun index => Fin.elim0 index)
    have read := first_cut_history_inherited_bottom_readback data wf schedule last 0 fixed history
      ((fixedPath).lineEnds.bottomEndOf line) member original inherited
    change firstCutLive data wf schedule last fixed live line = live (data.incidence.lineOfEdge original.val) at read
    have owner := inherited_bottom_projection data wf schedule last
      ((fixedPath).lineEnds.bottomEndOf line) original inherited
    rw [(fixedPath).lineEnds.lineOfEdge_bottomEndOf] at owner
    exact read.trans (congrArg live owner.symm)

private theorem reverse_overlap_eq_clock {M : RawIncidence}
    (order : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (kind : M.atomKind (order.atomAt index) = .O)
    (epsilon : ℝ) (live : Definition73LinePhaseConfiguration d M) :
    actualReverseLiveKernel order path presentations index epsilon live =
      (overlapClockKernel d (epsilon, actualTopOutputPair order presentations index live)).map
        (fun time => (time, live)) := by
  let owners := actualBottomOwnerPair order presentations index
  have hreader : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      (output.2, Function.update (Function.update live owners.1 output.1.1)
        owners.2 output.1.2)) := by fun_prop
  have hattach : Measurable (fun time : ℝ => ((live owners.1, live owners.2), time)) :=
    measurable_const.prodMk measurable_id
  rw [actualReverseLiveKernel_of_O order path presentations index epsilon kind,
    forwardLiveLineKernel_apply_phaseTime,
    phaseTimeRegularOverlap_eq_map_clock, Measure.map_map hreader hattach]
  change (overlapClockKernel d (epsilon, (live owners.1, live owners.2))).map
      (fun time => (time, Function.update (Function.update live owners.1 (live owners.1))
        owners.2 (live owners.2))) = _
  simp only [Function.update_eq_self]
  rfl

variable (hlast : last.val + 1 = data.incidence.atomCount)

private def originalIndex (index : Fin (Fixed).atomCount) : Fin data.incidence.atomCount :=
  ⟨index.val, by
    have size := terminalFixed_atomCount data wf schedule last hlast
    have bound := index.isLt
    omega⟩

/-- Genuine O reverse kernel exchange uses only the pending literal input
pins. The original radial/flux clock and signed time are unchanged. -/
theorem first_cut_actual_O_reverse_step
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount)
    (overlap : (Fixed).atomKind ((fixedSchedule).atomAt index) = .O)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations (index.val + 1) fixed live) :
    (actualReverseLiveKernel schedule wf.linePathWellFormed presentations
      (originalIndex data wf schedule last hlast index) epsilon live).map
        (fun step => (step.1, firstCutLive data wf schedule last fixed step.2)) =
      actualReverseLiveKernel fixedSchedule fixedPath (fixedP presentations) index epsilon
        (firstCutLive data wf schedule last fixed live) := by
  let atom := (fixedSchedule).atomAt index
  let owners := actualBottomOwnerPair fixedSchedule (fixedP presentations) index
  let oldOwners := actualBottomOwnerPair schedule presentations
    (originalIndex data wf schedule last hlast index)
  have sameOwners :
      (outputOldLine data wf selection false owners.1,
        outputOldLine data wf selection false owners.2) = oldOwners := by
    have actual := outputOldLine_originalPresentation_bottomOwners data wf selection false presentations atom
    dsimp only [atom] at actual
    rw [terminalFixedSchedule_originalAtom data wf schedule last hlast] at actual
    exact actual
  have originalO : data.incidence.atomKind
      (schedule.atomAt (originalIndex data wf schedule last hlast index)) = .O := by
    have kind := generalCutOutput_atomKind data wf selection false atom
    dsimp only [atom] at kind
    rw [terminalFixedSchedule_originalAtom data wf schedule last hlast] at kind
    exact kind.symm.trans overlap
  have firstRead := live_read_of_pin data wf schedule last fixed live owners.1
    (pins index (Nat.lt_succ_self index.val) overlap owners.1 (Or.inl rfl))
  have secondRead := live_read_of_pin data wf schedule last fixed live owners.2
    (pins index (Nat.lt_succ_self index.val) overlap owners.2 (Or.inr rfl))
  have pairRead : actualTopOutputPair fixedSchedule (fixedP presentations) index
      (firstCutLive data wf schedule last fixed live) =
      actualTopOutputPair schedule presentations (originalIndex data wf schedule last hlast index) live := by
    change (firstCutLive data wf schedule last fixed live owners.1,
      firstCutLive data wf schedule last fixed live owners.2) = (live oldOwners.1, live oldOwners.2)
    rw [firstRead, secondRead]
    exact congrArg (fun pair => (live pair.1, live pair.2)) sameOwners
  have hmap : Measurable (fun step : ℝ × Definition73LinePhaseConfiguration d data.incidence =>
      (step.1, firstCutLive data wf schedule last fixed step.2)) :=
    measurable_fst.prodMk (((measurable_firstCutLive (d := d) data wf schedule last).comp
      (measurable_const.prodMk measurable_id)).comp measurable_snd)
  have hattach : Measurable (fun time : ℝ => (time, live)) :=
    measurable_id.prodMk measurable_const
  rw [reverse_overlap_eq_clock schedule wf.linePathWellFormed presentations _ originalO,
    actual_remainder_overlap_eq_clock data wf schedule last presentations index overlap epsilon,
    pairRead, Measure.map_map hmap hattach]
  rfl

end
end Boltzmann.Molecule.Section14FirstCutOverlapKernel
