module

public import Boltzmann.Estimates.Section14FirstCutInitialPins
public import Boltzmann.Estimates.Section14FirstCutPendingCUpdate

/-!
# First-cut seed, actual ordered output and pending-step source invariant

The original deterministic backward seed maps to the actual remainder
seed. Each visited ordered pair is the same original pair under pending
pins. The original actual reverse step almost surely retains the lower
pending pins, proved from EVERY C draw and the unchanged O live tuple.
These feed the SAME full-history backward-prefix source induction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutStepInvariant

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment GeneralCutRaw GeneralCutInheritedEnds
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFixedLine TerminalFixedLineEmbedding
open Section14FirstCutHistoryCoordinates Section14FirstCutCollisionLive Section14FirstCutFrozenLines
open Section14FirstCutOverlapKernel Section14FirstCutPendingCUpdate
open BackwardPrefixBase BackwardPrefixSuccessor LiveLineJointReversal OverlapClockKernel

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

private theorem backwardZeroHistory_bottom {M : RawIncidence}
    (path : M.LinePathWellFormed) (live : Definition73LinePhaseConfiguration d M)
    (bottom : M.BottomEnd) :
    (backwardZeroHistory path live).1 bottom = live (M.lineOfEdge bottom.val) := by
  have evaluate := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : M.Line => PhasePoint d) path.lineEnds.lineEquivBottomEnd.symm
    ((definition73BottomEndToLinePhaseMeasurableEquiv path.lineEnds d).symm live) bottom
  change definition73BottomEndToLinePhaseMeasurableEquiv path.lineEnds d
    ((definition73BottomEndToLinePhaseMeasurableEquiv path.lineEnds d).symm live)
    (M.lineOfEdge bottom.val) = (backwardZeroHistory path live).1 bottom at evaluate
  rw [MeasurableEquiv.apply_symm_apply] at evaluate
  exact evaluate.symm

/-- The actual deterministic backward seed commutes with the SAME phi
reader; empty lines and the empty original output tuple are retained. -/
theorem first_cut_zero_history
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence) :
    firstCutHistory data wf schedule last 0 (fixed, backwardZeroHistory hp live) =
      backwardZeroHistory fixedPath (firstCutLive data wf schedule last fixed live) := by
  apply Prod.ext
  · funext bottom
    have originalBottom : (backwardZeroHistory hp live).1 =
        (fun edge : data.incidence.BottomEnd => live (data.incidence.lineOfEdge edge.val)) :=
      funext (backwardZeroHistory_bottom hp live)
    change firstCutBottomReader data wf schedule last fixed (backwardZeroHistory hp live).1 bottom = _
    rw [originalBottom, backwardZeroHistory_bottom]
    change _ = firstCutBottomReader data wf schedule last fixed
      (fun edge : data.incidence.BottomEnd => live (data.incidence.lineOfEdge edge.val))
      ((fixedPath).lineEnds.bottomEndOf ((Fixed).lineOfEdge bottom.val))
    rw [(fixedPath).lineEnds.bottomEndOf_lineOfEdge]
  · funext index
    exact Fin.elim0 index

variable (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)

private def originalIndex (index : Fin (Fixed).atomCount) : Fin data.incidence.atomCount :=
  ⟨index.val, by
    have size := terminalFixed_atomCount data wf schedule last hlast
    have bound := index.isLt
    omega⟩

include fixedAreTop

omit fixedAreTop in
/-- The full original ordered pair is retained at the same numerical
visited index, for either actual atom kind, under the pending input pins. -/
theorem first_cut_actual_pair_readback_of_inherited
    (inheritedFrozen : ∀ original : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd original.val → ∀ originalPort : data.incidence.Port,
      data.incidence.atomKind (data.incidence.portAtom originalPort) = .C →
      data.incidence.lineOfEdge (data.incidence.portEdge originalPort) ≠
        data.incidence.lineOfEdge original.val)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations (index.val + 1) fixed live) :
    actualTopOutputPair fixedSchedule (fixedP presentations) index
      (firstCutLive data wf schedule last fixed live) =
      actualTopOutputPair schedule presentations (originalIndex data wf schedule last hlast index) live := by
  let atom := (fixedSchedule).atomAt index
  let owners := actualBottomOwnerPair fixedSchedule (fixedP presentations) index
  let p := fixedP presentations atom
  have fixedPin (line : (Fixed).Line)
      (owner : line = owners.1 ∨ line = owners.2)
      (member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges) :
      fixed ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩ =
        live (outputOldLine data wf selection false line) := by
    cases kind : (Fixed).atomKind atom with
    | O => exact pins index (Nat.lt_succ_self _) kind line owner member
    | C =>
      have excludes (port : (Fixed).Port) (mem : port ∈ (Fixed).bottomPortsAt atom)
          (owner : (Fixed).lineOfEdge ((Fixed).portEdge port) = line) : False := by
        have collision : (Fixed).atomKind ((Fixed).portAtom port) = .C :=
          (congrArg (Fixed).atomKind (((Fixed).mem_bottomPortsAt _ _).mp mem).1).trans kind
        exact actual_collision_port_avoids_fixed_bottom_of_inherited data wf schedule last hlast inheritedFrozen
          ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩
          ((fixedPath).lineEnds.bottomEndOf line).property port collision
          (owner.trans ((fixedPath).lineEnds.lineOfEdge_bottomEndOf line).symm)
      rcases owner with first | second
      · exact False.elim (excludes p.bottomFirst p.bottomFirst_mem first.symm)
      · exact False.elim (excludes p.bottomSecond p.bottomSecond_mem second.symm)
  have firstRead := live_read_of_pin data wf schedule last fixed live owners.1
    (fixedPin owners.1 (Or.inl rfl))
  have secondRead := live_read_of_pin data wf schedule last fixed live owners.2
    (fixedPin owners.2 (Or.inr rfl))
  have sameOwners := outputOldLine_originalPresentation_bottomOwners data wf selection false presentations atom
  dsimp only [atom] at sameOwners
  rw [terminalFixedSchedule_originalAtom data wf schedule last hlast] at sameOwners
  change (firstCutLive data wf schedule last fixed live owners.1,
    firstCutLive data wf schedule last fixed live owners.2) = _
  rw [firstRead, secondRead]
  exact congrArg (fun pair => (live pair.1, live pair.2)) sameOwners

/-- The full original ordered pair is retained at the same numerical
visited index, for either actual atom kind, under the pending input pins. -/
theorem first_cut_actual_pair_readback
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations (index.val + 1) fixed live) :
    actualTopOutputPair fixedSchedule (fixedP presentations) index
      (firstCutLive data wf schedule last fixed live) =
      actualTopOutputPair schedule presentations (originalIndex data wf schedule last hlast index) live := by
  apply first_cut_actual_pair_readback_of_inherited data wf schedule last hlast
    _ presentations index fixed live pins
  intro original originalBottom _originalPort _collision
  have originalTop := fixedAreTop original.val original.property
  exact False.elim (data.incidence.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
    wf.linePathWellFormed.nonemptyEndArity
    (by rw [(data.incidence.mem_fixedEndEdges _).mp original.property]; simp)
    ⟨originalBottom, originalTop⟩)

omit fixedAreTop in
private theorem measurableSet_step_pending_pins
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (fixed : Definition73FixedPhaseConfiguration d (Fixed)) :
    MeasurableSet {step : ℝ × Definition73LinePhaseConfiguration d data.incidence |
      PendingOverlapPins data wf schedule last presentations count fixed step.2} := by
  simp only [PendingOverlapPins, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro index
  apply MeasurableSet.iInter
  intro below
  apply MeasurableSet.iInter
  intro kind
  apply MeasurableSet.iInter
  intro line
  apply MeasurableSet.iInter
  intro owner
  apply MeasurableSet.iInter
  intro member
  exact measurableSet_eq_fun measurable_const
    ((measurable_pi_apply (outputOldLine data wf selection false line)).comp measurable_snd)

include selectedC

omit fixedAreTop in
/-- The genuine original reverse step preserves the lower pending pins
almost surely, from EVERY C draw and pointwise unchanged O phases. -/
theorem ae_first_cut_step_pending_pins_of_inherited
    (inheritedFrozen : ∀ original : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd original.val → ∀ originalPort : data.incidence.Port,
      data.incidence.atomKind (data.incidence.portAtom originalPort) = .C →
      data.incidence.lineOfEdge (data.incidence.portEdge originalPort) ≠
        data.incidence.lineOfEdge original.val)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations (index.val + 1) fixed live) :
    ∀ᵐ step ∂actualReverseLiveKernel schedule hp presentations
      (originalIndex data wf schedule last hlast index) epsilon live,
      PendingOverlapPins data wf schedule last presentations index.val fixed step.2 := by
  have kindEq := generalCutOutput_atomKind data wf selection false ((fixedSchedule).atomAt index)
  rw [terminalFixedSchedule_originalAtom data wf schedule last hlast] at kindEq
  change (Fixed).atomKind ((fixedSchedule).atomAt index) =
    data.incidence.atomKind (schedule.atomAt (originalIndex data wf schedule last hlast index)) at kindEq
  have hset := measurableSet_step_pending_pins data wf schedule last presentations index.val fixed
  cases kind : (Fixed).atomKind ((fixedSchedule).atomAt index) with
  | C =>
    let owners := actualBottomOwnerPair schedule presentations (originalIndex data wf schedule last hlast index)
    have hreader : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      (output.1, Function.update (Function.update live owners.1 output.2.1) owners.2 output.2.2)) := by fun_prop
    rw [actualReverseLiveKernel_of_C schedule hp presentations
      (originalIndex data wf schedule last hlast index) epsilon (kindEq.symm.trans kind),
      reverseCollisionLiveLineKernel_apply]
    apply (ae_map_iff hreader.aemeasurable hset).mpr
    exact Filter.Eventually.of_forall fun output =>
      first_cut_pending_pins_C_two_update_of_inherited data wf schedule last hlast selectedC inheritedFrozen
        presentations index kind fixed live pins output.2.1 output.2.2
  | O =>
    rw [reverse_overlap_eq_clock schedule hp presentations
      (originalIndex data wf schedule last hlast index) (kindEq.symm.trans kind) epsilon live]
    have hreader : Measurable (fun time : ℝ => (time, live)) := measurable_id.prodMk measurable_const
    apply (ae_map_iff hreader.aemeasurable hset).mpr
    exact Filter.Eventually.of_forall fun _ => pending_overlap_pins_mono data wf schedule last presentations
      index.val (index.val + 1) (Nat.le_succ _) fixed live pins

/-- The genuine original reverse step preserves the lower pending pins
almost surely, from EVERY C draw and pointwise unchanged O phases. -/
theorem ae_first_cut_step_pending_pins
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations (index.val + 1) fixed live) :
    ∀ᵐ step ∂actualReverseLiveKernel schedule hp presentations
      (originalIndex data wf schedule last hlast index) epsilon live,
      PendingOverlapPins data wf schedule last presentations index.val fixed step.2 := by
  apply ae_first_cut_step_pending_pins_of_inherited data wf schedule last hlast selectedC
    _ presentations index epsilon fixed live pins
  intro original originalBottom _originalPort _collision
  have originalTop := fixedAreTop original.val original.property
  exact False.elim (data.incidence.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
    wf.linePathWellFormed.nonemptyEndArity
    (by rw [(data.incidence.mem_fixedEndEdges _).mp original.property]; simp)
    ⟨originalBottom, originalTop⟩)

end
end Boltzmann.Molecule.Section14FirstCutStepInvariant
