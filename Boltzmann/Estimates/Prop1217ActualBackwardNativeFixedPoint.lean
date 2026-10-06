module

public import Boltzmann.Molecule.Definition73BackwardPrefixContactSupport

/-!
# Exact native backward mass at a genuine original contact history

The independently constructed backward kernel reconstructs each genuine
contact history from its literal live boundary with unit Dirac mass. The
C step uses the actual reversed collision, including both velocities and
the signed time; O keeps the original signed time. Finite recursion keeps
all previous outputs and all spectator lines, including empty lines.

This pointwise equality can be used on correlated ancestor boundaries.
It is stronger than support or an ambient almost-everywhere identity, but
does not identify the marginal of a general mixed-fixed cut with volume.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open CollisionJointReversal LiveLineJointReversal
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint
open BackwardPrefixReadback BackwardPrefixContactSupport RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem reverse_contact_dirac {epsilon time : ℝ} (he : 0 < epsilon)
    (incoming : PhasePoint d × PhasePoint d)
    (strict : time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
    (radius : ‖incoming.1.1 - incoming.2.1 +
      time • (incoming.1.2 - incoming.2.2)‖ = epsilon) :
    reverseContactKernel d epsilon (definition73SerialOutput .C epsilon (time, incoming)) =
      Measure.dirac (time, incoming) := by
  have reversed := definition73SerialOutput_collision_timeReversal he incoming strict radius
  change -time ∈ definition73IncomingTimes
      ((reversePair (definition73SerialOutput .C epsilon (time, incoming))).1.1 -
        (reversePair (definition73SerialOutput .C epsilon (time, incoming))).2.1)
      ((reversePair (definition73SerialOutput .C epsilon (time, incoming))).1.2 -
        (reversePair (definition73SerialOutput .C epsilon (time, incoming))).2.2) ∧ _ at reversed
  rw [reverseContactKernel_apply, definition73RegularContactKernel_eq_dirac .C _
    reversed.1 reversed.2.1, Measure.map_dirac' measurable_reverseOutput]
  change Measure.dirac (-(-time), reversePair
    (definition73SerialOutput .C epsilon
      (-time, reversePair (definition73SerialOutput .C epsilon (time, incoming))))) = _
  have inverse : definition73SerialOutput .C epsilon
      (-time, reversePair (definition73SerialOutput .C epsilon (time, incoming))) =
        reversePair incoming := reversed.2.2
  rw [inverse]
  simp only [reversePair, neg_neg, Prod.mk.eta]

private theorem restore_live (first second : M.Line)
    (live : Definition73LinePhaseConfiguration d M) (pair : PhasePoint d × PhasePoint d) :
    Function.update (Function.update
      (Function.update (Function.update live first pair.1) second pair.2)
      first (live first)) second (live second) = live := by
  funext line
  by_cases hs : line = second
  · subst line
    simp
  · by_cases hf : line = first
    · subst line
      simp [hs]
    · simp [hs, hf]

private theorem overlap_live_dirac (first second : M.Line) (distinct : first ≠ second)
    (live : Definition73LinePhaseConfiguration d M) (epsilon time : ℝ)
    (strict : time ∈ definition73IncomingTimes
      ((live first).1 - (live second).1) ((live first).2 - (live second).2))
    (radius : ‖(live first).1 - (live second).1 +
      time • ((live first).2 - (live second).2)‖ = epsilon) :
    forwardLiveLineKernel first second distinct .O epsilon live = Measure.dirac (time, live) := by
  have hwrite : Measurable (fun z : ℝ × (PhasePoint d × PhasePoint d) =>
      (z.1, Function.update (Function.update live first z.2.1) second z.2.2)) := by
    fun_prop
  rw [forwardLiveLineKernel_apply,
    definition73RegularContactKernel_eq_dirac .O (live first, live second) strict radius,
    Measure.map_dirac' hwrite]
  simp only [definition73SerialOutput, Function.update_eq_self]

private theorem reverse_live_dirac
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    {epsilon : ℝ} (he : 0 < epsilon)
    (live : Definition73LinePhaseConfiguration d M)
    (output : Definition73LocalPhaseTimeOutput d)
    (contact :
      let incoming := actualTopOutputPair schedule p index live
      output.2 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
        ‖incoming.1.1 - incoming.2.1 +
          output.2 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
        output.1 = definition73SerialOutput (M.atomKind (schedule.atomAt index))
          epsilon (output.2, incoming)) :
    let owners := actualBottomOwnerPair schedule p index
    let top := Function.update (Function.update live owners.1 output.1.1) owners.2 output.1.2
    actualReverseLiveKernel schedule hpath p index epsilon top =
      Measure.dirac (output.2, live) := by
  let owners := actualBottomOwnerPair schedule p index
  let top := Function.update (Function.update live owners.1 output.1.1) owners.2 output.1.2
  have pair : (top owners.1, top owners.2) = output.1 :=
    update_pair owners.1 owners.2 (actualBottomOwnerPair_distinct schedule hpath p index)
      live output.1
  have hwrite : Measurable (fun z : ℝ × (PhasePoint d × PhasePoint d) =>
      (z.1, Function.update (Function.update top owners.1 z.2.1) owners.2 z.2.2)) := by
    fun_prop
  change actualReverseLiveKernel schedule hpath p index epsilon top = _
  cases kind : M.atomKind (schedule.atomAt index) with
  | C =>
      rw [actualReverseLiveKernel_of_C schedule hpath p index epsilon kind,
        reverseCollisionLiveLineKernel_apply, pair, contact.2.2, kind,
        reverse_contact_dirac he _ contact.1 contact.2.1, Measure.map_dirac' hwrite]
      exact congrArg (fun x => Measure.dirac (output.2, x)) (restore_live _ _ live output.1)
  | O =>
      have unchanged : top = live := by
        dsimp only [top]
        simpa only [kind, definition73SerialOutput, actualTopOutputPair, owners,
          Function.update_eq_self] using
          congrArg (fun pair => Function.update (Function.update live owners.1 pair.1)
            owners.2 pair.2) contact.2.2
      rw [actualReverseLiveKernel_of_O schedule hpath p index epsilon kind,
        unchanged]
      exact overlap_live_dirac _ _ _ live epsilon output.2 contact.1 contact.2.1

/-- At every genuine finite history, the actual native backward kernel
has exactly unit mass at that SAME history, at its literal live boundary. -/
theorem q1217_actual_backward_prefix_fixed_point
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (contact : history ∈ prefixContactSet schedule hpath p epsilon count hcount) :
    backwardPrefixKernel schedule hpath p epsilon count hcount
      (schedule.definition73GrowingLivePhaseReader hpath p count hcount history) =
        Measure.dirac history := by
  induction count with
  | zero =>
      rw [backwardPrefixKernel_zero, backwardPrefixZero, Kernel.deterministic_apply,
        backwardZeroHistory_actualZeroLive]
  | succ count ih =>
      let index : Fin M.atomCount := ⟨count, by omega⟩
      let past : Definition73GrowingHistoryPrefix d M count := (history.1, Fin.init history.2)
      let output := history.2 (Fin.last count)
      have append : definition73GrowingHistoryAppend count (past, output) = history := by
        refine Prod.ext ?_ ?_
        · rfl
        · exact Fin.snoc_init_self history.2
      rw [← append] at contact ⊢
      have contacts := (prefixContactSet_append_iff schedule hpath p epsilon index past output).mp
        contact
      let live := schedule.definition73GrowingLivePhaseReader hpath p count (by omega) past
      let top := schedule.definition73GrowingLivePhaseReader hpath p (count + 1) hcount
        (definition73GrowingHistoryAppend count (past, output))
      have stepContact := contacts.2
      rw [schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive] at stepContact
      have step : actualReverseLiveKernel schedule hpath p index epsilon top =
          Measure.dirac (output.2, live) := by
        dsimp only [top]
        rw [schedule.definition73GrowingLivePhaseReader_append hpath p index past output]
        exact reverse_live_dirac schedule hpath p index he live output stepContact
      have topPair : actualTopOutputPair schedule p index top = output.1 := by
        dsimp only [top]
        rw [schedule.definition73GrowingLivePhaseReader_append hpath p index past output]
        exact update_pair _ _ (actualBottomOwnerPair_distinct schedule hpath p index) live output.1
      let previous := backwardPrefixKernel (d := d) schedule hpath p epsilon count (by omega)
      letI : IsSFiniteKernel previous :=
        isSFiniteKernel_backwardPrefixKernel schedule hpath p epsilon count _
      have pastEq : previous live = Measure.dirac past := ih _ past contacts.1
      rw [backwardPrefixKernel_succ]
      apply Measure.ext_of_lintegral _
      intro Q hQ
      have successor := lintegral_backwardPrefixSuccessor schedule hpath p index epsilon
        previous top (hQ.comp measurable_snd)
      dsimp only [Function.comp_apply] at successor
      change (∫⁻ h, Q h ∂backwardPrefixSuccessor schedule hpath p index epsilon previous top) = _
      have hinner : Measurable (fun h : Definition73GrowingHistoryPrefix d M count =>
          Q (definition73GrowingHistoryAppend count
            (h, (actualTopOutputPair schedule p index top, output.2)))) :=
        hQ.comp ((measurable_definition73GrowingHistoryAppend count).comp
          (measurable_id.prodMk measurable_const))
      rw [successor, step, lintegral_dirac, pastEq, lintegral_dirac' _ hinner,
        topPair, lintegral_dirac' _ hQ]

/-- The actual all-edge backward kernel recovers the complete original
regular state at its literal top ends, for every such state and boundary. -/
theorem q1217_actual_backward_state_fixed_point
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {epsilon : ℝ} (he : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    backwardRegularStateKernel schedule hpath p epsilon
      (fun line => state.1 (hpath.lineEnds.topEndOf line).1) = Measure.dirac state := by
  let full := definition73AtomOutputHistoryMeasurableEquiv hpath p state
  let history := schedule.definition73GrowingHistoryPrefixProjection le_rfl full
  have decoded : terminalStateMeasurableEquiv schedule hpath p history = state := by
    change (definition73AtomOutputHistoryMeasurableEquiv hpath p).symm
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv full)) = state
    rw [MeasurableEquiv.symm_apply_apply]
    exact (definition73AtomOutputHistoryMeasurableEquiv hpath p).symm_apply_apply state
  have historyContact : history ∈ prefixContactSet schedule hpath p epsilon M.atomCount le_rfl := by
    apply (prefixProjection_mem_prefixContactSet_iff schedule hpath p epsilon
      M.atomCount le_rfl full).mpr
    intro visited
    simpa only [full, MeasurableEquiv.symm_apply_apply] using contact (schedule.atomAt visited)
  have top := terminalLive_eq_originalTop schedule hpath p history
  rw [decoded] at top
  rw [backwardRegularStateKernel_apply, ← top,
    q1217_actual_backward_prefix_fixed_point schedule hpath p he _ _ history historyContact,
    Measure.map_dirac' (terminalStateMeasurableEquiv schedule hpath p).measurable, decoded]

end

end Boltzmann.HardSphere
