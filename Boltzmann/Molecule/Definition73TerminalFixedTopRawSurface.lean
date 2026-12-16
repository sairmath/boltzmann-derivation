module

public import Boltzmann.Molecule.Definition73FixedTopBackwardPrefixSurface
public import Boltzmann.Molecule.Definition73BackwardRawTopReadback

/-!
# The last actual C surface, with literal global ends and the full raw state

At the LAST actual scheduled atom, the two literal outgoing port edges are
the original global top ends of their actual branch owners. This is proved
from the existing frontier update and terminal frontier theorem, not assumed
from a local phase-slot name. An exact count transport and the existing
terminal history equivalence then decode every original edge and real time.

For a last C atom, the independently constructed contact-surface measure
from Definition73FixedTopContactSurface, followed by the ENTIRE existing preceding backward history, now
gives the actual backwardRegularStateKernel integral. The SAME arbitrary
joint observable retains both the supplied full top and the whole raw state.
The second original top phase is pinned pointwise; neither the first top
phase nor the radial/time law is replaced by a normalized probability.

Terminality proves top-END status, not FIXED-end status. The exact original
fixed-end membership equivalence is recorded separately. In particular,
integrating the first top phase does not preserve that phase if it is also
an original fixed end. This is not a general retained-fixed-top, mixed
bottom/top, unrestricted Delta or complete Proposition 8.14 theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedTopRawSurface

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor BackwardPrefixJoint RegularJointBackwardAssembly
open BackwardRawTopReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M
local notation "History" => Definition73GrowingHistoryPrefix d M index.val
local notation "NextHistory" => Definition73GrowingHistoryPrefix d M (index.val + 1)
local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule hpath presentations index
local notation "Rest" => FixedTopLiveLineSurface.Spectators d owners.1 owners.2
local notation "sourceTop" => FixedTopLiveLineSurface.topState owners.1 owners.2 distinct
local notation "surface" => FixedTopLiveLineSurface.surfaceLiveDecoder
  owners.1 owners.2 distinct

/-- At a last scheduled atom, its first literal outgoing edge is the
original top end of the SAME first branch-owner line. -/
theorem terminal_topFirst_eq_originalTop
    (last : index.val + 1 = M.atomCount) :
    M.portEdge (presentations (schedule.atomAt index)).topFirst = (hpath.lineEnds.topEndOf owners.1).1 := by
  have hstep : schedule.definition73ScheduledFrontierEdges hpath presentations
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) owners.1 =
        M.portEdge (presentations (schedule.atomAt index)).topFirst := by
    rw [RawIncidence.Definition73AtomLinearization.definition73ScheduledFrontierEdges_succ]
    change Function.update (Function.update
      (schedule.definition73ScheduledFrontierEdges hpath presentations index.val
        (Nat.le_trans (Nat.le_succ index.val) (Nat.succ_le_of_lt index.isLt)))
      owners.1 (M.portEdge (presentations (schedule.atomAt index)).topFirst))
      owners.2 (M.portEdge (presentations (schedule.atomAt index)).topSecond) owners.1 = _
    rw [Function.update_of_ne distinct, Function.update_self]
  have hterminal : schedule.definition73ScheduledFrontierEdges hpath presentations
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) owners.1 =
        (hpath.lineEnds.topEndOf owners.1).1 := by
    simpa only [last] using
      schedule.definition73ScheduledFrontierEdges_terminal hpath presentations owners.1
  exact hstep.symm.trans hterminal

/-- The second outgoing edge has the same actual original-end
identification, including its original branch order. -/
theorem terminal_topSecond_eq_originalTop
    (last : index.val + 1 = M.atomCount) :
    M.portEdge (presentations (schedule.atomAt index)).topSecond = (hpath.lineEnds.topEndOf owners.2).1 := by
  have hstep : schedule.definition73ScheduledFrontierEdges hpath presentations
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) owners.2 =
        M.portEdge (presentations (schedule.atomAt index)).topSecond := by
    rw [RawIncidence.Definition73AtomLinearization.definition73ScheduledFrontierEdges_succ]
    exact Function.update_self _ _ _
  have hterminal : schedule.definition73ScheduledFrontierEdges hpath presentations
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) owners.2 =
        (hpath.lineEnds.topEndOf owners.2).1 := by
    simpa only [last] using
      schedule.definition73ScheduledFrontierEdges_terminal hpath presentations owners.2
  exact hstep.symm.trans hterminal

/-- Original fixed-end status is precisely the existing literal membership;
it is not a consequence of being the last scheduled outgoing edge. -/
theorem terminal_second_fixedEnd_iff
    (last : index.val + 1 = M.atomCount) :
    (hpath.lineEnds.topEndOf owners.2).1 ∈ M.fixedEndEdges ↔
      M.portEdge (presentations (schedule.atomAt index)).topSecond ∈ M.fixedEndEdges := by
  rw [terminal_topSecond_eq_originalTop schedule hpath presentations index last]

private def historyCountEquiv {source target : ℕ} (same : source = target) :
    Definition73GrowingHistoryPrefix d M source ≃ᵐ
      Definition73GrowingHistoryPrefix d M target := by
  subst target
  exact MeasurableEquiv.refl _

private theorem historyCountEquiv_apply {source target : ℕ} (same : source = target)
    (history : Definition73GrowingHistoryPrefix d M source) :
    historyCountEquiv same history =
      (history.1, fun position => history.2 (Fin.cast same.symm position)) := by
  subst target
  rfl

private theorem live_count_transport (count : ℕ) (hcount : count ≤ M.atomCount)
    (same : count = M.atomCount) (history : Definition73GrowingHistoryPrefix d M count) :
    schedule.definition73GrowingLivePhaseReader hpath presentations M.atomCount le_rfl
        (historyCountEquiv same history) =
      schedule.definition73GrowingLivePhaseReader hpath presentations count hcount history := by
  subst count
  rfl

/-- Only equality of the two actual terminal counts is transported. The
subsequent chart is the EXISTING all-original-edge/time equivalence. -/
def terminalRawChart (last : index.val + 1 = M.atomCount) : NextHistory ≃ᵐ State :=
  (historyCountEquiv last).trans (terminalStateMeasurableEquiv schedule hpath presentations)

/-- Every original bottom and every actual atom's full ordered output/time
are retained, using the actual inverse schedule index, not a new labeling. -/
theorem terminalRawChart_coordinates (last : index.val + 1 = M.atomCount)
    (history : NextHistory) :
    definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (terminalRawChart schedule hpath presentations index last history) =
      (history.1, fun atom => history.2 (Fin.cast last.symm (schedule.indexOf atom))) := by
  change definition73AtomOutputHistoryMeasurableEquiv hpath presentations
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
        (historyCountEquiv last history))) = _
  rw [MeasurableEquiv.apply_symm_apply,
    RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryTerminalMeasurableEquiv_symm_apply,
    historyCountEquiv_apply]

/-- The original global top reader equals the existing final live reader
for EVERY complete history, without a support or alignment premise. -/
theorem terminalRawChart_originalTop (last : index.val + 1 = M.atomCount)
    (history : NextHistory) :
    originalTopReader hpath (terminalRawChart schedule hpath presentations index last history) =
      schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) history := by
  exact (terminalLive_eq_originalTop schedule hpath presentations
    (historyCountEquiv last history)).symm.trans
      (live_count_transport schedule hpath presentations (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) last history)

/-- Decode the independent surface parameter together with the ENTIRE
actual preceding history into the original all-edge/time state. -/
def terminalSurfaceState (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (point : FixedTopContactSurface.SurfaceParameters d × History) : State :=
  terminalRawChart schedule hpath presentations index last
    (FixedTopBackwardPrefixSurface.surfaceAppend schedule hpath presentations index
      epsilon anchor spectators point)

theorem measurable_terminalSurfaceState (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest) :
    Measurable (terminalSurfaceState schedule hpath presentations index last
      epsilon anchor spectators) :=
  (terminalRawChart schedule hpath presentations index last).measurable.comp
    (FixedTopBackwardPrefixSurface.measurable_surfaceAppend
      schedule hpath presentations index epsilon anchor spectators)

/-- Every original bottom coordinate is read from the complete previous
history, including the zero-length previous history and empty lines. -/
theorem terminalSurfaceState_bottom (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    definition73BottomEndPhaseRestriction
      (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
        (parameters, past)).1 = past.1 := by
  exact congrArg Prod.fst
    (terminalRawChart_coordinates schedule hpath presentations index last
      (FixedTopBackwardPrefixSurface.surfaceAppend schedule hpath presentations index
        epsilon anchor spectators (parameters, past)))

/-- The last original atom keeps precisely the signed surface time.
No absolute-value clock or shifted time coordinate replaces it. -/
theorem terminalSurfaceState_last_time (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
      (parameters, past)).2 (schedule.atomAt index) = parameters.2.1 := by
  have coordinates := terminalRawChart_coordinates schedule hpath presentations index last
    (FixedTopBackwardPrefixSurface.surfaceAppend schedule hpath presentations index
      epsilon anchor spectators (parameters, past))
  have htime := congrArg (fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        (history.2 (schedule.atomAt index)).2) coordinates
  have hlast : Fin.cast last.symm (schedule.indexOf (schedule.atomAt index)) =
      Fin.last index.val := by
    apply Fin.ext
    change (schedule.indexOf (schedule.atomAt index)).val = index.val
    exact congrArg Fin.val (schedule.indexOf_atomAt index)
  dsimp only at htime
  rw [hlast, FixedTopBackwardPrefixSurface.surfaceAppend_last] at htime
  exact htime

/-- The actual original second top-end phase is the supplied anchor for
EVERY surface parameter and EVERY preceding history, not only volume-a.e. -/
theorem terminalSurfaceState_originalSecondTop
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
      (parameters, past)).1 (hpath.lineEnds.topEndOf owners.2).1 = anchor := by
  change originalTopReader hpath
    (terminalRawChart schedule hpath presentations index last
      (FixedTopBackwardPrefixSurface.surfaceAppend schedule hpath presentations index
        epsilon anchor spectators (parameters, past))) owners.2 = anchor
  rw [terminalRawChart_originalTop]
  change (schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
    (Nat.succ_le_of_lt index.isLt)
    (definition73GrowingHistoryAppend index.val
      (past, (actualTopOutputPair schedule presentations index
        (surface epsilon anchor spectators parameters).2.2,
        (surface epsilon anchor spectators parameters).1)))) owners.2 = anchor
  rw [RawIncidence.Definition73AtomLinearization.definition73GrowingLivePhaseReader_append]
  change Function.update (Function.update
    (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
      (Nat.le_trans (Nat.le_succ index.val) (Nat.succ_le_of_lt index.isLt)) past)
    owners.1 ((surface epsilon anchor spectators parameters).2.2 owners.1))
    owners.2 ((surface epsilon anchor spectators parameters).2.2 owners.2) owners.2 = anchor
  rw [Function.update_self]
  exact FixedTopLiveLineSurface.surfaceLiveDecoder_topSecond
    owners.1 owners.2 distinct epsilon anchor spectators parameters

/-- The same anchor belongs to the literal outgoing port edge, now proved
to be an original global top end. No fresh endpoint identity is assumed. -/
theorem terminalSurfaceState_literalSecondTop
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
      (parameters, past)).1 (M.portEdge (presentations (schedule.atomAt index)).topSecond) = anchor := by
  rw [terminal_topSecond_eq_originalTop schedule hpath presentations index last]
  exact terminalSurfaceState_originalSecondTop schedule hpath presentations index last
    epsilon anchor spectators parameters past

private theorem lintegral_prefix_count_transport (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) (same : count = M.atomCount)
    (top : Lines) (F : Definition73GrowingHistoryPrefix d M M.atomCount → ℝ≥0∞) :
    (∫⁻ history, F history
      ∂backwardPrefixKernel schedule hpath presentations epsilon M.atomCount le_rfl top) =
      ∫⁻ history, F (historyCountEquiv same history)
        ∂backwardPrefixKernel schedule hpath presentations epsilon count hcount top := by
  subst count
  rfl

/-- The independently built contact surface, followed by the full ACTUAL
preceding history, reconstructs the existing raw backward fiber integral.
The current full top and all original edge/time coordinates remain jointly
observable. Only the first top phase is integrated against native volume. -/
theorem lintegral_backwardRegularStateKernel_terminal_surface
    (last : index.val + 1 = M.atomCount)
    (kindEq : M.atomKind (schedule.atomAt index) = .C) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d) (spectators : Rest)
    {Q : Lines × State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ partner : PhasePoint d, ∫⁻ state,
      Q (sourceTop anchor spectators partner, state)
        ∂backwardRegularStateKernel schedule hpath presentations epsilon
          (sourceTop anchor spectators partner)) =
      ∫⁻ parameters, ∫⁻ past,
        Q ((surface epsilon anchor spectators parameters).2.2,
          terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
            (parameters, past))
          ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
            (Nat.le_of_lt index.isLt) (surface epsilon anchor spectators parameters).2.1
          ∂FixedTopContactSurface.surfaceParameterMeasure epsilon anchor := by
  let F : Lines × NextHistory → ℝ≥0∞ := fun point =>
    Q (point.1, terminalRawChart schedule hpath presentations index last point.2)
  have hF : Measurable F := hQ.comp
    (measurable_fst.prodMk
      ((terminalRawChart schedule hpath presentations index last).measurable.comp measurable_snd))
  calc
    _ = ∫⁻ partner : PhasePoint d, ∫⁻ history,
        F (sourceTop anchor spectators partner, history)
          ∂backwardPrefixKernel schedule hpath presentations epsilon (index.val + 1)
            (Nat.succ_le_of_lt index.isLt) (sourceTop anchor spectators partner) := by
      apply lintegral_congr
      intro partner
      have htest : Measurable (fun state : State =>
          Q (sourceTop anchor spectators partner, state)) :=
        hQ.comp (measurable_const.prodMk measurable_id)
      rw [backwardRegularStateKernel_apply,
        lintegral_map htest
          (terminalStateMeasurableEquiv schedule hpath presentations).measurable]
      exact lintegral_prefix_count_transport schedule hpath presentations epsilon
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) last
        (sourceTop anchor spectators partner)
        (fun history => Q (sourceTop anchor spectators partner,
          terminalStateMeasurableEquiv schedule hpath presentations history))
    _ = _ := FixedTopBackwardPrefixSurface.lintegral_backwardPrefixKernel_succ_surface
      schedule hpath presentations index kindEq hd he anchor spectators hF

end

end Boltzmann.Molecule.TerminalFixedTopRawSurface
