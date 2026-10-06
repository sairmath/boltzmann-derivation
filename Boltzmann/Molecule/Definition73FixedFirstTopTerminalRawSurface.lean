module

public import Boltzmann.Molecule.Definition73FixedFirstTopBackwardSurface
public import Boltzmann.Molecule.Definition73TerminalRawChartIntegration
public import Boltzmann.Molecule.Definition73TerminalFixedTopRawSurface

/-!
# The actual terminal raw surface with the original first top anchored

The contact chart enumerates the actual owners second, first, so the first
ORIGINAL top phase is the supplied anchor and the second original top phase
is integrated. The atom presentation, output ordering and schedule are not
changed: the full appended history still uses actualTopOutputPair in its
original order, with the same original bottom block and signed atom time.

The existing terminalRawChart gives every original raw edge and time, and
the already proved terminal port identities identify the anchor with the
literal original first global top end. No new terminal count chart, phase
alignment, fixed-end membership or source measure identity is assumed.

The final comparison is for the EXISTING backwardRegularStateKernel at
each supplied first anchor and spectator tuple. It retains the SAME full
top/raw-state observable, exact original prior kernel and true surface
measure. Only this comparison needs the existing positive dimension/radius
and actual C-kind premises. It is not a general mixed-fixed-end theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedFirstTopTerminalRawSurface

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor BackwardPrefixJoint RegularJointBackwardAssembly
open BackwardRawTopReadback TerminalFixedTopRawSurface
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
local notation "Rest" => FixedTopLiveLineSurface.Spectators d owners.2 owners.1
local notation "sourceTop" => FixedTopLiveLineSurface.topState owners.2 owners.1 (Ne.symm distinct)
local notation "surface" =>
  FixedTopLiveLineSurface.surfaceLiveDecoder owners.2 owners.1 (Ne.symm distinct)

/-- The EXISTING terminal chart decodes the whole original-order appended
history. Only the surface chart's owner enumeration was exchanged. -/
def terminalSurfaceState (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (point : FixedTopContactSurface.SurfaceParameters d × History) : State :=
  terminalRawChart schedule hpath presentations index last
    (FixedFirstTopBackwardSurface.surfaceAppend schedule hpath presentations index
      epsilon anchor spectators point)

theorem measurable_terminalSurfaceState (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest) :
    Measurable (terminalSurfaceState schedule hpath presentations index last
      epsilon anchor spectators) :=
  (terminalRawChart schedule hpath presentations index last).measurable.comp
    (FixedFirstTopBackwardSurface.measurable_surfaceAppend
      schedule hpath presentations index epsilon anchor spectators)

/-- All original bottom phases survive pointwise in the full prior block,
also when the preceding history has length zero. -/
theorem terminalSurfaceState_bottom (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    definition73BottomEndPhaseRestriction
      (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
        (parameters, past)).1 = past.1 := by
  exact congrArg Prod.fst
    (terminalRawChart_coordinates schedule hpath presentations index last
      (FixedFirstTopBackwardSurface.surfaceAppend schedule hpath presentations index
        epsilon anchor spectators (parameters, past)))

/-- Every actual atom's original ordered output and signed time, together
with every bottom, has the SAME exact terminal history reader. -/
theorem terminalSurfaceState_coordinates (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    definition73AtomOutputHistoryMeasurableEquiv hpath presentations
      (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
        (parameters, past)) =
      (past.1, fun atom =>
        (FixedFirstTopBackwardSurface.surfaceAppend schedule hpath presentations index
          epsilon anchor spectators (parameters, past)).2
            (Fin.cast last.symm (schedule.indexOf atom))) :=
  terminalRawChart_coordinates schedule hpath presentations index last
    (FixedFirstTopBackwardSurface.surfaceAppend schedule hpath presentations index
      epsilon anchor spectators (parameters, past))

/-- The last ORIGINAL atom keeps exactly the surface's signed clock, not
the clock of a relabeled presentation or an absolute-value parameter. -/
theorem terminalSurfaceState_last_time (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
      (parameters, past)).2 (schedule.atomAt index) = parameters.2.1 := by
  have coordinates := terminalSurfaceState_coordinates schedule hpath presentations index last
    epsilon anchor spectators parameters past
  have htime := congrArg (fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        (history.2 (schedule.atomAt index)).2) coordinates
  have hlast : Fin.cast last.symm (schedule.indexOf (schedule.atomAt index)) =
      Fin.last index.val := by
    apply Fin.ext
    change (schedule.indexOf (schedule.atomAt index)).val = index.val
    exact congrArg Fin.val (schedule.indexOf_atomAt index)
  dsimp only at htime
  rw [hlast, FixedFirstTopBackwardSurface.surfaceAppend_last] at htime
  exact htime

/-- At EVERY surface parameter and prior history the ORIGINAL FIRST global
top end, not the canonical second-slot label, is the supplied anchor. -/
theorem terminalSurfaceState_originalFirstTop
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
      (parameters, past)).1 (hpath.lineEnds.topEndOf owners.1).1 = anchor := by
  change originalTopReader hpath
    (terminalRawChart schedule hpath presentations index last
      (FixedFirstTopBackwardSurface.surfaceAppend schedule hpath presentations index
        epsilon anchor spectators (parameters, past))) owners.1 = anchor
  rw [terminalRawChart_originalTop]
  change (schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
    (Nat.succ_le_of_lt index.isLt)
    (definition73GrowingHistoryAppend index.val
      (past, (actualTopOutputPair schedule presentations index
        (surface epsilon anchor spectators parameters).2.2,
        (surface epsilon anchor spectators parameters).1)))) owners.1 = anchor
  rw [RawIncidence.Definition73AtomLinearization.definition73GrowingLivePhaseReader_append]
  change Function.update (Function.update
    (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
      (Nat.le_trans (Nat.le_succ index.val) (Nat.succ_le_of_lt index.isLt)) past)
    owners.1 ((surface epsilon anchor spectators parameters).2.2 owners.1))
    owners.2 ((surface epsilon anchor spectators parameters).2.2 owners.2) owners.1 = anchor
  rw [Function.update_of_ne distinct, Function.update_self]
  exact FixedTopLiveLineSurface.surfaceLiveDecoder_topSecond
    owners.2 owners.1 (Ne.symm distinct) epsilon anchor spectators parameters

/-- The same pointwise anchor occurs at the literal first outgoing port
edge, by the already PROVED actual terminal endpoint identification. -/
theorem terminalSurfaceState_literalFirstTop
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (terminalSurfaceState schedule hpath presentations index last epsilon anchor spectators
      (parameters, past)).1 (M.portEdge (presentations (schedule.atomAt index)).topFirst) =
        anchor := by
  rw [terminal_topFirst_eq_originalTop schedule hpath presentations index last]
  exact terminalSurfaceState_originalFirstTop schedule hpath presentations index last
    epsilon anchor spectators parameters past

/-- The original FIRST top is anchored and the original SECOND top phase
is integrated, while the EXISTING original-order backward raw kernel and
entire preceding history remain. One arbitrary joint Q retains the full
top and all original edge/time data throughout the exact surface formula. -/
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
      exact TerminalRawChartIntegration.lintegral_backwardRegularStateKernel_terminalRawChart
        schedule hpath presentations index last epsilon (sourceTop anchor spectators partner) htest
    _ = _ := FixedFirstTopBackwardSurface.lintegral_backwardPrefixKernel_succ_surface
      schedule hpath presentations index kindEq hd he anchor spectators hF

end

end Boltzmann.Molecule.FixedFirstTopTerminalRawSurface
