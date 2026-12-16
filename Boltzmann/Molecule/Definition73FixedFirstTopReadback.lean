module

public import Boltzmann.Molecule.Definition73RetainedFixedFirstTopSurface
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback

/-!
# Whole original top readback for the first-anchored terminal surface

At EVERY supplied parameter of the independently constructed swapped-owner
surface chart, the genuine preceding backward-prefix kernel is evaluated
at the recovered full original bottom. Its every-input live readback,
followed by the UNCHANGED original-order append and the existing terminal
raw chart, recovers the entire original surface top. The old spectator
history is only asserted almost everywhere under that very prior fiber.

When the ORIGINAL SECOND top is in the original complementary carrier,
read the anchor and all spectators from the SAME supplied fixed and remaining
tuple. The surface's entire original fixed block is then the supplied tuple
pointwise for every surface parameter. The decoded raw fixed-top reader
therefore retains that same tuple almost everywhere under EACH genuine
prior fiber. No ambient-volume AE statement is restricted to a singular
surface, and no arbitrary prior history is assumed to align on spectators.

Radius and dimension are arbitrary. Neither C-kind, positivity, contact
support, nonzero mass nor normalization is required for these readbacks.
Empty fixed, remaining and spectator carriers and a zero-length preceding
history are included. There is no prescribed bottom or full cut/star claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedFirstTopReadback

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixReadback
open BackwardRawTopReadback RetainedFixedTopDisintegration
open TerminalFixedTopRawSurface NativeFixedTopComplementSplit
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule hpath presentations index
local notation "Rest" => FixedTopLiveLineSurface.Spectators d owners.2 owners.1
local notation "surface" => FixedTopLiveLineSurface.surfaceLiveDecoder
  owners.2 owners.1 (Ne.symm distinct)

/-- Restore the active pair in the ORIGINAL append order. Only the surface
chart uses the opposite enumeration; all untouched original labels agree. -/
private theorem restore_surface_top (epsilon : ℝ) (anchor : PhasePoint d)
    (spectators : Rest) (parameters : FixedTopContactSurface.SurfaceParameters d) :
    restoreOwnerPair owners.1 owners.2
      (surface epsilon anchor spectators parameters).2.2
      (surface epsilon anchor spectators parameters).2.1 =
        (surface epsilon anchor spectators parameters).2.2 := by
  funext line
  by_cases hsecond : line = owners.2
  · subst line
    simp only [restoreOwnerPair, Function.update_self]
  · by_cases hfirst : line = owners.1
    · subst line
      simp only [restoreOwnerPair, Function.update_of_ne hsecond, Function.update_self]
    · simp only [restoreOwnerPair, Function.update_of_ne hsecond, Function.update_of_ne hfirst]
      have hspectator : ¬ (line = owners.2 ∨ line = owners.1) := by
        intro member
        exact member.elim hsecond hfirst
      have readback := FixedTopLiveLineSurface.surfaceLiveDecoder_spectator
        owners.2 owners.1 (Ne.symm distinct) epsilon anchor spectators parameters ⟨line, hspectator⟩
      exact readback.1.trans readback.2.symm

/-- EVERY surface parameter has full original-top readback under its own
actual prior-history fiber. The actual append retains the original owner
order, schedule, atom output, bottom labels and signed clock. -/
theorem terminalSurfaceState_ae_originalTop
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    ∀ᵐ past ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
        (Nat.le_of_lt index.isLt) (surface epsilon anchor spectators parameters).2.1,
      originalTopReader hpath
          (FixedFirstTopTerminalRawSurface.terminalSurfaceState
            schedule hpath presentations index last epsilon anchor spectators (parameters, past)) =
        (surface epsilon anchor spectators parameters).2.2 := by
  filter_upwards [backwardPrefixKernel_ae_live_readback schedule hpath presentations
    epsilon index.val (Nat.le_of_lt index.isLt)
      (surface epsilon anchor spectators parameters).2.1] with past hpast
  unfold FixedFirstTopTerminalRawSurface.terminalSurfaceState
  rw [terminalRawChart_originalTop]
  change schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
    (Nat.succ_le_of_lt index.isLt)
    (definition73GrowingHistoryAppend index.val
      (past, (actualTopOutputPair schedule presentations index
        (surface epsilon anchor spectators parameters).2.2,
        (surface epsilon anchor spectators parameters).1))) = _
  rw [RawIncidence.Definition73AtomLinearization.definition73GrowingLivePhaseReader_append]
  change restoreOwnerPair owners.1 owners.2
    (surface epsilon anchor spectators parameters).2.2
    (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
      (Nat.le_of_lt index.isLt) past) = _
  rw [hpast]
  exact restore_surface_top schedule hpath presentations index epsilon anchor spectators parameters

/-- The literal original fixed-top reader is the fixed block of the SAME
complete surface top, with no assumed membership of an outgoing port. -/
theorem terminalSurfaceState_ae_fixedTop
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ)
    (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    ∀ᵐ past ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
        (Nat.le_of_lt index.isLt) (surface epsilon anchor spectators parameters).2.1,
      fixedTopReader
          (FixedFirstTopTerminalRawSurface.terminalSurfaceState
            schedule hpath presentations index last epsilon anchor spectators (parameters, past)) =
        (topSplit hpath (surface epsilon anchor spectators parameters).2.2).1 := by
  filter_upwards [terminalSurfaceState_ae_originalTop schedule hpath presentations index
    last epsilon anchor spectators parameters] with past htop
  rw [fixedTopReader_eq_split hpath, htop]

local notation "Remaining" => RemainingTopPhase d hpath owners.2

variable (hsecond :
  (hpath.lineEnds.topEndOf (actualBottomOwnerPair schedule presentations index).2).1 ∉
    M.fixedEndEdges)

include hsecond

local notation "anchor" => RetainedTopLiveLineChart.anchor hpath owners.2 owners.1 hsecond
local notation "spectators" =>
  RetainedTopLiveLineChart.spectators hpath owners.2 owners.1 hsecond

/-- The entire surface top uses the SAME supplied fixed/remaining tuple,
with only its OWN original second phase filling the native free coordinate. -/
theorem surfaceTop_eq_topState (epsilon : ℝ) (fixed : FixedTopPhase d M)
    (remaining : Remaining) (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2 =
      FixedTopLiveLineSurface.topState owners.2 owners.1 (Ne.symm distinct)
        (anchor fixed remaining) (spectators fixed remaining)
        ((surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2
          owners.2) := by
  apply (definition73TwoLinePhaseMeasurableEquiv owners.2 owners.1 (Ne.symm distinct)).injective
  rw [definition73TwoLinePhaseMeasurableEquiv_apply,
    FixedTopLiveLineSurface.topState, MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact FixedTopLiveLineSurface.surfaceLiveDecoder_topSecond
        owners.2 owners.1 (Ne.symm distinct) epsilon (anchor fixed remaining)
          (spectators fixed remaining) parameters
  · funext line
    exact (FixedTopLiveLineSurface.surfaceLiveDecoder_spectator
      owners.2 owners.1 (Ne.symm distinct) epsilon (anchor fixed remaining)
        (spectators fixed remaining) parameters line).2

/-- The original fixed block is the supplied tuple POINTWISE for every
surface parameter, not merely after integration against a source law. -/
theorem surfaceTop_fixedTuple (epsilon : ℝ) (fixed : FixedTopPhase d M)
    (remaining : Remaining) (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (topSplit hpath
      (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2).1 =
        fixed := by
  have assembled :
      (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2 =
        assembleTop hpath owners.2 hsecond fixed
          ((surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2
            owners.2) remaining :=
    (surfaceTop_eq_topState schedule hpath presentations index hsecond
      epsilon fixed remaining parameters).trans
      (RetainedTopLiveLineChart.assembleTop_eq_topState hpath owners.2 owners.1
        hsecond (Ne.symm distinct) fixed _ remaining).symm
  rw [assembled, topSplit_assembleTop]

/-- EACH remaining tuple and EACH surface parameter retains ALL supplied
original fixed phases through the actual terminal decoder, almost
everywhere under the genuine prior fiber at its recovered full bottom. -/
theorem terminalSurfaceState_ae_suppliedFixedTuple
    (last : index.val + 1 = M.atomCount) (epsilon : ℝ) (fixed : FixedTopPhase d M)
    (remaining : Remaining) (parameters : FixedTopContactSurface.SurfaceParameters d) :
    ∀ᵐ past ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
        (Nat.le_of_lt index.isLt)
        (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.1,
      fixedTopReader
          (FixedFirstTopTerminalRawSurface.terminalSurfaceState
            schedule hpath presentations index last epsilon
              (anchor fixed remaining) (spectators fixed remaining) (parameters, past)) = fixed := by
  filter_upwards [terminalSurfaceState_ae_fixedTop schedule hpath presentations index
    last epsilon (anchor fixed remaining) (spectators fixed remaining) parameters] with past hfixed
  exact hfixed.trans
    (surfaceTop_fixedTuple schedule hpath presentations index hsecond
      epsilon fixed remaining parameters)

end

end Boltzmann.Molecule.FixedFirstTopReadback
