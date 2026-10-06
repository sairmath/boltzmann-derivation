module

public import Boltzmann.Molecule.Definition73FixedFirstTopTerminalRawSurface
public import Boltzmann.Molecule.Definition73RetainedTopLiveLineChart

/-!
# Actual retained fixed-top source at a terminal C atom

The second outgoing line must lie in the ORIGINAL complementary top carrier.
Only that existing native-volume coordinate is integrated in the contact
surface change of variables. Every original fixed top parameter is retained
pointwise. The first line and all spectators are read from the SAME original
fixed and remaining complementary tuple; they are not new independent laws.

The resulting identity is for the EXISTING retainedFixedTopKernel and the
SAME arbitrary measurable joint test of the whole original top and raw state.
It retains the entire actual preceding backward history, original bottom
labels, all actual atom outputs, signed time, and the single radial flux.
Integrating the supplied fixed tuple recovers the ORIGINAL regular source.

This is an explicit terminal-C/complement-second case, not a claim that every
cut has that shape. All-fixed tops, mixed fixed bottom/top disintegration,
dependent class-wise singular composition and unrestricted Delta remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedFixedFirstTopSurface

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor BackwardPrefixJoint BackwardRawTopReadback
open RegularJointBackwardAssembly RetainedFixedTopDisintegration
open NativeFixedTopComplementSplit
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M
local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => Ne.symm (actualBottomOwnerPair_distinct schedule hpath presentations index)
local notation "Remaining" => RemainingTopPhase d hpath owners.2

variable (hsecond :
  (hpath.lineEnds.topEndOf (actualBottomOwnerPair schedule presentations index).2).1 ∉
    M.fixedEndEdges)

include hsecond

local notation "anchor" => RetainedTopLiveLineChart.anchor hpath owners.2 owners.1 hsecond
local notation "spectators" =>
  RetainedTopLiveLineChart.spectators hpath owners.2 owners.1 hsecond
local notation "surface" =>
  FixedTopLiveLineSurface.surfaceLiveDecoder owners.2 owners.1 distinct
local notation "sourceTop" => FixedTopLiveLineSurface.topState owners.2 owners.1 distinct

/-- EACH supplied original fixed tuple has the exact terminal contact
surface integral. The complete original top remains jointly observable.
Only an actual original complementary coordinate is integrated away. -/
theorem lintegral_retainedFixedTopKernel_terminal_surface
    (last : index.val + 1 = M.atomCount)
    (kindEq : M.atomKind (schedule.atomAt index) = .C) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    {Q : Lines × State → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q (originalTopReader hpath state, state)
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ remaining : Remaining, ∫⁻ parameters, ∫⁻ past,
        Q ((surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2,
          FixedFirstTopTerminalRawSurface.terminalSurfaceState schedule hpath presentations
            index last epsilon (anchor fixed remaining) (spectators fixed remaining)
              (parameters, past))
          ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
            (Nat.le_of_lt index.isLt)
            (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.1
          ∂FixedTopContactSurface.surfaceParameterMeasure epsilon (anchor fixed remaining) := by
  have htest : Measurable (fun state : State => Q (originalTopReader hpath state, state)) :=
    hQ.comp ((measurable_originalTopReader hpath).prodMk measurable_id)
  rw [lintegral_retainedFixedTopKernel_eq_remaining_first
    schedule hpath presentations epsilon owners.2 hsecond fixed htest]
  apply lintegral_congr
  intro remaining
  calc
    _ = ∫⁻ partner : PhasePoint d, ∫⁻ state,
        Q (sourceTop (anchor fixed remaining) (spectators fixed remaining) partner, state)
          ∂backwardRegularStateKernel schedule hpath presentations epsilon
            (sourceTop (anchor fixed remaining) (spectators fixed remaining) partner) := by
      apply lintegral_congr
      intro partner
      rw [RetainedTopLiveLineChart.assembleTop_eq_topState
        hpath owners.2 owners.1 hsecond distinct fixed partner remaining]
      apply lintegral_congr_ae
      filter_upwards [backwardRegularStateKernel_ae_originalTop schedule hpath presentations
        epsilon (sourceTop (anchor fixed remaining) (spectators fixed remaining) partner)]
        with state hstate
      rw [hstate]
    _ = _ := FixedFirstTopTerminalRawSurface.lintegral_backwardRegularStateKernel_terminal_surface
      schedule hpath presentations index last kindEq hd he
        (anchor fixed remaining) (spectators fixed remaining) hQ

/-- Full original-source identity, retaining the literal fixed-top tuple
AND the complete original top and raw state in one non-product test. The
outer native fixed-top volume is the existing source disintegration. -/
theorem lintegral_regularJoint_terminal_retained_surface
    (last : index.val + 1 = M.atomCount)
    (kindEq : M.atomKind (schedule.atomAt index) = .C) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {Q : FixedTopPhase d M × (Lines × State) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q (fixedTopReader state, (originalTopReader hpath state, state))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : FixedTopPhase d M, ∫⁻ remaining : Remaining,
        ∫⁻ parameters, ∫⁻ past,
          Q (fixed,
            ((surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.2,
              FixedFirstTopTerminalRawSurface.terminalSurfaceState schedule hpath presentations
                index last epsilon (anchor fixed remaining) (spectators fixed remaining)
                  (parameters, past)))
            ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
              (Nat.le_of_lt index.isLt)
              (surface epsilon (anchor fixed remaining) (spectators fixed remaining) parameters).2.1
            ∂FixedTopContactSurface.surfaceParameterMeasure epsilon (anchor fixed remaining) := by
  have htest : Measurable (fun pair : FixedTopPhase d M × State =>
      Q (pair.1, (originalTopReader hpath pair.2, pair.2))) :=
    hQ.comp (measurable_fst.prodMk
      (((measurable_originalTopReader hpath).comp measurable_snd).prodMk measurable_snd))
  rw [lintegral_joint_retainedFixedTop_test schedule hpath presentations hd he htest]
  apply lintegral_congr
  intro fixed
  exact lintegral_retainedFixedTopKernel_terminal_surface
    schedule hpath presentations index hsecond last kindEq hd he fixed
      (Q := fun point => Q (fixed, point))
      (hQ.comp (measurable_const.prodMk measurable_id))

end

end Boltzmann.Molecule.RetainedFixedFirstTopSurface
