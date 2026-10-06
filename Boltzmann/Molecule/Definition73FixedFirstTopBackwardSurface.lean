module

public import Boltzmann.Molecule.Definition73ReverseLiveOwnerSwap
public import Boltzmann.Molecule.Definition73FixedTopBackwardPrefixSurface

/-!
# Actual backward-history surface with the original first owner anchored

The independent surface chart enumerates the actual owner lines as
SECOND, FIRST, so its canonical second phase is the ORIGINAL FIRST phase.
Only the original second phase is integrated against native phase volume.
The exact reverse-live owner-enumeration equality then identifies this
chart with the EXISTING original-order backward successor. Neither the
atom presentation family, the schedule nor any physical label is changed.

The growing-history append still uses actualTopOutputPair from the
UNCHANGED presentation. Consequently its stored original ordered pair is
the SWAP of the canonical surface pair. Its signed time and entire prior
history are unchanged. The same full joint observable retains the current
full top and every original bottom, previous output and previous time.

The preceding kernel in the concrete theorem is the EXISTING actual
backwardPrefixKernel, evaluated at the recovered full original bottom.
No marginal law, independence, support certificate or desired measure
identity is assumed. This handles zero-length preceding history and empty
spectator carriers. The comparisons retain the existing positive dimension
and radius assumptions; the coordinate readbacks need neither.

These are local/intermediate top phases at the actual scheduled atom.
Global fixed-top-end membership, terminal identification, mixed fixed ends,
unrestricted Delta and the complete cut/star operator are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedFirstTopBackwardSurface

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor BackwardPrefixJoint
open CollisionJointSurfaceReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "History" => Definition73GrowingHistoryPrefix d M index.val
local notation "NextHistory" => Definition73GrowingHistoryPrefix d M (index.val + 1)
local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule hpath presentations index
local notation "Rest" => FixedTopLiveLineSurface.Spectators d owners.2 owners.1
local notation "sourceTop" => FixedTopLiveLineSurface.topState owners.2 owners.1 (Ne.symm distinct)
local notation "surface" =>
  FixedTopLiveLineSurface.surfaceLiveDecoder owners.2 owners.1 (Ne.symm distinct)

/-- The ORIGINAL FIRST owner is the pointwise supplied anchor. -/
theorem sourceTop_originalFirst (anchor : PhasePoint d) (spectators : Rest)
    (partner : PhasePoint d) :
    sourceTop anchor spectators partner owners.1 = anchor :=
  FixedTopLiveLineSurface.topState_second owners.2 owners.1 (Ne.symm distinct)
    anchor spectators partner

/-- The ORIGINAL SECOND owner is the variable integrated with native volume. -/
theorem sourceTop_originalSecond (anchor : PhasePoint d) (spectators : Rest)
    (partner : PhasePoint d) :
    sourceTop anchor spectators partner owners.2 = partner :=
  FixedTopLiveLineSurface.topState_first owners.2 owners.1 (Ne.symm distinct)
    anchor spectators partner

/-- The unchanged actual presentation stores the ORIGINAL ordered pair,
which is the swapped canonical surface pair, not the chart enumeration. -/
theorem surfaceTopOutputPair (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    actualTopOutputPair schedule presentations index
        (surface epsilon anchor spectators parameters).2.2 =
      Prod.swap (surfacePhasePair parameters.2.2 parameters.2.1
        (parameters.1, anchor.2) anchor.1) := by
  apply Prod.ext
  · exact FixedTopLiveLineSurface.surfaceLiveDecoder_topSecond
      owners.2 owners.1 (Ne.symm distinct) epsilon anchor spectators parameters
  · exact FixedTopLiveLineSurface.surfaceLiveDecoder_topFirst
      owners.2 owners.1 (Ne.symm distinct) epsilon anchor spectators parameters

/-- Append through the UNCHANGED actual output reader, retaining the
complete drawn past and the same real time. -/
def surfaceAppend (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (point : FixedTopContactSurface.SurfaceParameters d × History) : NextHistory :=
  definition73GrowingHistoryAppend index.val
    (point.2, (actualTopOutputPair schedule presentations index
      (surface epsilon anchor spectators point.1).2.2,
      (surface epsilon anchor spectators point.1).1))

theorem measurable_surfaceAppend (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest) :
    Measurable (surfaceAppend schedule hpath presentations index epsilon anchor spectators) := by
  have hsurface := FixedTopLiveLineSurface.measurable_surfaceLiveDecoder
    owners.2 owners.1 (Ne.symm distinct) epsilon anchor spectators
  have htop : Measurable (fun point : FixedTopContactSurface.SurfaceParameters d × History =>
      (surface epsilon anchor spectators point.1).2.2) :=
    measurable_snd.comp (measurable_snd.comp (hsurface.comp measurable_fst))
  have htime : Measurable (fun point : FixedTopContactSurface.SurfaceParameters d × History =>
      (surface epsilon anchor spectators point.1).1) :=
    measurable_fst.comp (hsurface.comp measurable_fst)
  exact (measurable_definition73GrowingHistoryAppend index.val).comp
    (measurable_snd.prodMk
      (((measurable_actualTopOutputPair schedule presentations index).comp htop).prodMk htime))

theorem surfaceAppend_bottom (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (surfaceAppend schedule hpath presentations index epsilon anchor spectators
      (parameters, past)).1 = past.1 := rfl

/-- No earlier ordered pair or signed time is changed by the chart choice. -/
theorem surfaceAppend_past (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History)
    (earlier : Fin index.val) :
    (surfaceAppend schedule hpath presentations index epsilon anchor spectators
      (parameters, past)).2 earlier.castSucc = past.2 earlier := by
  simp only [surfaceAppend, definition73GrowingHistoryAppend, Fin.snoc_castSucc]

/-- The new history entry has the ORIGINAL order and the SAME signed time. -/
theorem surfaceAppend_last (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (surfaceAppend schedule hpath presentations index epsilon anchor spectators
      (parameters, past)).2 (Fin.last index.val) =
        (Prod.swap (surfacePhasePair parameters.2.2 parameters.2.1
          (parameters.1, anchor.2) anchor.1), parameters.2.1) := by
  simp only [surfaceAppend, definition73GrowingHistoryAppend, Fin.snoc_last,
    FixedTopLiveLineSurface.surfaceLiveDecoder_time]
  exact congrArg (fun pair => (pair, parameters.2.1))
    (surfaceTopOutputPair schedule hpath presentations index epsilon anchor spectators parameters)

/-- Actual original-order successor with first owner anchored and second
owner integrated. The entire preceding kernel is retained at the recovered
full bottom. The observable is the SAME joint function, not a product. -/
theorem lintegral_backwardPrefixSuccessor_surface
    (previous : Kernel Lines History) [IsSFiniteKernel previous]
    (kindEq : M.atomKind (schedule.atomAt index) = .C) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d) (spectators : Rest)
    {Q : Lines × NextHistory → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ partner : PhasePoint d, ∫⁻ history,
      Q (sourceTop anchor spectators partner, history)
        ∂backwardPrefixSuccessor schedule hpath presentations index epsilon previous
          (sourceTop anchor spectators partner)) =
      ∫⁻ parameters, ∫⁻ past,
        Q ((surface epsilon anchor spectators parameters).2.2,
          surfaceAppend schedule hpath presentations index epsilon anchor spectators
            (parameters, past))
          ∂previous (surface epsilon anchor spectators parameters).2.1
          ∂FixedTopContactSurface.surfaceParameterMeasure epsilon anchor := by
  let Phi : FixedTopLiveLineSurface.LiveJoint d M × History → ℝ≥0∞ := fun point =>
    Q (point.1.2.2, definition73GrowingHistoryAppend index.val
      (point.2, (actualTopOutputPair schedule presentations index point.1.2.2, point.1.1)))
  have hPhi : Measurable Phi := by
    have htop : Measurable
        (fun point : FixedTopLiveLineSurface.LiveJoint d M × History => point.1.2.2) := by
      fun_prop
    have htime : Measurable
        (fun point : FixedTopLiveLineSurface.LiveJoint d M × History => point.1.1) := by
      fun_prop
    exact hQ.comp (htop.prodMk
      ((measurable_definition73GrowingHistoryAppend index.val).comp
        (measurable_snd.prodMk
          (((measurable_actualTopOutputPair schedule presentations index).comp htop).prodMk
            htime))))
  let historyKernel : Kernel (FixedTopLiveLineSurface.LiveJoint d M) History :=
    previous.comap (fun joint => joint.2.1) (measurable_fst.comp measurable_snd)
  let H : FixedTopLiveLineSurface.LiveJoint d M → ℝ≥0∞ := fun joint =>
    ∫⁻ past, Phi (joint, past) ∂historyKernel joint
  have hH : Measurable H := hPhi.lintegral_kernel_prod_right' (κ := historyKernel)
  calc
    _ = ∫⁻ partner : PhasePoint d, ∫⁻ step,
        H (step.1, (step.2, sourceTop anchor spectators partner))
          ∂LiveLineJointReversal.reverseCollisionLiveLineKernel
            owners.2 owners.1 (Ne.symm distinct) epsilon (sourceTop anchor spectators partner) := by
      apply lintegral_congr
      intro partner
      rw [lintegral_backwardPrefixSuccessor schedule hpath presentations index epsilon
        previous (sourceTop anchor spectators partner) hQ,
        actualReverseLiveKernel_of_C schedule hpath presentations index epsilon kindEq,
        ReverseLiveOwnerSwap.reverseCollisionLiveLineKernel_ownerSwap
          owners.1 owners.2 distinct epsilon]
      rfl
    _ = ∫⁻ parameters, H (surface epsilon anchor spectators parameters)
        ∂FixedTopContactSurface.surfaceParameterMeasure epsilon anchor :=
      FixedTopLiveLineSurface.lintegral_reverseLive_fixedSpectators_surface
        owners.2 owners.1 (Ne.symm distinct) hd he anchor spectators hH
    _ = _ := rfl

/-- EXISTING actual-source successor, with the prior-kernel s-finiteness
and recursion discharged internally. The original first owner remains
anchored, without a substituted source law or changed atom presentation. -/
theorem lintegral_backwardPrefixKernel_succ_surface
    (kindEq : M.atomKind (schedule.atomAt index) = .C) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d) (spectators : Rest)
    {Q : Lines × NextHistory → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ partner : PhasePoint d, ∫⁻ history,
      Q (sourceTop anchor spectators partner, history)
        ∂backwardPrefixKernel schedule hpath presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) (sourceTop anchor spectators partner)) =
      ∫⁻ parameters, ∫⁻ past,
        Q ((surface epsilon anchor spectators parameters).2.2,
          surfaceAppend schedule hpath presentations index epsilon anchor spectators
            (parameters, past))
          ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
            (Nat.le_of_lt index.isLt) (surface epsilon anchor spectators parameters).2.1
          ∂FixedTopContactSurface.surfaceParameterMeasure epsilon anchor := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule hpath presentations epsilon
    index.val (Nat.le_of_lt index.isLt)
  have recursion : backwardPrefixKernel (d := d) schedule hpath presentations epsilon
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) =
      backwardPrefixSuccessor schedule hpath presentations index epsilon
        (backwardPrefixKernel schedule hpath presentations epsilon index.val
          (Nat.le_of_lt index.isLt)) :=
    backwardPrefixKernel_succ schedule hpath presentations epsilon index.val
      (Nat.succ_le_of_lt index.isLt)
  rw [recursion]
  exact lintegral_backwardPrefixSuccessor_surface schedule hpath presentations index
    (backwardPrefixKernel schedule hpath presentations epsilon index.val
      (Nat.le_of_lt index.isLt)) kindEq hd he anchor spectators hQ

end

end Boltzmann.Molecule.FixedFirstTopBackwardSurface
