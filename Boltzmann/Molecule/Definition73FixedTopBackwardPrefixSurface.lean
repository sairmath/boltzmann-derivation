module

public import Boltzmann.Molecule.Definition73FixedTopLiveLineSurface
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint

/-!
# The actual backward-history successor in fixed-top surface coordinates

At an ACTUAL scheduled C atom, use its original bottom-port owner lines and
their derived distinctness. Fix the second actual top phase and every
spectator phase pointwise, integrating only the first top phase against
native volume. the actual live-line chart's genuine contact-surface representation is composed
with the ENTIRE preceding history kernel at precisely the recovered full
past line configuration. The current full top, every original bottom label,
every past output/time, and the new actual output and signed time remain.

At an arbitrary prefix index, these top-line phases are the actual LOCAL
upper/intermediate phases of that scheduled atom. They are not identified
with the molecule's global fixed top-end variables when future atoms remain.
A terminal or separate actual-endpoint bridge is needed for that use.

The final result instantiates the preceding kernel with the EXISTING
backwardPrefixKernel and identifies the successor through its proved
recursion. No previous marginal, reconstruction equality, live-support
certificate, Markov bound, independent source input, or desired measure
identity is assumed. Count-zero preceding histories require no exception.
Mixed prescribed bottom/top kernels, unrestricted Delta and the complete
cut/star operator remain outside this actual-source consumer. No global-end
identification is assumed or claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedTopBackwardPrefixSurface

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
local notation "Rest" => FixedTopLiveLineSurface.Spectators d owners.1 owners.2
local notation "sourceTop" => FixedTopLiveLineSurface.topState owners.1 owners.2 distinct
local notation "surface" =>
  FixedTopLiveLineSurface.surfaceLiveDecoder owners.1 owners.2 distinct

/-- The next actual stored output pair is exactly the original ordered
surface top pair. Actual owner identities and serial order are preserved. -/
theorem surfaceTopOutputPair (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    actualTopOutputPair schedule presentations index
        (surface epsilon anchor spectators parameters).2.2 =
      surfacePhasePair parameters.2.2 parameters.2.1
        (parameters.1, anchor.2) anchor.1 := by
  apply Prod.ext
  · exact FixedTopLiveLineSurface.surfaceLiveDecoder_topFirst
      owners.1 owners.2 distinct epsilon anchor spectators parameters
  · exact FixedTopLiveLineSurface.surfaceLiveDecoder_topSecond
      owners.1 owners.2 distinct epsilon anchor spectators parameters

/-- Append the SAME actual output pair and SAME original time to the full
drawn prior history. The old history is not replaced by its live marginal. -/
def surfaceAppend (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (point : FixedTopContactSurface.SurfaceParameters d × History) : NextHistory :=
  definition73GrowingHistoryAppend index.val
    (point.2, (actualTopOutputPair schedule presentations index
      (surface epsilon anchor spectators point.1).2.2,
      (surface epsilon anchor spectators point.1).1))

theorem measurable_surfaceAppend (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest) :
    Measurable (surfaceAppend schedule hpath presentations index epsilon anchor spectators) := by
  have hsurface := FixedTopLiveLineSurface.measurable_surfaceLiveDecoder
    owners.1 owners.2 distinct epsilon anchor spectators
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

/-- Both the old ordered output and its real time are retained at every
earlier schedule position, including the vacuous zero-history case. -/
theorem surfaceAppend_past (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History)
    (earlier : Fin index.val) :
    (surfaceAppend schedule hpath presentations index epsilon anchor spectators
      (parameters, past)).2 earlier.castSucc = past.2 earlier := by
  simp only [surfaceAppend, definition73GrowingHistoryAppend, Fin.snoc_castSucc]

/-- The appended entry is the literal ordered original top pair and
unmodified signed time, not an inferred agreement of final states. -/
theorem surfaceAppend_last (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) (past : History) :
    (surfaceAppend schedule hpath presentations index epsilon anchor spectators
      (parameters, past)).2 (Fin.last index.val) =
        (surfacePhasePair parameters.2.2 parameters.2.1
          (parameters.1, anchor.2) anchor.1, parameters.2.1) := by
  simp only [surfaceAppend, definition73GrowingHistoryAppend, Fin.snoc_last,
    FixedTopLiveLineSurface.surfaceLiveDecoder_time]
  exact congrArg (fun pair => (pair, parameters.2.1))
    (surfaceTopOutputPair schedule hpath presentations index epsilon anchor spectators parameters)

/-- Actual successor surface identity before the concrete prior-kernel
instantiation. S-finiteness is sufficient and no marginal law is supplied.
The current full top and complete successor history remain in the SAME Q. -/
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
          ∂LiveLineJointReversal.reverseCollisionLiveLineKernel owners.1 owners.2 distinct epsilon
            (sourceTop anchor spectators partner) := by
      apply lintegral_congr
      intro partner
      rw [lintegral_backwardPrefixSuccessor schedule hpath presentations index epsilon
        previous (sourceTop anchor spectators partner) hQ,
        actualReverseLiveKernel_of_C schedule hpath presentations index epsilon kindEq]
      rfl
    _ = ∫⁻ parameters, H (surface epsilon anchor spectators parameters)
        ∂FixedTopContactSurface.surfaceParameterMeasure epsilon anchor :=
      FixedTopLiveLineSurface.lintegral_reverseLive_fixedSpectators_surface
        owners.1 owners.2 distinct hd he anchor spectators hH
    _ = _ := rfl

/-- Concrete actual-source consumer: the previous kernel is the EXISTING
finite backward recursion and the left side is its EXISTING next prefix.
Its s-finiteness and successor identity are proved, not caller premises. -/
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

end Boltzmann.Molecule.FixedTopBackwardPrefixSurface
