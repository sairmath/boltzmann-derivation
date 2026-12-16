module

public import Boltzmann.Molecule.Definition73ReverseContactSupport
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Every actual reverse live step satisfies its original forward contact law

The local EVERY-top reverse C support is transported through the genuine
two-owner live-line update. The recovered incoming pair is read from those
SAME ordered original owners in the complete previous live configuration;
the signed time is the actual stored first coordinate. No spectator line
is discarded. The O branch instead uses its actual unchanged-clock forward
overlap kernel: its complete live configuration is unchanged on support.

The scheduled consumer uses the existing actualBottomOwnerPair and
actualTopOutputPair, with owner distinctness derived by the existing line
path theorem. Its full forward-contact conjunction, and actual forward
phase/time Dirac evaluation, hold under EACH supplied top fiber. Positive
radius is needed only in the C branch; no positive dimension, nonzero
fiber, external-volume exceptional set, or probability normalization is
assumed. These are local support inputs for the backward-prefix induction,
not a claim that its entire history or the fixed-end operator is closed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReverseLiveContactSupport

open Classical MeasureTheory ProbabilityTheory
open LiveLineJointReversal BackwardPrefixSuccessor BackwardPrefixReadback
open ReverseContactSupport
open scoped ENNReal ProbabilityTheory InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Pair" => PhasePoint d × PhasePoint d

private theorem measurableSet_liveForwardContact
    (first second : M.Line) (kind : AtomKind) (epsilon : ℝ) (top : Lines) :
    MeasurableSet {step : ℝ × Lines |
      let incoming := (step.2 first, step.2 second)
      step.1 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
        ‖incoming.1.1 - incoming.2.1 + step.1 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
          (top first, top second) = definition73SerialOutput kind epsilon (step.1, incoming)} := by
  have hincoming : Measurable (fun step : ℝ × Lines => (step.2 first, step.2 second)) :=
    ((measurable_pi_apply first).comp measurable_snd).prodMk
      ((measurable_pi_apply second).comp measurable_snd)
  have hposition := hincoming.fst.fst.sub hincoming.snd.fst
  have hvelocity := hincoming.fst.snd.sub hincoming.snd.snd
  have hseparation := hposition.add (measurable_fst.smul hvelocity)
  have hcoefficient : Measurable (fun step : ℝ × Lines =>
      ⟪(step.2 first).2 - (step.2 second).2,
        (step.2 first).1 - (step.2 second).1 +
          step.1 • ((step.2 first).2 - (step.2 second).2)⟫_ℝ) :=
    hvelocity.inner hseparation
  have hserial := (continuous_definition73SerialOutput kind epsilon).measurable.comp
    (measurable_fst.prodMk hincoming)
  exact (measurableSet_lt hcoefficient measurable_const).inter
    ((measurableSet_eq_fun hseparation.norm measurable_const).inter
      (measurableSet_eq_fun measurable_const hserial))

/-- At EACH supplied top, the genuine reverse C live step recovers a
forward incoming pair on the SAME ordered owners and the SAME signed time.
The serial output is precisely the original top pair, in original order. -/
theorem ae_reverseCollisionLiveLineKernel_forward_support
    (first second : M.Line) (distinct : first ≠ second)
    {epsilon : ℝ} (he : 0 < epsilon) (top : Lines) :
    ∀ᵐ step ∂reverseCollisionLiveLineKernel first second distinct epsilon top,
      let incoming := (step.2 first, step.2 second)
      step.1 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
        ‖incoming.1.1 - incoming.2.1 + step.1 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
          (top first, top second) = definition73SerialOutput .C epsilon (step.1, incoming) := by
  have hwrite : Measurable (fun output : ℝ × Pair =>
      (output.1, Function.update (Function.update top first output.2.1) second output.2.2)) := by
    fun_prop
  rw [reverseCollisionLiveLineKernel_apply]
  apply (ae_map_iff hwrite.aemeasurable
    (measurableSet_liveForwardContact first second .C epsilon top)).mpr
  filter_upwards [ae_reverseContactKernel_forward_support he (top first, top second)]
    with output houtput
  change (fun incoming : Pair =>
    output.1 ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
      ‖incoming.1.1 - incoming.2.1 + output.1 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
        (top first, top second) = definition73SerialOutput .C epsilon (output.1, incoming))
    ((Function.update (Function.update top first output.2.1) second output.2.2) first,
      (Function.update (Function.update top first output.2.1) second output.2.2) second)
  rw [update_pair first second distinct top output.2]
  exact ⟨houtput.1, houtput.2.1, houtput.2.2.symm⟩

/-- O keeps the WHOLE live configuration and original signed clock. Its
strict incoming/radial support comes from its actual overlap contact law,
not the C time-reversal construction. All real radii are allowed. -/
theorem ae_forwardOverlapLiveLineKernel_unchanged_support
    (first second : M.Line) (distinct : first ≠ second)
    (epsilon : ℝ) (top : Lines) :
    ∀ᵐ step ∂forwardLiveLineKernel first second distinct .O epsilon top,
      step.2 = top ∧
        (let incoming := (step.2 first, step.2 second);
          step.1 ∈ definition73IncomingTimes
              (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
            ‖incoming.1.1 - incoming.2.1 + step.1 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
              (top first, top second) =
                definition73SerialOutput .O epsilon (step.1, incoming)) := by
  have hwrite : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      (output.2, Function.update (Function.update top first output.1.1) second output.1.2)) := by
    fun_prop
  have hsupport : MeasurableSet {step : ℝ × Lines |
      step.2 = top ∧
        (let incoming := (step.2 first, step.2 second);
          step.1 ∈ definition73IncomingTimes
              (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
            ‖incoming.1.1 - incoming.2.1 + step.1 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
              (top first, top second) =
                definition73SerialOutput .O epsilon (step.1, incoming))} :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      (measurableSet_liveForwardContact first second .O epsilon top)
  rw [forwardLiveLineKernel_apply_phaseTime]
  apply (ae_map_iff hwrite.aemeasurable hsupport).mpr
  filter_upwards [ae_definition73PhaseTimeRegularContactKernel_support
    .O epsilon (top first, top second)] with output houtput
  have hpair : output.1 = (top first, top second) := by
    simpa only [definition73SerialOutput] using houtput.2.2
  have unchanged :
      Function.update (Function.update top first output.1.1) second output.1.2 = top := by
    rw [hpair]
    simp only [Function.update_eq_self]
  change (Function.update (Function.update top first output.1.1) second output.1.2) = top ∧ _
  rw [unchanged]
  exact ⟨rfl, houtput.1, houtput.2.1, rfl⟩

/-- The actual scheduled reverse step, in either original atom kind,
satisfies the literal forward-contact conjunction at its actual recovered
incoming owner pair. Positivity is used ONLY when that kind is C. -/
theorem ae_actualReverseLiveKernel_forward_support
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (hC : M.atomKind (schedule.atomAt index) = .C → 0 < epsilon)
    (top : Lines) :
    ∀ᵐ step ∂actualReverseLiveKernel schedule hpath presentations index epsilon top,
      let incoming := actualTopOutputPair schedule presentations index step.2
      step.1 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
        ‖incoming.1.1 - incoming.2.1 + step.1 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
          actualTopOutputPair schedule presentations index top =
            definition73SerialOutput (M.atomKind (schedule.atomAt index)) epsilon
              (step.1, incoming) := by
  cases kindEq : M.atomKind (schedule.atomAt index) with
  | C =>
    rw [actualReverseLiveKernel_of_C schedule hpath presentations index epsilon kindEq]
    simpa only [kindEq, actualTopOutputPair] using
      ae_reverseCollisionLiveLineKernel_forward_support
        (actualBottomOwnerPair schedule presentations index).1
        (actualBottomOwnerPair schedule presentations index).2
        (actualBottomOwnerPair_distinct schedule hpath presentations index) (hC kindEq) top
  | O =>
    rw [actualReverseLiveKernel_of_O schedule hpath presentations index epsilon kindEq]
    have hoverlap := ae_forwardOverlapLiveLineKernel_unchanged_support
      (actualBottomOwnerPair schedule presentations index).1
      (actualBottomOwnerPair schedule presentations index).2
      (actualBottomOwnerPair_distinct schedule hpath presentations index) epsilon top
    filter_upwards [hoverlap] with step hstep
    simpa only [kindEq, actualTopOutputPair] using hstep.2

/-- The actual forward phase/time kernel evaluated at the recovered
incoming pair gives the exact originally supplied top output and signed
clock. This is its genuine contact Dirac law, not an imposed inverse. -/
theorem ae_actualReverseLiveKernel_forwardPhaseTimeKernel_eq_dirac
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (hC : M.atomKind (schedule.atomAt index) = .C → 0 < epsilon)
    (top : Lines) :
    ∀ᵐ step ∂actualReverseLiveKernel schedule hpath presentations index epsilon top,
      definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt index))
          (epsilon, actualTopOutputPair schedule presentations index step.2) =
        Measure.dirac (actualTopOutputPair schedule presentations index top, step.1) := by
  filter_upwards [ae_actualReverseLiveKernel_forward_support
    schedule hpath presentations index epsilon hC top] with step hstep
  rw [definition73PhaseTimeRegularContactKernel_eq_dirac
    (M.atomKind (schedule.atomAt index))
    (actualTopOutputPair schedule presentations index step.2) hstep.1 hstep.2.1,
    ← hstep.2.2]

/-- The SAME actual step simultaneously has original forward contact and
preserves every complementary original line. No marginal forgets the
complete previous live configuration or any spectator. -/
theorem ae_actualReverseLiveKernel_forward_support_and_spectators
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (hC : M.atomKind (schedule.atomAt index) = .C → 0 < epsilon)
    (top : Lines) :
    ∀ᵐ step ∂actualReverseLiveKernel schedule hpath presentations index epsilon top,
      (let incoming := actualTopOutputPair schedule presentations index step.2;
        step.1 ∈ definition73IncomingTimes
            (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
          ‖incoming.1.1 - incoming.2.1 + step.1 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
            actualTopOutputPair schedule presentations index top =
              definition73SerialOutput (M.atomKind (schedule.atomAt index)) epsilon
                (step.1, incoming)) ∧
        ∀ line : M.Line,
          line ≠ (actualBottomOwnerPair schedule presentations index).1 →
          line ≠ (actualBottomOwnerPair schedule presentations index).2 →
          step.2 line = top line := by
  filter_upwards [ae_actualReverseLiveKernel_forward_support
      schedule hpath presentations index epsilon hC top,
    ae_actualReverseLiveKernel_restore schedule hpath presentations index epsilon top]
      with step hcontact hrestore
  refine ⟨hcontact, ?_⟩
  intro line hfirst hsecond
  simpa only [restoreOwnerPair, Function.update_of_ne hsecond, Function.update_of_ne hfirst]
    using congrFun hrestore line

end

end Boltzmann.Molecule.ReverseLiveContactSupport
