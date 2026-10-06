module

public import Boltzmann.Estimates.Prop1217ActualOConditionalRest
public import Boltzmann.Estimates.Prop1217ActualIntermediateOOutput
public import Boltzmann.Molecule.ActualNativeOneFixedOInsertion

/-!
# Native O insertion is the actual conditional original source

The existing actualOJointRest is identified pointwise, at every strict
ordered O output, with the genuine next-prefix/future conditional kernel.
At the full original suffix its exact count and raw-state charts identify
the SAME rest with intermediateRegularStateKernel. The original joint Q,
all spectators, both histories, signed clocks and actual fiber mass remain.

This supplies a source law for the existing one-fixed native O insertion.
It does not replace the remaining correlated complement by an independent
fixed-tail native law, or assert the global estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open BackwardPrefixSuccessor BackwardPrefixFutureJoint FixedTopLiveLineSurface
open ActualNativeOneFixedOInsertion IntermediateRegularSource RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (p : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Next" => Definition73GrowingHistoryPrefix d M (index.val + 1)
local notation "owners" => actualBottomOwnerPair schedule p index
local notation "distinct" => actualBottomOwnerPair_distinct schedule hpath p index
local notation "Rest" => Spectators d (Prod.snd owners) (Prod.fst owners)
local notation "Top" => topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)

private theorem top_pair (spectators : Rest) (pair : PhasePoint d × PhasePoint d) :
    actualTopOutputPair schedule p index (Top pair.1 spectators pair.2) = pair := by
  exact Prod.ext (topState_second _ _ _ _ _ _) (topState_first _ _ _ _ _ _)

/-- The literal native insertion's joint test is integrated against the
actual conditional past/future source, at EACH strict ordered output. -/
theorem q1217_actual_native_O_rest_joint
    (kind : M.atomKind (schedule.atomAt index) = .O)
    (epsilon : ℝ) (remaining : ℕ)
    (bound : (index.val + 1) + remaining ≤ M.atomCount)
    (spectators : Rest) (slot : Fin 2) (output : Definition73LocalPhaseTimeOutput d)
    (strict : (orientOutput slot output).2 ∈ definition73IncomingTimes
      ((orientOutput slot output).1.1.1 - (orientOutput slot output).1.2.1)
      ((orientOutput slot output).1.1.2 - (orientOutput slot output).1.2.2))
    (radius : ‖(orientOutput slot output).1.1.1 - (orientOutput slot output).1.2.1 +
      (orientOutput slot output).2 •
        ((orientOutput slot output).1.1.2 - (orientOutput slot output).1.2.2)‖ = epsilon)
    {Q : Lines × (Next × Definition73GrowingHistoryPrefix d M
      ((index.val + 1) + remaining)) → ℝ≥0∞} (hQ : Measurable Q) :
    actualOJointRest schedule hpath p index epsilon remaining bound spectators slot Q output =
      let live := Top (orientOutput slot output).1.1 spectators (orientOutput slot output).1.2
      ∫⁻ pair, Q (live, pair) ∂backwardPrefixFutureKernel schedule hpath p epsilon
        (index.val + 1) remaining bound live := by
  let ordered := orientOutput slot output
  let live := Top ordered.1.1 spectators ordered.1.2
  have pair : actualTopOutputPair schedule p index live = ordered.1 :=
    top_pair schedule hpath p index spectators ordered.1
  have contactTime : ordered.2 ∈ definition73IncomingTimes
      ((actualTopOutputPair schedule p index live).1.1 -
        (actualTopOutputPair schedule p index live).2.1)
      ((actualTopOutputPair schedule p index live).1.2 -
        (actualTopOutputPair schedule p index live).2.2) := by rwa [pair]
  have contactRadius : ‖(actualTopOutputPair schedule p index live).1.1 -
      (actualTopOutputPair schedule p index live).2.1 + ordered.2 •
        ((actualTopOutputPair schedule p index live).1.2 -
          (actualTopOutputPair schedule p index live).2.2)‖ = epsilon := by rwa [pair]
  have htest : Measurable (fun pair : Next × Definition73GrowingHistoryPrefix d M
      ((index.val + 1) + remaining) => Q (live, pair)) :=
    hQ.comp measurable_prodMk_left
  have law := q1217_actual_O_conditional_rest schedule hpath p index kind epsilon ordered.2
    live contactTime contactRadius remaining bound htest
  dsimp only [Function.comp_apply] at law
  rw [pair] at law
  exact law.symm

/-- At the COMPLETE original suffix, the native O rest is exactly the
independently constructed original-state conditional source, with no
normalization or assumed equality of source measures. -/
theorem q1217_actual_native_O_rest_source
    (kind : M.atomKind (schedule.atomAt index) = .O)
    (epsilon : ℝ) (spectators : Rest) (slot : Fin 2)
    (output : Definition73LocalPhaseTimeOutput d)
    (strict : (orientOutput slot output).2 ∈ definition73IncomingTimes
      ((orientOutput slot output).1.1.1 - (orientOutput slot output).1.2.1)
      ((orientOutput slot output).1.1.2 - (orientOutput slot output).1.2.2))
    (radius : ‖(orientOutput slot output).1.1.1 - (orientOutput slot output).1.2.1 +
      (orientOutput slot output).2 •
        ((orientOutput slot output).1.1.2 - (orientOutput slot output).1.2.2)‖ = epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let hstart := Nat.succ_le_of_lt index.isLt
    let countChart := terminalSuffixHistoryEquiv (d := d) (M := M) (index.val + 1) hstart
    let rawChart := terminalStateMeasurableEquiv (d := d) schedule hpath p
    let live := Top (orientOutput slot output).1.1 spectators (orientOutput slot output).1.2
    actualOJointRest schedule hpath p index epsilon (M.atomCount - (index.val + 1))
      (by omega) spectators slot (fun point => Q (rawChart (countChart point.2.2))) output =
        ∫⁻ state, Q state ∂intermediateRegularStateKernel schedule hpath p epsilon
          (index.val + 1) hstart live := by
  let hstart := Nat.succ_le_of_lt index.isLt
  let countChart := terminalSuffixHistoryEquiv (d := d) (M := M) (index.val + 1) hstart
  let rawChart := terminalStateMeasurableEquiv (d := d) schedule hpath p
  have hterminal : Measurable (fun history => Q (rawChart history)) :=
    hQ.comp rawChart.measurable
  have hcount : Measurable (fun history => Q (rawChart (countChart history))) :=
    hterminal.comp countChart.measurable
  have hjoint : Measurable (fun point : Lines ×
      (Next × Definition73GrowingHistoryPrefix d M
        ((index.val + 1) + (M.atomCount - (index.val + 1)))) =>
      Q (rawChart (countChart point.2.2))) :=
    hcount.comp (measurable_snd.comp measurable_snd)
  dsimp only
  rw [q1217_actual_native_O_rest_joint schedule hpath p index kind epsilon
    (M.atomCount - (index.val + 1)) (by omega) spectators slot output strict radius hjoint,
    intermediateRegularStateKernel, Kernel.map_apply _ rawChart.measurable,
    lintegral_map hQ rawChart.measurable,
    intermediateTerminalHistoryKernel, Kernel.map_apply _ countChart.measurable,
    lintegral_map hterminal countChart.measurable, Kernel.map_apply _ measurable_snd,
    lintegral_map hcount measurable_snd]

end

end Boltzmann.HardSphere
