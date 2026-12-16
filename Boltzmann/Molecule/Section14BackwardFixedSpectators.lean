module

public import Boltzmann.Molecule.Section14BackwardTwoTopAverage
public import Boltzmann.Molecule.Definition73FixedTopLiveLineSurface

/-!
# Proposition 14.2: retain every other original line pointwise

Lift the actual backward two-top C/O average through the existing original
two-line chart. Every complementary line, including a fixed root outside
those two lines, remains at its supplied phase point. The same measurable
test retains the full bottom-line configuration and signed time. This is a
pointwise spectator identity for the existing local kernels, not yet a
whole backward schedule or prescribed physical-flow identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory CollisionJointReversal LiveLineJointReversal FixedTopLiveLineSurface
open scoped ENNReal

noncomputable section

/-- Averaging the two selected free top phases cancels the C/O difference
while EVERY other original line remains fixed pointwise. -/
theorem section14_two_top_backward_fixed_spectators
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (first second : M.Line) (distinct : first ≠ second)
    (spectators : Spectators d first second)
    {Q : ℝ × Definition73LinePhaseConfiguration d M → ℝ≥0∞} (measurableQ : Measurable Q) :
    (∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ output, Q output
      ∂reverseCollisionLiveLineKernel first second distinct epsilon
        (topState first second distinct top.2 spectators top.1)) =
      ∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ output, Q output
        ∂forwardLiveLineKernel first second distinct .O epsilon
          (topState first second distinct top.2 spectators top.1) := by
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) first second distinct
  let pairTest : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞ :=
    fun output => Q (output.1, chart.symm (output.2, spectators))
  have pairMeasurable : Measurable pairTest :=
    measurableQ.comp (measurable_fst.prodMk
      (chart.symm.measurable.comp (measurable_snd.prodMk measurable_const)))
  have jointMeasurable : Measurable (fun output : LiveJoint d M => Q (output.1, output.2.1)) :=
    measurableQ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have reversePoint (top : PhasePoint d × PhasePoint d) :
      (∫⁻ output, Q output ∂reverseCollisionLiveLineKernel first second distinct epsilon
        (topState first second distinct top.2 spectators top.1)) =
      ∫⁻ output, pairTest output ∂reverseContactKernel d epsilon top := by
    exact lintegral_reverseLive_topState_eq_pair first second distinct epsilon top.2
      spectators top.1 jointMeasurable
  have overlapPoint (top : PhasePoint d × PhasePoint d) :
      (∫⁻ output, Q output ∂forwardLiveLineKernel first second distinct .O epsilon
        (topState first second distinct top.2 spectators top.1)) =
      ∫⁻ output, pairTest output ∂definition73RegularContactKernel d .O (epsilon, top) := by
    have readerMeasurable : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
        (output.1, Function.update
          (Function.update (topState first second distinct top.2 spectators top.1)
            first output.2.1) second output.2.2)) := by fun_prop
    rw [forwardLiveLineKernel_apply, topState_first, topState_second,
      lintegral_map measurableQ readerMeasurable]
    apply lintegral_congr
    intro output
    rw [topState_update_pair]
  calc
    _ = ∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ output, pairTest output
        ∂reverseContactKernel d epsilon top := lintegral_congr reversePoint
    _ = ∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ output, pairTest output
        ∂definition73RegularContactKernel d .O (epsilon, top) :=
      section14_two_top_backward_lintegral_eq hd positiveEpsilon pairMeasurable
    _ = _ := (lintegral_congr overlapPoint).symm

end

end Boltzmann.Molecule
