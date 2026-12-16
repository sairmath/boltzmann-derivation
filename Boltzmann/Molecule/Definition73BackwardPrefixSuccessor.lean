module

public import Boltzmann.Molecule.Definition73LiveLineJointReversal

/-!
# The actual backward growing-prefix successor kernel

Locked source: Definition 7.3, equations (7.3)--(7.4), and Remark 7.7.
At the next atom in the EXISTING schedule, both ordered owner lines come
from its actual branch presentation; their distinctness is derived from
the line-path certificate. A C step uses the genuine signed-time reverse
contact kernel; an O step uses its own unchanged-time overlap law.

The constructed successor first retains the current full live state,
draws the previous full live state and time from that real reverse step,
then draws the ENTIRE previous growing history from its supplied backward
kernel at precisely the recovered previous live state. Literal Fin.snoc
appends the ordered output pair read at the current actual owner lines,
followed by the same signed event time. Every original bottom coordinate
and every earlier output/time remain unchanged.

All semantic composition formulas require and use actual s-finiteness of
the supplied previous-history kernel. No Markovness, prescribed marginal,
live-support premise or desired joint equality is supplied. This module
constructs the successor and proves its exact fiber/Tonelli formulas only;
the actual-source graph induction and full recursive backward-prefix law
are separate. No fixed-bottom source disintegration, physical acceptance,
global source/cut equality or unrestricted Delta claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardPrefixSuccessor

open Classical MeasureTheory ProbabilityTheory LiveLineJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Pair" => PhasePoint d × PhasePoint d

/-- The ordered owners of the next atom's actual two bottom ports. -/
def actualBottomOwnerPair (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount) :
    M.Line × M.Line :=
  let presentation := presentations (schedule.atomAt index)
  (M.lineOfEdge (M.portEdge presentation.bottomFirst),
    M.lineOfEdge (M.portEdge presentation.bottomSecond))

/-- Distinctness comes from the actual two bottom ports and line-path
well-formedness; it is not an additional owner-separation hypothesis. -/
theorem actualBottomOwnerPair_distinct
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount) :
    (actualBottomOwnerPair schedule presentations index).1 ≠
      (actualBottomOwnerPair schedule presentations index).2 := by
  let presentation := presentations (schedule.atomAt index)
  let pair : M.BottomPortPair (schedule.atomAt index) :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  exact pair.lineOfPortEdge_ne hpath

/-- Read the next stored ordered phase pair at the SAME two original
line identities in the supplied current top configuration. -/
def actualTopOutputPair (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (top : Lines) : Pair :=
  (top (actualBottomOwnerPair schedule presentations index).1,
    top (actualBottomOwnerPair schedule presentations index).2)

theorem measurable_actualTopOutputPair (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount) :
    Measurable (actualTopOutputPair (d := d) schedule presentations index) :=
  (measurable_pi_apply (actualBottomOwnerPair schedule presentations index).1).prodMk
    (measurable_pi_apply (actualBottomOwnerPair schedule presentations index).2)

/-- Choose the actual reverse law by the next atom's original kind. C
uses genuine collision reversal; O retains its genuine overlap clock. -/
def actualReverseLiveKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) : Kernel Lines (ℝ × Lines) :=
  let owners := actualBottomOwnerPair schedule presentations index
  let distinct := actualBottomOwnerPair_distinct schedule hpath presentations index
  match M.atomKind (schedule.atomAt index) with
  | .C => reverseCollisionLiveLineKernel owners.1 owners.2 distinct epsilon
  | .O => forwardLiveLineKernel owners.1 owners.2 distinct .O epsilon

theorem actualReverseLiveKernel_of_C
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (kindEq : M.atomKind (schedule.atomAt index) = .C) :
    actualReverseLiveKernel (d := d) schedule hpath presentations index epsilon =
      reverseCollisionLiveLineKernel
        (actualBottomOwnerPair schedule presentations index).1
        (actualBottomOwnerPair schedule presentations index).2
        (actualBottomOwnerPair_distinct schedule hpath presentations index) epsilon := by
  simp only [actualReverseLiveKernel, kindEq]

theorem actualReverseLiveKernel_of_O
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (kindEq : M.atomKind (schedule.atomAt index) = .O) :
    actualReverseLiveKernel (d := d) schedule hpath presentations index epsilon =
      forwardLiveLineKernel
        (actualBottomOwnerPair schedule presentations index).1
        (actualBottomOwnerPair schedule presentations index).2
        (actualBottomOwnerPair_distinct schedule hpath presentations index) .O epsilon := by
  simp only [actualReverseLiveKernel, kindEq]

theorem isSFiniteKernel_actualReverseLiveKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) :
    IsSFiniteKernel (actualReverseLiveKernel (d := d)
      schedule hpath presentations index epsilon) := by
  cases kindEq : M.atomKind (schedule.atomAt index) with
  | C =>
    rw [actualReverseLiveKernel_of_C schedule hpath presentations index epsilon kindEq]
    exact isSFiniteKernel_reverseCollisionLiveLineKernel _ _ _ epsilon
  | O =>
    rw [actualReverseLiveKernel_of_O schedule hpath presentations index epsilon kindEq]
    exact isSFiniteKernel_forwardLiveLineKernel _ _ _ .O epsilon

/-- Preserve the whole earlier history, conditioned on the real previous
live state in `(current top,(time,previous live))`. -/
def predecessorHistoryKernel (index : Fin M.atomCount)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val)) :
    Kernel (Lines × (ℝ × Lines)) (Definition73GrowingHistoryPrefix d M index.val) :=
  previous.comap (fun pair : Lines × (ℝ × Lines) => pair.2.2)
    (measurable_snd.comp measurable_snd)

theorem predecessorHistoryKernel_apply (index : Fin M.atomCount)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val))
    (top : Lines) (time : ℝ) (past : Lines) :
    predecessorHistoryKernel index previous (top, (time, past)) = previous past := rfl

theorem isSFiniteKernel_predecessorHistoryKernel (index : Fin M.atomCount)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val))
    [IsSFiniteKernel previous] :
    IsSFiniteKernel (predecessorHistoryKernel index previous) := by
  unfold predecessorHistoryKernel
  infer_instance

/-- Append the actual top pair and SAME signed time to the complete
previous history; current top is retained explicitly in this reader. -/
def appendFromBackwardStep (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (pair : Lines × ((ℝ × Lines) × Definition73GrowingHistoryPrefix d M index.val)) :
    Definition73GrowingHistoryPrefix d M (index.val + 1) :=
  definition73GrowingHistoryAppend index.val
    (pair.2.2, (actualTopOutputPair schedule presentations index pair.1, pair.2.1.1))

theorem measurable_appendFromBackwardStep (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount) :
    Measurable (appendFromBackwardStep (d := d) schedule presentations index) :=
  (measurable_definition73GrowingHistoryAppend index.val).comp
    ((measurable_snd.comp measurable_snd).prodMk
      (((measurable_actualTopOutputPair schedule presentations index).comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_fst.comp measurable_snd))))

/-- Every original bottom coordinate is literally the original one in
the drawn old history; no bottom label is erased or replaced by live data. -/
theorem appendFromBackwardStep_bottom (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (pair : Lines × ((ℝ × Lines) × Definition73GrowingHistoryPrefix d M index.val)) :
    (appendFromBackwardStep schedule presentations index pair).1 = pair.2.2.1 := rfl

/-- The entire old output AND time at every visited index are unchanged. -/
theorem appendFromBackwardStep_past (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (pair : Lines × ((ℝ × Lines) × Definition73GrowingHistoryPrefix d M index.val))
    (earlier : Fin index.val) :
    (appendFromBackwardStep schedule presentations index pair).2 earlier.castSucc =
      pair.2.2.2 earlier := by
  simp only [appendFromBackwardStep, definition73GrowingHistoryAppend, Fin.snoc_castSucc]

/-- The new history entry uses the actual stored `(phase pair,time)`
order, with the selected real top pair and the exact reverse-step clock. -/
theorem appendFromBackwardStep_last (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (pair : Lines × ((ℝ × Lines) × Definition73GrowingHistoryPrefix d M index.val)) :
    (appendFromBackwardStep schedule presentations index pair).2 (Fin.last index.val) =
      (actualTopOutputPair schedule presentations index pair.1, pair.2.1.1) := by
  simp only [appendFromBackwardStep, definition73GrowingHistoryAppend, Fin.snoc_last]

/-- Concrete successor of a backward history kernel. Current top is
kept by the identity factor while the previous live state and full old
history are composed before literal append. Semantic formulas below prove
and use s-finiteness; no probability normalization is asserted. -/
def backwardPrefixSuccessor
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val)) :
    Kernel Lines (Definition73GrowingHistoryPrefix d M (index.val + 1)) :=
  ((Kernel.id : Kernel Lines Lines) ×ₖ
    (actualReverseLiveKernel schedule hpath presentations index epsilon ⊗ₖ
      predecessorHistoryKernel index previous)).map
        (appendFromBackwardStep schedule presentations index)

theorem isSFiniteKernel_backwardPrefixSuccessor
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val))
    [IsSFiniteKernel previous] :
    IsSFiniteKernel (backwardPrefixSuccessor schedule hpath presentations index epsilon previous) := by
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d)
    schedule hpath presentations index epsilon
  letI := isSFiniteKernel_predecessorHistoryKernel index previous
  unfold backwardPrefixSuccessor
  infer_instance

/-- Exact fiber formula retaining current top, previous live and full
old history before append. Both composition factors are genuinely s-finite. -/
theorem backwardPrefixSuccessor_apply
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val))
    [IsSFiniteKernel previous] (top : Lines) :
    backwardPrefixSuccessor schedule hpath presentations index epsilon previous top =
      ((actualReverseLiveKernel schedule hpath presentations index epsilon ⊗ₖ
        predecessorHistoryKernel index previous) top).map
          (fun pair => appendFromBackwardStep schedule presentations index (top, pair)) := by
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d)
    schedule hpath presentations index epsilon
  letI := isSFiniteKernel_predecessorHistoryKernel index previous
  rw [backwardPrefixSuccessor,
    Kernel.map_apply _ (measurable_appendFromBackwardStep schedule presentations index),
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (measurable_appendFromBackwardStep schedule presentations index)
      measurable_prodMk_left]
  rfl

/-- Exact SAME-Q iteration: the drawn old history is tested in full, and
the current top state remains an explicit argument. All previous bottom,
output and time dependence can occur in Q. -/
theorem lintegral_backwardPrefixSuccessor
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val))
    [IsSFiniteKernel previous] (top : Lines)
    {Q : Lines × Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ history, Q (top, history)
      ∂backwardPrefixSuccessor schedule hpath presentations index epsilon previous top) =
      ∫⁻ step, ∫⁻ past,
        Q (top, definition73GrowingHistoryAppend index.val
          (past, (actualTopOutputPair schedule presentations index top, step.1)))
        ∂previous step.2
        ∂actualReverseLiveKernel schedule hpath presentations index epsilon top := by
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d)
    schedule hpath presentations index epsilon
  letI := isSFiniteKernel_predecessorHistoryKernel index previous
  have hfixed : Measurable (fun history : Definition73GrowingHistoryPrefix d M (index.val + 1) =>
      Q (top, history)) := hQ.comp measurable_prodMk_left
  have hreader : Measurable (fun pair : (ℝ × Lines) ×
      Definition73GrowingHistoryPrefix d M index.val =>
        appendFromBackwardStep schedule presentations index (top, pair)) :=
    (measurable_appendFromBackwardStep schedule presentations index).comp measurable_prodMk_left
  rw [backwardPrefixSuccessor_apply, lintegral_map hfixed hreader]
  exact Kernel.lintegral_compProd _ _ _ (hfixed.comp hreader)

/-- The constructed native-live joint measure has exactly the displayed
reverse-step/whole-history integral. This is NOT yet an identification with
the forward source measure; that requires the separate actual graph induction. -/
theorem lintegral_nativeJoint_backwardPrefixSuccessor
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val))
    [IsSFiniteKernel previous]
    {Q : Lines × Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ pair, Q pair ∂((volume : Measure Lines) ⊗ₘ
      backwardPrefixSuccessor schedule hpath presentations index epsilon previous)) =
      ∫⁻ top : Lines, ∫⁻ step, ∫⁻ past,
        Q (top, definition73GrowingHistoryAppend index.val
          (past, (actualTopOutputPair schedule presentations index top, step.1)))
        ∂previous step.2
        ∂actualReverseLiveKernel schedule hpath presentations index epsilon top := by
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_backwardPrefixSuccessor
    schedule hpath presentations index epsilon previous
  rw [Measure.lintegral_compProd hQ]
  apply lintegral_congr
  intro top
  exact lintegral_backwardPrefixSuccessor
    schedule hpath presentations index epsilon previous top hQ

end

end Boltzmann.Molecule.BackwardPrefixSuccessor
