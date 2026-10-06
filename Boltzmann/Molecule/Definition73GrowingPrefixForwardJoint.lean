module

public import Boltzmann.Molecule.Definition73GrowingStepJointGraph
public import Boltzmann.Molecule.Definition73BackwardPrefixBase

/-!
# Exact forward-prefix joint induction step

The prefix measure is exactly the existing growing-prefix kernel bound to
the native volume on ALL original bottom labels. Its zero and successor
laws are obtained from that existing recursion, not from an alternative
live-state source. S-finiteness is derived without normalizing local fibers.

Given a legitimate previous-prefix JOINT induction identity, the actual
next-prefix integral is transported to native all-line volume, the entire
backward history fiber, and the genuine forward local kernel. The SAME
test retains the complete next history alongside the actual next live
configuration. No history-support, independent-history, marginal-only or
Markov premise is used. The only joint identity assumed here is the
previous-stage induction premise; no final-stage identity is postulated.

All real radii, natural dimensions, original bottom labels and spectator
lines are retained. This is a forward induction interface, not backward
recursion, physical-source acceptance, unrestricted Delta or cut gluing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GrowingPrefixForwardJoint

open Classical MeasureTheory ProbabilityTheory LiveLineJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M

/-- The EXISTING actual prefix law with its original all-bottom-volume
source. In particular no live-volume marginal is part of the definition. -/
def actualPrefixMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    Measure (Definition73GrowingHistoryPrefix d M count) :=
  (schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon count hcount) ∘ₘ
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))

/-- At zero the exact source is the already verified C578 source, with
the identical original bottom carrier and unique empty output history. -/
theorem actualPrefixMeasure_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (hzero : 0 ≤ M.atomCount) :
    actualPrefixMeasure (d := d) schedule hpath presentations epsilon 0 hzero =
      BackwardPrefixBase.actualZeroHistoryMeasure
        schedule hpath presentations epsilon hzero := rfl

/-- S-finiteness follows from native original-bottom volume and the
existing actual growing-prefix kernel, not from a putative density. -/
theorem sFinite_actualPrefixMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    SFinite (actualPrefixMeasure (d := d)
      schedule hpath presentations epsilon count hcount) := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    change SigmaFinite (Measure.pi fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  letI := schedule.isSFiniteKernel_definition73GrowingHistoryPrefixKernel
    (d := d) hpath presentations epsilon count hcount
  unfold actualPrefixMeasure
  infer_instance

/-- The next exact source measure is obtained by applying the actual
one-step kernel to the preceding exact source measure. -/
theorem actualPrefixMeasure_succ
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    actualPrefixMeasure (d := d) schedule hpath presentations epsilon
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) =
      schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon ∘ₘ
        actualPrefixMeasure schedule hpath presentations epsilon index.val
          (Nat.le_of_lt index.isLt) := by
  unfold actualPrefixMeasure
  rw [schedule.definition73GrowingHistoryPrefixKernel_succ, Measure.comp_assoc]

/-- Integrate the genuine forward transition while keeping the entire old
history in the appended new-history test. The two owners are retained as
actual line labels; no old coordinate or event time is discarded. -/
def forwardHistoryTest (first second : M.Line) (count : ℕ)
    (forward : Kernel Lines (ℝ × Lines))
    (Q : Lines × Definition73GrowingHistoryPrefix d M (count + 1) → ℝ≥0∞)
    (pair : Lines × Definition73GrowingHistoryPrefix d M count) : ℝ≥0∞ :=
  ∫⁻ output, Q (output.2, definition73GrowingHistoryAppend count
    (pair.2, ((output.2 first, output.2 second), output.1))) ∂forward pair.1

/-- Joint measurability of the full-history test is derived from the
actual append map and s-finiteness of the genuine forward kernel. -/
theorem measurable_forwardHistoryTest (first second : M.Line) (count : ℕ)
    (forward : Kernel Lines (ℝ × Lines)) [IsSFiniteKernel forward]
    {Q : Lines × Definition73GrowingHistoryPrefix d M (count + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (forwardHistoryTest first second count forward Q) := by
  have hcoordinates : Measurable
      (fun p : (Lines × Definition73GrowingHistoryPrefix d M count) × (ℝ × Lines) =>
        (p.1.2, ((p.2.2 first, p.2.2 second), p.2.1))) := by fun_prop
  have hreader : Measurable
      (fun p : (Lines × Definition73GrowingHistoryPrefix d M count) × (ℝ × Lines) =>
        (p.2.2, definition73GrowingHistoryAppend count
          (p.1.2, ((p.2.2 first, p.2.2 second), p.2.1)))) :=
    (measurable_snd.comp measurable_snd).prodMk
      ((measurable_definition73GrowingHistoryAppend count).comp hcoordinates)
  exact (hQ.comp hreader).lintegral_kernel_prod_right'
    (κ := forward.comap
      (fun pair : Lines × Definition73GrowingHistoryPrefix d M count => pair.1)
      measurable_fst)

/-- Exact SAME-test forward step under the previous-stage JOINT induction
premise. The right side retains ALL old history inside the actual local
forward transition; it is not a marginal-only substitution by volume. -/
theorem lintegral_actualPrefixMeasure_succ_of_joint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ)
    (B : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val)) [IsSFiniteKernel B]
    (hjoint :
      (actualPrefixMeasure (d := d) schedule hpath presentations epsilon index.val
        (Nat.le_of_lt index.isLt)).map
          (fun history =>
            (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
              (Nat.le_of_lt index.isLt) history, history)) =
        (volume : Measure Lines) ⊗ₘ B)
    {Q : Lines × Definition73GrowingHistoryPrefix d M (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let presentation := presentations (schedule.atomAt index)
    let first := M.lineOfEdge (M.portEdge presentation.bottomFirst)
    let second := M.lineOfEdge (M.portEdge presentation.bottomSecond)
    let pair : M.BottomPortPair (schedule.atomAt index) :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    (∫⁻ later, Q
        (schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) later, later)
        ∂actualPrefixMeasure schedule hpath presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt)) =
      ∫⁻ previous : Lines, ∫⁻ history, ∫⁻ output,
        Q (output.2, definition73GrowingHistoryAppend index.val
          (history, ((output.2 first, output.2 second), output.1)))
          ∂forwardLiveLineKernel first second (pair.lineOfPortEdge_ne hpath)
            (M.atomKind (schedule.atomAt index)) epsilon previous
          ∂B previous := by
  dsimp only
  let presentation := presentations (schedule.atomAt index)
  let first := M.lineOfEdge (M.portEdge presentation.bottomFirst)
  let second := M.lineOfEdge (M.portEdge presentation.bottomSecond)
  let pair : M.BottomPortPair (schedule.atomAt index) :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  let forward := forwardLiveLineKernel (d := d) first second (pair.lineOfPortEdge_ne hpath)
    (M.atomKind (schedule.atomAt index)) epsilon
  letI : IsSFiniteKernel forward := isSFiniteKernel_forwardLiveLineKernel
    first second (pair.lineOfPortEdge_ne hpath) (M.atomKind (schedule.atomAt index)) epsilon
  letI : SigmaFinite (volume : Measure Lines) := by
    change SigmaFinite (Measure.pi fun _ : M.Line => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  let oldGraph := fun history : Definition73GrowingHistoryPrefix d M index.val =>
    (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
      (Nat.le_of_lt index.isLt) history, history)
  let newGraph := fun history : Definition73GrowingHistoryPrefix d M (index.val + 1) =>
    (schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
      (Nat.succ_le_of_lt index.isLt) history, history)
  have hold : Measurable oldGraph :=
    (schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations index.val (Nat.le_of_lt index.isLt)).prodMk measurable_id
  have hnew : Measurable newGraph :=
    (schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations (index.val + 1) (Nat.succ_le_of_lt index.isLt)).prodMk measurable_id
  let test := forwardHistoryTest first second index.val forward Q
  have htest : Measurable test :=
    measurable_forwardHistoryTest first second index.val forward hQ
  calc
    _ = ∫⁻ history, ∫⁻ later, Q (newGraph later)
        ∂schedule.definition73GrowingHistoryStepKernel hpath presentations index epsilon history
        ∂actualPrefixMeasure schedule hpath presentations epsilon index.val
          (Nat.le_of_lt index.isLt) := by
      rw [actualPrefixMeasure_succ]
      exact Measure.lintegral_bind
        (schedule.definition73GrowingHistoryStepKernel
          hpath presentations index epsilon).aemeasurable (hQ.comp hnew).aemeasurable
    _ = ∫⁻ history, test (oldGraph history)
        ∂actualPrefixMeasure schedule hpath presentations epsilon index.val
          (Nat.le_of_lt index.isLt) := by
      apply lintegral_congr
      intro history
      have happend : Measurable
          (fun output : ℝ × Lines =>
            (output.2, definition73GrowingHistoryAppend index.val
              (history, ((output.2 first, output.2 second), output.1)))) := by
        have hcoordinates : Measurable (fun output : ℝ × Lines =>
            (history, ((output.2 first, output.2 second), output.1))) := by fun_prop
        exact measurable_snd.prodMk
          ((measurable_definition73GrowingHistoryAppend index.val).comp hcoordinates)
      calc
        _ = ∫⁻ point, Q point
            ∂(schedule.definition73GrowingHistoryStepKernel
              hpath presentations index epsilon history).map newGraph :=
          (lintegral_map hQ hnew).symm
        _ = ∫⁻ point, Q point
            ∂(forward (oldGraph history).1).map
              (fun output : ℝ × Lines =>
                (output.2, definition73GrowingHistoryAppend index.val
                  (history, ((output.2 first, output.2 second), output.1)))) := by
          rw [schedule.growingHistoryStep_joint_eq_forwardLive
            hpath presentations index epsilon history]
        _ = test (oldGraph history) := lintegral_map hQ happend
    _ = ∫⁻ point, test point
        ∂(actualPrefixMeasure schedule hpath presentations epsilon index.val
          (Nat.le_of_lt index.isLt)).map oldGraph := (lintegral_map htest hold).symm
    _ = ∫⁻ point, test point ∂((volume : Measure Lines) ⊗ₘ B) := by rw [hjoint]
    _ = _ := Measure.lintegral_compProd htest

end

end Boltzmann.Molecule.GrowingPrefixForwardJoint
