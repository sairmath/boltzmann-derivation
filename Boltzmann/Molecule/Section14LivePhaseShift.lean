module

public import Boltzmann.Molecule.Section14LocalKernelShift
public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor

/-!
# The actual live-line laws under a common root phase translation

The existing local C/O source laws commute with the actual two-line writes,
including every spectator particle and unchanged signed clocks. The reverse
step uses the original atom kind. This supplies the recursion step for the
fixed-root localization required before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory LiveLineJointReversal BackwardPrefixSuccessor
open Section14LocalKernelShift

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private def shiftedLines (offset : PhasePoint d) (input : Definition73LinePhaseConfiguration d M) :=
  fun line => (· + offset) (input line)

private def shiftedOutput (offset : PhasePoint d) (output : ℝ × Definition73LinePhaseConfiguration d M) :=
  (output.1, shiftedLines offset output.2)

private def shiftedPairOutput (offset : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d)) :=
  (output.1,
    ((· + offset) output.2.1, (· + offset) output.2.2))

private def writePair (first second : M.Line) (input : Definition73LinePhaseConfiguration d M)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :=
  (output.1, Function.update (Function.update input first output.2.1) second output.2.2)

private theorem measurable_shiftedOutput (offset : PhasePoint d) :
    Measurable (shiftedOutput (d := d) (M := M) offset) := by
  unfold shiftedOutput shiftedLines
  fun_prop

private theorem measurable_shiftedPairOutput (offset : PhasePoint d) :
    Measurable (shiftedPairOutput (d := d) offset) := by
  unfold shiftedPairOutput
  fun_prop

private theorem measurable_writePair (first second : M.Line)
    (input : Definition73LinePhaseConfiguration d M) :
    Measurable (writePair first second input) := by
  unfold writePair
  fun_prop

private theorem write_commutes (first second : M.Line) (offset : PhasePoint d)
    (input : Definition73LinePhaseConfiguration d M)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    shiftedOutput offset (writePair first second input output) =
      writePair first second (shiftedLines offset input) (shiftedPairOutput offset output) := by
  apply Prod.ext
  · rfl
  · funext line
    by_cases secondEq : line = second
    · simp [shiftedOutput, shiftedLines, writePair, shiftedPairOutput, secondEq]
    · by_cases firstEq : line = first
      · have different : first ≠ second := firstEq ▸ secondEq
        simp [shiftedOutput, shiftedLines, writePair, shiftedPairOutput, firstEq, different]
      · simp only [shiftedOutput, shiftedLines, writePair, shiftedPairOutput,
          Function.update_of_ne secondEq, Function.update_of_ne firstEq]

private theorem map_write_commutes (first second : M.Line) (offset : PhasePoint d)
    (input : Definition73LinePhaseConfiguration d M)
    (source : Measure (ℝ × (PhasePoint d × PhasePoint d))) :
    (source.map (writePair first second input)).map (shiftedOutput offset) =
      (source.map (shiftedPairOutput offset)).map
        (writePair first second (shiftedLines offset input)) := by
  rw [Measure.map_map (measurable_shiftedOutput offset) (measurable_writePair first second input),
    Measure.map_map (measurable_writePair first second (shiftedLines offset input))
      (measurable_shiftedPairOutput offset)]
  congr 1
  funext output
  exact write_commutes first second offset input output

/-- Every original forward C/O live source retains the same signed clocks,
with its actual writes and every spectator particle left in place. -/
theorem section14_forwardLiveLineKernel_phaseShift
    (first second : M.Line) (distinct : first ≠ second) (kind : AtomKind)
    (epsilon : ℝ) (offset : PhasePoint d) (input : Definition73LinePhaseConfiguration d M) :
    (forwardLiveLineKernel first second distinct kind epsilon input).map
        (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
          (output.1, fun line => (· + offset) (output.2 line))) =
      forwardLiveLineKernel first second distinct kind epsilon
        (fun line => (· + offset) (input line)) := by
  change (forwardLiveLineKernel first second distinct kind epsilon input).map
    (shiftedOutput offset) = forwardLiveLineKernel first second distinct kind epsilon
      (shiftedLines offset input)
  rw [forwardLiveLineKernel_apply, forwardLiveLineKernel_apply]
  change ((definition73RegularContactKernel d kind (epsilon, (input first, input second))).map
      (writePair first second input)).map (shiftedOutput offset) = _
  rw [map_write_commutes]
  have localMap := (regularContactKernel_shift kind epsilon offset
    (input first, input second)).symm
  change (definition73RegularContactKernel d kind (epsilon, (input first, input second))).map
    (shiftedPairOutput offset) = _ at localMap
  rw [localMap]
  rfl

/-- The existing reverse C live source satisfies the identical law. -/
theorem section14_reverseLiveLineKernel_phaseShift
    (first second : M.Line) (distinct : first ≠ second)
    (epsilon : ℝ) (offset : PhasePoint d) (input : Definition73LinePhaseConfiguration d M) :
    (reverseCollisionLiveLineKernel first second distinct epsilon input).map
        (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
          (output.1, fun line => (· + offset) (output.2 line))) =
      reverseCollisionLiveLineKernel first second distinct epsilon
        (fun line => (· + offset) (input line)) := by
  change (reverseCollisionLiveLineKernel first second distinct epsilon input).map
    (shiftedOutput offset) = reverseCollisionLiveLineKernel first second distinct epsilon
      (shiftedLines offset input)
  rw [reverseCollisionLiveLineKernel_apply, reverseCollisionLiveLineKernel_apply]
  change ((CollisionJointReversal.reverseContactKernel d epsilon (input first, input second)).map
      (writePair first second input)).map (shiftedOutput offset) = _
  rw [map_write_commutes]
  have localMap := (reverseContactKernel_shift epsilon offset (input first, input second)).symm
  change (CollisionJointReversal.reverseContactKernel d epsilon (input first, input second)).map
    (shiftedPairOutput offset) = _ at localMap
  rw [localMap]
  rfl

/-- Select the actual reverse step using the original C/O kind. This is
the pointwise source identity needed by the backward-history induction. -/
theorem section14_actualReverseLiveKernel_phaseShift
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (offset : PhasePoint d) (input : Definition73LinePhaseConfiguration d M) :
    (actualReverseLiveKernel schedule path presentations index epsilon input).map
        (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
          (output.1, fun line => (· + offset) (output.2 line))) =
      actualReverseLiveKernel schedule path presentations index epsilon
        (fun line => (· + offset) (input line)) := by
  cases kind : M.atomKind (schedule.atomAt index) with
  | C =>
      rw [actualReverseLiveKernel_of_C schedule path presentations index epsilon kind]
      exact section14_reverseLiveLineKernel_phaseShift _ _ _ epsilon offset input
  | O =>
      rw [actualReverseLiveKernel_of_O schedule path presentations index epsilon kind]
      exact section14_forwardLiveLineKernel_phaseShift _ _ _ .O epsilon offset input

end
end Boltzmann.Molecule
