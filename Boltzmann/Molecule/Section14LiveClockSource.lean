module

public import Boltzmann.Molecule.Section14LocalClockSource
public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor

/-!
# The original live-line recursion under the Section 14 clock change

The proved local C/O source laws commute with the actual two-line writes;
all spectator particle identities remain. This gives the clock change for
the existing forward and reverse live-line kernels, hence for the actual
reverse step selected by the original atom kind. It supplies the recursion
step for the every-fixed-root layer normalization in (14.2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory LiveLineJointReversal BackwardPrefixSuccessor

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private def shiftedLines (origin : ℝ) (input : Definition73LinePhaseConfiguration d M) :=
  fun line => Kinetic.freeTransport (-origin) (input line)

private def shiftedOutput (origin : ℝ) (output : ℝ × Definition73LinePhaseConfiguration d M) :=
  (output.1 + origin, shiftedLines origin output.2)

private def shiftedPairOutput (origin : ℝ) (output : ℝ × (PhasePoint d × PhasePoint d)) :=
  (output.1 + origin,
    (Kinetic.freeTransport (-origin) output.2.1, Kinetic.freeTransport (-origin) output.2.2))

private def writePair (first second : M.Line) (input : Definition73LinePhaseConfiguration d M)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :=
  (output.1, Function.update (Function.update input first output.2.1) second output.2.2)

private theorem measurable_shiftedOutput (origin : ℝ) :
    Measurable (shiftedOutput (d := d) (M := M) origin) := by
  unfold shiftedOutput shiftedLines Kinetic.freeTransport
  fun_prop

private theorem measurable_shiftedPairOutput (origin : ℝ) :
    Measurable (shiftedPairOutput (d := d) origin) := by
  unfold shiftedPairOutput Kinetic.freeTransport
  fun_prop

private theorem measurable_writePair (first second : M.Line)
    (input : Definition73LinePhaseConfiguration d M) :
    Measurable (writePair first second input) := by
  unfold writePair
  fun_prop

private theorem write_commutes (first second : M.Line) (origin : ℝ)
    (input : Definition73LinePhaseConfiguration d M)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    shiftedOutput origin (writePair first second input output) =
      writePair first second (shiftedLines origin input) (shiftedPairOutput origin output) := by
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

private theorem map_write_commutes (first second : M.Line) (origin : ℝ)
    (input : Definition73LinePhaseConfiguration d M)
    (source : Measure (ℝ × (PhasePoint d × PhasePoint d))) :
    (source.map (writePair first second input)).map (shiftedOutput origin) =
      (source.map (shiftedPairOutput origin)).map
        (writePair first second (shiftedLines origin input)) := by
  rw [Measure.map_map (measurable_shiftedOutput origin) (measurable_writePair first second input),
    Measure.map_map (measurable_writePair first second (shiftedLines origin input))
      (measurable_shiftedPairOutput origin)]
  congr 1
  funext output
  exact write_commutes first second origin input output

/-- Every original forward C/O live source retains the same clock law,
with its actual writes and every spectator particle left in place. -/
theorem section14_forwardLiveLineKernel_clockOrigin
    (first second : M.Line) (distinct : first ≠ second) (kind : AtomKind)
    (epsilon origin : ℝ) (input : Definition73LinePhaseConfiguration d M) :
    (forwardLiveLineKernel first second distinct kind epsilon input).map
        (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
          (output.1 + origin, fun line => Kinetic.freeTransport (-origin) (output.2 line))) =
      forwardLiveLineKernel first second distinct kind epsilon
        (fun line => Kinetic.freeTransport (-origin) (input line)) := by
  change (forwardLiveLineKernel first second distinct kind epsilon input).map
    (shiftedOutput origin) = forwardLiveLineKernel first second distinct kind epsilon
      (shiftedLines origin input)
  rw [forwardLiveLineKernel_apply, forwardLiveLineKernel_apply]
  change ((definition73RegularContactKernel d kind (epsilon, (input first, input second))).map
      (writePair first second input)).map (shiftedOutput origin) = _
  rw [map_write_commutes]
  have localMap := section14_regularContactKernel_clockOrigin kind epsilon origin
    (input first, input second)
  change (definition73RegularContactKernel d kind (epsilon, (input first, input second))).map
    (shiftedPairOutput origin) = _ at localMap
  rw [localMap]
  rfl

/-- The existing reverse C live source satisfies the identical law. -/
theorem section14_reverseLiveLineKernel_clockOrigin
    (first second : M.Line) (distinct : first ≠ second)
    (epsilon origin : ℝ) (input : Definition73LinePhaseConfiguration d M) :
    (reverseCollisionLiveLineKernel first second distinct epsilon input).map
        (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
          (output.1 + origin, fun line => Kinetic.freeTransport (-origin) (output.2 line))) =
      reverseCollisionLiveLineKernel first second distinct epsilon
        (fun line => Kinetic.freeTransport (-origin) (input line)) := by
  change (reverseCollisionLiveLineKernel first second distinct epsilon input).map
    (shiftedOutput origin) = reverseCollisionLiveLineKernel first second distinct epsilon
      (shiftedLines origin input)
  rw [reverseCollisionLiveLineKernel_apply, reverseCollisionLiveLineKernel_apply]
  change ((CollisionJointReversal.reverseContactKernel d epsilon (input first, input second)).map
      (writePair first second input)).map (shiftedOutput origin) = _
  rw [map_write_commutes]
  have localMap := section14_reverseContactKernel_clockOrigin epsilon origin (input first, input second)
  change (CollisionJointReversal.reverseContactKernel d epsilon (input first, input second)).map
    (shiftedPairOutput origin) = _ at localMap
  rw [localMap]
  rfl

/-- Select the actual reverse step using the original C/O kind. This is
the pointwise source identity needed by the backward-history induction. -/
theorem section14_actualReverseLiveKernel_clockOrigin
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon origin : ℝ) (input : Definition73LinePhaseConfiguration d M) :
    (actualReverseLiveKernel schedule path presentations index epsilon input).map
        (fun output : ℝ × Definition73LinePhaseConfiguration d M =>
          (output.1 + origin, fun line => Kinetic.freeTransport (-origin) (output.2 line))) =
      actualReverseLiveKernel schedule path presentations index epsilon
        (fun line => Kinetic.freeTransport (-origin) (input line)) := by
  cases kind : M.atomKind (schedule.atomAt index) with
  | C =>
      rw [actualReverseLiveKernel_of_C schedule path presentations index epsilon kind]
      exact section14_reverseLiveLineKernel_clockOrigin _ _ _ epsilon origin input
  | O =>
      rw [actualReverseLiveKernel_of_O schedule path presentations index epsilon kind]
      exact section14_forwardLiveLineKernel_clockOrigin _ _ _ .O epsilon origin input

end
end Boltzmann.Molecule
