module

public import Boltzmann.Molecule.Definition91ActualTwoFixedTopSource
public import Boltzmann.Molecule.Definition91ActualTwoFixedTopNormalization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Evaluation of the original one-atom fixed-top source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79. This is the local two-top-fixed source evaluation,
not the separate native cutting identity (9.26).

The actual C reverse law tests strict incoming contact at the velocity-
reversed supplied ordered top pair. It reverses the resulting signed time
and BOTH output velocities before the literal original-line update and
terminal raw chart. The actual O law instead uses its unchanged ordered
pair and unchanged signed overlap clock. These different laws are retained
in the statements, rather than substituting the fixed-bottom evaluation
at the same top input.

The existing source is zero or a unit Dirac by its genuine local law.
Consequently measurable real Q is integrable without an L1 premise, and
the original integer epsilon factor is exactly one by the fixed/top shape.
All dimensions and real epsilon values are allowed. Pointwise test bounds
are used; no ambient-AE restriction, grazing/weak-contact physical indicator,
orientation retagging or general source/cut composition is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoFixedTopEvaluation

open Classical MeasureTheory
open RetainedFixedTopDisintegration ActualTwoFixedTopSource
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open LiveLineJointReversal CollisionJointReversal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (one : M.atomCount = 1)
  (fixed_iff_top : ∀ edge : M.Edge,
    edge ∈ M.fixedEndEdges ↔ M.IsTopEnd edge)
  (epsilon : ℝ) (fixed : FixedTopPhase d M)

local notation "Raw" => Definition73AllEdgeRealAssociatedVariables d M
local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Pair" => PhasePoint d × PhasePoint d
local notation "actualIndex" => (⟨0, by omega⟩ : Fin M.atomCount)
local notation "actualKind" => M.atomKind (schedule.atomAt (actualIndex))
local notation "topFixed" =>
  (fun edge : M.TopEnd =>
    Iff.mpr (fixed_iff_top (Subtype.val edge)) (Subtype.property edge))
local notation "originalTop" => originalTopFromFixed hpath (topFixed) fixed
local notation "owners" => actualBottomOwnerPair schedule presentations (actualIndex)
local notation "topPair" => actualTopOutputPair schedule presentations (actualIndex) (originalTop)
local notation "contactPair" =>
  (match actualKind with | .C => reversePair (topPair) | .O => (topPair))
local notation "outputTransform" =>
  (fun output : ℝ × Pair =>
    match actualKind with | .C => reverseOutput output | .O => output)
local notation "lineLift" =>
  (fun output : ℝ × Pair => (Prod.fst output,
    Function.update (Function.update (originalTop) (Prod.fst (owners))
      (Prod.fst (Prod.snd output))) (Prod.snd (owners)) (Prod.snd (Prod.snd output))))
local notation "rawStep" =>
  (fun step : ℝ × Lines =>
    terminalRawChart schedule hpath presentations (actualIndex) one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath (Prod.snd step), ((topPair), Prod.fst step))))
local notation "rawReader" =>
  (fun output : ℝ × Pair => (rawStep) ((lineLift) ((outputTransform) output)))
local notation "source" => retainedFixedTopKernel schedule hpath presentations epsilon fixed

include one fixed_iff_top

private theorem measurable_rawStep : Measurable (rawStep) :=
  (terminalRawChart schedule hpath presentations (actualIndex) one.symm).measurable.comp
    ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
      (((measurable_backwardZeroHistory (d := d) hpath).comp measurable_snd).prodMk
        (measurable_const.prodMk measurable_fst)))

private theorem measurable_rawReader : Measurable (rawReader) := by
  have transformMeasurable : Measurable (outputTransform) := by
    cases kindEq : actualKind with
    | C => simpa only [kindEq] using (measurable_reverseOutput (d := d))
    | O =>
      fun_prop
  have liftMeasurable : Measurable (lineLift) := by fun_prop
  exact (measurable_rawStep schedule hpath presentations one fixed_iff_top fixed).comp
    (liftMeasurable.comp transformMeasurable)

/-- This derived comparison uses the actual reverse/overlap definitions;
no measure classification or output-state equality is supplied as a premise. -/
private theorem source_eq_mapped_regular :
    (source) =
      (definition73RegularContactKernel d (actualKind) (epsilon, contactPair)).map
        (rawReader) := by
  have liftMeasurable : Measurable (lineLift) := by fun_prop
  have stepMeasurable : Measurable (rawStep) :=
    measurable_rawStep schedule hpath presentations one fixed_iff_top fixed
  rw [retainedFixedTopKernel_eq_local_map
    schedule hpath presentations one (topFixed) epsilon fixed]
  cases kindEq : actualKind with
  | C =>
    simp only
    rw [actualReverseLiveKernel_of_C
      schedule hpath presentations (actualIndex) epsilon kindEq,
      reverseCollisionLiveLineKernel_apply, reverseContactKernel_apply,
      Measure.map_map liftMeasurable measurable_reverseOutput,
      Measure.map_map stepMeasurable (liftMeasurable.comp measurable_reverseOutput)]
    rfl
  | O =>
    simp only
    rw [actualReverseLiveKernel_of_O
      schedule hpath presentations (actualIndex) epsilon kindEq,
      forwardLiveLineKernel_apply, Measure.map_map stepMeasurable liftMeasurable]
    rfl

/-- Exact original-state evaluation at strict contact. For C, contactPair
reverses the supplied top velocities and rawReader reverses the time and
output velocities; for O neither reversal is performed. -/
theorem integrable_and_integral_of_strictContact
    (Q : Raw → ℝ) (hQ : Measurable Q) {time : ℝ}
    (strict : time ∈ definition73IncomingTimes
      ((contactPair).1.1 - (contactPair).2.1)
      ((contactPair).1.2 - (contactPair).2.2))
    (radius : ‖(contactPair).1.1 - (contactPair).2.1 +
      time • ((contactPair).1.2 - (contactPair).2.2)‖ = epsilon) :
    Integrable Q (source) ∧
      definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state ∂source) =
          Q ((rawReader)
            (time, definition73SerialOutput (actualKind) epsilon (time, contactPair))) := by
  have sourceEq : (source) = Measure.dirac
      ((rawReader)
        (time, definition73SerialOutput (actualKind) epsilon (time, contactPair))) := by
    rw [source_eq_mapped_regular schedule hpath presentations one fixed_iff_top epsilon fixed,
      definition73RegularContactKernel_eq_dirac (actualKind) (contactPair) strict radius]
    exact Measure.map_dirac'
      (measurable_rawReader schedule hpath presentations one fixed_iff_top fixed) _
  rw [sourceEq,
    ActualTwoFixedTopNormalization.associatedEpsilonFactor_eq_one
      hpath presentations fixed_iff_top epsilon, one_mul]
  exact ⟨integrable_dirac' hQ.stronglyMeasurable (by simp),
    integral_dirac' Q _ hQ.stronglyMeasurable⟩

/-- No strict contact for the actual kind-dependent input makes the
ORIGINAL source zero. Measurability of the real test is unnecessary here. -/
theorem integrable_and_integral_eq_zero_of_no_contact
    (Q : Raw → ℝ)
    (absent : ¬ ∃ time ∈ definition73IncomingTimes
      ((contactPair).1.1 - (contactPair).2.1)
      ((contactPair).1.2 - (contactPair).2.2),
      ‖(contactPair).1.1 - (contactPair).2.1 +
        time • ((contactPair).1.2 - (contactPair).2.2)‖ = epsilon) :
    Integrable Q (source) ∧
      definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state ∂source) = 0 := by
  have sourceEq : (source) = 0 := by
    rw [source_eq_mapped_regular schedule hpath presentations one fixed_iff_top epsilon fixed,
      definition73RegularContactKernel_eq_zero (actualKind) epsilon (contactPair) absent,
      Measure.map_zero]
  rw [sourceEq, integral_zero_measure, mul_zero]
  exact ⟨integrable_zero_measure, rfl⟩

/-- Coefficient-one bound for the actual normalized top-fixed source.
Its own zero/Dirac alternatives prove integrability; no fiber-L1 or source
mass assumption is added, and the SAME original real Q is retained. -/
theorem integrable_and_abs_integral_le
    (Q : Raw → ℝ) (hQ : Measurable Q) (B : ℝ)
    (bound : ∀ state, |Q state| ≤ B) :
    Integrable Q (source) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state ∂source)| ≤ B := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      ((contactPair).1.1 - (contactPair).2.1)
      ((contactPair).1.2 - (contactPair).2.2),
      ‖(contactPair).1.1 - (contactPair).2.1 +
        time • ((contactPair).1.2 - (contactPair).2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    obtain ⟨integrable, evaluation⟩ := integrable_and_integral_of_strictContact
      schedule hpath presentations one fixed_iff_top epsilon fixed Q hQ
      (time := time) strict radius
    refine ⟨integrable, ?_⟩
    rw [evaluation]
    exact bound _
  · obtain ⟨integrable, zero⟩ := integrable_and_integral_eq_zero_of_no_contact
      schedule hpath presentations one fixed_iff_top epsilon fixed Q contact
    refine ⟨integrable, ?_⟩
    rw [zero, abs_zero]
    exact (abs_nonneg (Q ((rawStep) (0, originalTop)))).trans
      (bound ((rawStep) (0, originalTop)))

end

end Boltzmann.Molecule.ActualTwoFixedTopEvaluation
