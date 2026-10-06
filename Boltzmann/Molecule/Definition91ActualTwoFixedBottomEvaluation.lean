module

public import Boltzmann.Molecule.Definition91ActualTwoFixedBottomSource
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exact evaluation and coefficient-one bound for the original fixed-bottom source

Locked source: arXiv:2408.07818v3, Proposition 9.1(1),
equations (9.2)--(9.4) and its complete proof, printed pages 75--77.
The existing actual retained-fixed-bottom source is evaluated using C785's
proved source identity, not a newly defined one-atom measure. Every original
edge coordinate and the real atom time stay inside the SAME test Q.

At a strict incoming contact the source is a unit Dirac at the actual
ordered serial output written into the original raw state. With no strict
contact it is zero. Both alternatives prove real integrability rather than
assuming a fiber-L1 premise. The actual integer epsilon factor is one by
C785, giving the literal normalized bound with coefficient one.

The fixed-end iff bottom shape and actual singleton schedule remain explicit.
No positivity, fullness, all-C, physical event, weak grazing-contact identity,
ambient-AE test bound, or source/cut composition premise is used. Time windows
and other restrictions may remain in Q; no clock restriction is silently
discarded. This is not a claim of the full Proposition 9.1 in other orientations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoFixedBottomEvaluation

open Classical MeasureTheory
open RetainedFixedBottomDisintegration ActualTwoFixedBottomSource

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (one : M.atomCount = 1)
  (fixed_iff_bottom : ∀ edge : M.Edge,
    edge ∈ M.fixedEndEdges ↔ M.IsBottomEnd edge)
  (epsilon : ℝ) (fixed : FixedBottomPhase d M)

local notation "Raw" => Definition73AllEdgeRealAssociatedVariables d M
local notation "actualAtom" => schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
local notation "originalBottom" =>
  (fun edge : M.BottomEnd => fixed (Subtype.mk edge
    (Iff.mpr (fixed_iff_bottom (Subtype.val edge)) (Subtype.property edge))))
local notation "originalSeed" => definition73BottomSeed (d := d) (M := M) (originalBottom)
local notation "incoming" => RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair
  (presentations (actualAtom)) (Prod.fst (originalSeed))
local notation "source" => retainedFixedBottomKernel schedule presentations epsilon fixed

include one fixed_iff_bottom

/-- The literal normalized original integral evaluates the SAME real test
at the original state updated by the strict contact's ordered phase/time output. -/
theorem integrable_and_integral_of_strictContact
    (hpath : M.LinePathWellFormed) (Q : Raw → ℝ) (hQ : Measurable Q) {time : ℝ}
    (strict : time ∈ definition73IncomingTimes
      ((incoming).1.1 - (incoming).2.1) ((incoming).1.2 - (incoming).2.2))
    (radius : ‖(incoming).1.1 - (incoming).2.1 +
      time • ((incoming).1.2 - (incoming).2.2)‖ = epsilon) :
    Integrable Q (source) ∧
      definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, Q state ∂source) =
        Q ((presentations (actualAtom)).updateAllEdgePhaseTimeState (originalSeed)
          (definition73SerialOutput (M.atomKind (actualAtom)) epsilon (time, incoming), time)) := by
  have updateMeasurable : Measurable
      (fun output : Definition73LocalPhaseTimeOutput d =>
        (presentations (actualAtom)).updateAllEdgePhaseTimeState (originalSeed) output) :=
    (presentations (actualAtom)).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_prodMk_left (x := (originalSeed)))
  have sourceEq : (source) = Measure.dirac
      ((presentations (actualAtom)).updateAllEdgePhaseTimeState (originalSeed)
        (definition73SerialOutput (M.atomKind (actualAtom)) epsilon (time, incoming), time)) := by
    rw [retainedFixedBottomKernel_eq_local_map
      schedule presentations one fixed_iff_bottom epsilon fixed,
      definition73PhaseTimeRegularContactKernel_eq_dirac
        (M.atomKind (actualAtom)) (incoming) strict radius]
    exact Measure.map_dirac' updateMeasurable _
  rw [sourceEq, associatedEpsilonFactor_eq_one hpath presentations fixed_iff_bottom epsilon,
    one_mul]
  exact ⟨integrable_dirac' hQ.stronglyMeasurable (by simp),
    integral_dirac' Q _ hQ.stronglyMeasurable⟩

/-- Absence of a strict contact gives the zero ORIGINAL source, hence a
genuinely integrable zero integral. Even measurability of Q is unnecessary here. -/
theorem integrable_and_integral_eq_zero_of_no_contact
    (Q : Raw → ℝ)
    (absent : ¬ ∃ time ∈ definition73IncomingTimes
      ((incoming).1.1 - (incoming).2.1) ((incoming).1.2 - (incoming).2.2),
      ‖(incoming).1.1 - (incoming).2.1 +
        time • ((incoming).1.2 - (incoming).2.2)‖ = epsilon) :
    Integrable Q (source) ∧
      definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state ∂source) = 0 := by
  have sourceEq : (source) = 0 := by
    rw [retainedFixedBottomKernel_eq_local_map
      schedule presentations one fixed_iff_bottom epsilon fixed,
      definition73PhaseTimeRegularContactKernel_eq_zero
        (M.atomKind (actualAtom)) epsilon (incoming) absent,
      Measure.map_zero]
  rw [sourceEq, integral_zero_measure, mul_zero]
  exact ⟨integrable_zero_measure, rfl⟩

/-- Actual coefficient-one bound on the normalized retained-fixed-bottom
integral. Integrability follows from its own zero/Dirac alternatives, not
from any ambient almost-everywhere bound or assumed fiber integrability. -/
theorem integrable_and_abs_integral_le
    (hpath : M.LinePathWellFormed) (Q : Raw → ℝ) (hQ : Measurable Q)
    (B : ℝ) (bound : ∀ state, |Q state| ≤ B) :
    Integrable Q (source) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        (∫ state, Q state ∂source)| ≤ B := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      ((incoming).1.1 - (incoming).2.1) ((incoming).1.2 - (incoming).2.2),
      ‖(incoming).1.1 - (incoming).2.1 +
        time • ((incoming).1.2 - (incoming).2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    obtain ⟨integrable, evaluation⟩ := integrable_and_integral_of_strictContact
      schedule presentations one fixed_iff_bottom epsilon fixed hpath Q hQ
      (time := time) strict radius
    refine ⟨integrable, ?_⟩
    rw [evaluation]
    exact bound _
  · obtain ⟨integrable, zero⟩ := integrable_and_integral_eq_zero_of_no_contact
      schedule presentations one fixed_iff_bottom epsilon fixed Q contact
    refine ⟨integrable, ?_⟩
    rw [zero, abs_zero]
    exact (abs_nonneg (Q (originalSeed))).trans (bound (originalSeed))

end

end Boltzmann.Molecule.ActualTwoFixedBottomEvaluation
