module

public import Boltzmann.Molecule.Definition73RawAtomStateKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Genuine integrability and coefficient-one bound for an original raw atom fiber

Locked arXiv:2408.07818v3, Definition 7.3 and
Proposition 9.3(1), printed pages 64 and 78--79, the local source step in
the outgoing two-atom orientation.

The existing raw atom kernel acts on the ORIGINAL complete all-edge/time
state. Its actual phase-time fiber is zero without a strict incoming
contact and a unit Dirac at the literal ordered serial output otherwise.
The same original Q is evaluated after that atom's actual state update.
These exact laws prove genuine fiber integrability and the uniform bound;
no fiber-L1, source identity, contact or mass hypothesis is supplied.

All dimensions, real radii and C/O kinds are retained. No singleton,
fixed-end classification, well-formedness or positive bound premise is
needed. This is an unscaled local fiber bound, not a factor-one assertion
for the original molecule's associated epsilon factor, nor an outer
native-volume integrability or physical-indicator theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalRawAtomFiberBound

open Classical MeasureTheory

noncomputable section

/-- A measurable, pointwise bounded original test is genuinely integrable
against every actual raw atom fiber. Nonnegativity of B follows from the
given bound and is not a separate premise. -/
theorem integrable_and_abs_integral_le
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Measurable Q) (B : ℝ) (bound : ∀ original, |Q original| ≤ B) :
    Integrable Q (presentation.definition73RawAtomStateKernel epsilon state) ∧
      |∫ original, Q original
        ∂presentation.definition73RawAtomStateKernel epsilon state| ≤ B := by
  let incoming := presentation.incomingPhasePair state.1
  have updateMeasurable : Measurable
      (fun output : Definition73LocalPhaseTimeOutput d =>
        presentation.updateAllEdgePhaseTimeState state output) :=
    presentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2),
      ‖incoming.1.1 - incoming.2.1 +
        time • (incoming.1.2 - incoming.2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    have sourceEq : presentation.definition73RawAtomStateKernel epsilon state =
        Measure.dirac (presentation.updateAllEdgePhaseTimeState state
          (definition73SerialOutput (M.atomKind atom) epsilon (time, incoming), time)) := by
      rw [presentation.definition73RawAtomStateKernel_apply,
        presentation.definition73RawAtomPhaseTimeKernel_apply,
        definition73PhaseTimeRegularContactKernel_eq_dirac
          (M.atomKind atom) incoming strict radius]
      exact Measure.map_dirac' updateMeasurable _
    rw [sourceEq]
    refine ⟨integrable_dirac' hQ.stronglyMeasurable (by simp), ?_⟩
    rw [integral_dirac' Q _ hQ.stronglyMeasurable]
    exact bound _
  · have sourceEq : presentation.definition73RawAtomStateKernel epsilon state = 0 := by
      rw [presentation.definition73RawAtomStateKernel_apply,
        presentation.definition73RawAtomPhaseTimeKernel_apply,
        definition73PhaseTimeRegularContactKernel_eq_zero
          (M.atomKind atom) epsilon incoming contact,
        Measure.map_zero]
    rw [sourceEq, integral_zero_measure, abs_zero]
    exact ⟨integrable_zero_measure, (abs_nonneg (Q state)).trans (bound state)⟩

end

end Boltzmann.Molecule.OriginalRawAtomFiberBound
