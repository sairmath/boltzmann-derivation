module

public import Boltzmann.Molecule.Definition73OriginalRawAtomFiberBound

/-!
# Exact absolute integral on the original raw atom fiber

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64 and 78--79.

Every actual raw atom fiber is zero or the unit Dirac measure at its
literal original state update. Consequently every measurable real test
is genuinely integrable on that fiber and its absolute integral equals
the absolute value of its integral. Both conclusions are proved from the
actual strict-contact laws; no bound, contact, positivity, singleton,
well-formedness, source equality or L1 premise is imposed.

The original ordered C/O output and signed clock are retained. The result
holds in every dimension and for every real epsilon. It is not an equality
for an arbitrary kernel, does not assert outer-volume integrability, and
does not alter or cancel the original molecule's epsilon prefactor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalRawAtomAbsoluteIntegral

open Classical MeasureTheory

noncomputable section

/-- No signed cancellation can hide absolute mass in this ACTUAL raw
atom fiber: integrability and the exact absolute identity both follow
from its proved zero-or-unit-Dirac law. -/
theorem integrable_and_integral_abs_eq_abs_integral
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (hQ : Measurable Q) :
    Integrable Q (presentation.definition73RawAtomStateKernel epsilon state) ∧
      (∫ original, |Q original|
        ∂presentation.definition73RawAtomStateKernel epsilon state) =
        |∫ original, Q original
          ∂presentation.definition73RawAtomStateKernel epsilon state| := by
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
    rw [integral_dirac' (fun original => |Q original|) _ hQ.abs.stronglyMeasurable,
      integral_dirac' Q _ hQ.stronglyMeasurable]
  · have sourceEq : presentation.definition73RawAtomStateKernel epsilon state = 0 := by
      rw [presentation.definition73RawAtomStateKernel_apply,
        presentation.definition73RawAtomPhaseTimeKernel_apply,
        definition73PhaseTimeRegularContactKernel_eq_zero
          (M.atomKind atom) epsilon incoming contact,
        Measure.map_zero]
    rw [sourceEq]
    exact ⟨integrable_zero_measure, by simp only [integral_zero_measure, abs_zero]⟩

end

end Boltzmann.Molecule.OriginalRawAtomAbsoluteIntegral
