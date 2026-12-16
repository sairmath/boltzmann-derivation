module

public import Boltzmann.Molecule.Definition715LocalContactIdentity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proposition 14.2: equality after integrating the two outgoing phases

Printed page 170 uses (7.15) at the selected highest atom. The test there
does not depend on its two outgoing phases. Their integration leaves the
same event-time measure for both kinds. This is proved for the existing
regular-contact fibers, including the no-contact branch, rather than assumed
as a cross-kind integral identity. The actual closed induction window is
retained for both signed and nonnegative tests.

This local result does not identify an arbitrary physical integral oracle
with the regular-contact construction, descend the twist to molecule classes,
or by itself prove the complete cancellation (14.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Integrating the two outgoing phase coordinates leaves exactly the same
event-time measure for C and O. No contact existence assumption is needed. -/
theorem section14Twist_timeMarginal_eq
    {d : ℕ} (first second : AtomKind) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) :
    (definition73PhaseTimeRegularContactKernel d first (epsilon, z)).map Prod.snd =
      (definition73PhaseTimeRegularContactKernel d second (epsilon, z)).map Prod.snd := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac first z incoming radius,
      definition73PhaseTimeRegularContactKernel_eq_dirac second z incoming radius,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero first epsilon z contact,
      definition73PhaseTimeRegularContactKernel_eq_zero second epsilon z contact]

/-- The local nonnegative integrals agree on the literal closed induction
window when their common test reads only the event time. -/
theorem section14Twist_closedWindow_lintegral_eq
    {d : ℕ} {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom)
    (tMin : ℝ) (first second : AtomKind) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) (Q : ℝ → ℝ≥0∞) :
    ∫⁻ output in Prod.snd ⁻¹'
        definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output.2 ∂definition73PhaseTimeRegularContactKernel d first (epsilon, z) =
      ∫⁻ output in Prod.snd ⁻¹'
        definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output.2 ∂definition73PhaseTimeRegularContactKernel d second (epsilon, z) := by
  by_cases contact : definition715ClosedStrictIncomingContact
      layers tau atom tMin epsilon z
  · obtain ⟨time, window, incoming, radius⟩ := contact
    rw [definition715ClosedWindowLocalContactIdentity
        layers tau atom tMin first z window incoming radius,
      definition715ClosedWindowLocalContactIdentity
        layers tau atom tMin second z window incoming radius]
  · rw [definition715ClosedWindowLocalContactIntegral_eq_zero_of_no_contact
        layers tau atom tMin first epsilon z contact,
      definition715ClosedWindowLocalContactIntegral_eq_zero_of_no_contact
        layers tau atom tMin second epsilon z contact]

/-- Signed tests have the same equality on any measurable time set. This
is a Bochner integral statement, not a subtraction of infinite magnitudes. -/
theorem section14Twist_setIntegral_eq
    {d : ℕ} (first second : AtomKind) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) (I : Set ℝ) (hI : MeasurableSet I)
    (Q : ℝ → ℝ) (hQ : Measurable Q) :
    ∫ output in Prod.snd ⁻¹' I, Q output.2
        ∂definition73PhaseTimeRegularContactKernel d first (epsilon, z) =
      ∫ output in Prod.snd ⁻¹' I, Q output.2
        ∂definition73PhaseTimeRegularContactKernel d second (epsilon, z) := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac first z incoming radius,
      definition73PhaseTimeRegularContactKernel_eq_dirac second z incoming radius]
    have htest : StronglyMeasurable
        (fun output : (PhasePoint d × PhasePoint d) × ℝ => Q output.2) :=
      (hQ.comp measurable_snd).stronglyMeasurable
    rw [setIntegral_dirac' htest _
        (hI.preimage measurable_snd),
      setIntegral_dirac' htest _
        (hI.preimage measurable_snd)]
    rfl
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero first epsilon z contact,
      definition73PhaseTimeRegularContactKernel_eq_zero second epsilon z contact]

/-- In particular the signed identity holds on the original (7.15) closed
window used in the Proposition 14.2 cancellation. -/
theorem section14Twist_closedWindow_integral_eq
    {d : ℕ} {M : RawIncidence}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom)
    (tMin : ℝ) (first second : AtomKind) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) (Q : ℝ → ℝ) (hQ : Measurable Q) :
    ∫ output in Prod.snd ⁻¹'
        definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output.2 ∂definition73PhaseTimeRegularContactKernel d first (epsilon, z) =
      ∫ output in Prod.snd ⁻¹'
        definition75ClosedInductionTimeWindow layers tau atom tMin,
        Q output.2 ∂definition73PhaseTimeRegularContactKernel d second (epsilon, z) := by
  apply section14Twist_setIntegral_eq first second epsilon z _ _ Q hQ
  exact measurableSet_Icc.inter measurableSet_Ici

end

end Boltzmann.Molecule
