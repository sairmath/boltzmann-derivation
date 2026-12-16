module

public import Boltzmann.Molecule.Definition73RegularContactKernel

/-!
# Exact O incoming/outgoing joint adjoint with the original time fiber

Locked source: Definition 7.3(2b), equation (7.4), and Remark 7.7,
printed pages 64--67. Unlike C scattering, an O atom leaves both ordered
phase pairs unchanged. Consequently its genuine regular-contact kernel
is its own incoming/outgoing adjoint, with the SAME signed time and the
same zero-or-Dirac contact fiber. No velocity or time reversal is used.

The results preserve a joint observable of input, output and time, rather
than bounding its outgoing marginal by volume. Arbitrary real diameters,
dimensions, zero fibers, input measures and literal time windows remain.
This is the local REGULAR contact law; no unrestricted Delta or global
fixed-end disintegration is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OverlapJointAdjoint

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual joint fiber is unchanged by exchanging the complete ordered
input and output phase pairs while retaining the SAME event time. Both
measures are pushforwards of the existing regular-contact kernel. -/
theorem overlapJointFiber_map_exchange {d : ℕ} (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) :
    (definition73RegularContactKernel d .O (epsilon, z)).map
        (fun output => (z, output)) =
      (definition73RegularContactKernel d .O (epsilon, z)).map
        (fun output => (output.2, (output.1, z))) := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    have forwardMeasurable : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
        (z, output)) := measurable_const.prodMk measurable_id
    have backwardMeasurable : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
        (output.2, (output.1, z))) :=
      measurable_snd.prodMk (measurable_fst.prodMk measurable_const)
    rw [definition73RegularContactKernel_eq_dirac .O z incoming radius,
      Measure.map_dirac' forwardMeasurable, Measure.map_dirac' backwardMeasurable]
    rfl
  · rw [definition73RegularContactKernel_eq_zero .O epsilon z contact,
      Measure.map_zero, Measure.map_zero]

/-- The SAME arbitrary nonnegative joint test is preserved on each real
O contact fiber. No test measurability is needed after the genuine
zero-or-Dirac fiber is identified. -/
theorem lintegral_overlapJointFiber_exchange {d : ℕ} (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d)
    (Q : (PhasePoint d × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞) :
    (∫⁻ output, Q (z, output)
      ∂definition73RegularContactKernel d .O (epsilon, z)) =
      ∫⁻ output, Q (output.2, (output.1, z))
        ∂definition73RegularContactKernel d .O (epsilon, z) := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    rw [definition73RegularContactKernel_eq_dirac .O z incoming radius,
      lintegral_dirac, lintegral_dirac]
    rfl
  · rw [definition73RegularContactKernel_eq_zero .O epsilon z contact]
    simp only [lintegral_zero_measure]

/-- Complete O joint adjoint under the SAME outer phase measure. In
particular ordinary phase-pair volume gives the exact top-parameter law,
not merely outgoing absolute continuity. Zero fibers are retained. -/
theorem lintegral_overlapJointLaw_adjoint {d : ℕ} (epsilon : ℝ)
    (mu : Measure (PhasePoint d × PhasePoint d))
    (Q : (PhasePoint d × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞) :
    (∫⁻ incoming, ∫⁻ output, Q (incoming, output)
      ∂definition73RegularContactKernel d .O (epsilon, incoming) ∂mu) =
      ∫⁻ outgoing, ∫⁻ input, Q (input.2, (input.1, outgoing))
        ∂definition73RegularContactKernel d .O (epsilon, outgoing) ∂mu := by
  apply lintegral_congr
  intro z
  exact lintegral_overlapJointFiber_exchange epsilon z Q

/-- Arbitrary time windows are unchanged by the true O adjoint. In
particular time is NOT negated, and no boundary atom is dropped. -/
theorem setLIntegral_overlapJointLaw_adjoint {d : ℕ} (epsilon : ℝ)
    (mu : Measure (PhasePoint d × PhasePoint d)) (window : Set ℝ)
    (Q : (PhasePoint d × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞) :
    (∫⁻ incoming, ∫⁻ output in Prod.fst ⁻¹' window, Q (incoming, output)
      ∂definition73RegularContactKernel d .O (epsilon, incoming) ∂mu) =
      ∫⁻ outgoing, ∫⁻ input in Prod.fst ⁻¹' window,
        Q (input.2, (input.1, outgoing))
          ∂definition73RegularContactKernel d .O (epsilon, outgoing) ∂mu := by
  apply lintegral_congr
  intro z
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    rw [definition73RegularContactKernel_eq_dirac .O z incoming radius,
      setLIntegral_dirac, setLIntegral_dirac]
    rfl
  · rw [definition73RegularContactKernel_eq_zero .O epsilon z contact]
    simp only [Measure.restrict_zero, lintegral_zero_measure]

end
end Boltzmann.Molecule.OverlapJointAdjoint
