module

public import Boltzmann.Molecule.Section14TwistLocalIntegral
public import Boltzmann.Molecule.Definition73CollisionJointReversal

/-!
# Proposition 14.2: average the two free tops in the actual backward law

The existing collision joint-reversal identity and the original local
C/O contact-time law show that integrating BOTH free top phases gives the
same backward integral for C and O. The test retains the original bottom
pair and original signed event time. Any external parameters in that test
are fixed pointwise; no AE exceptional parameter set is introduced.

This reuses the constructed reverse C and original O kernels. It is a
local identity, not yet a schedule/prescribed physical-flow or class-sum
identity, and does not construct another integral backend.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory CollisionJointReversal
open scoped ENNReal

noncomputable section

private theorem forward_kind_time_test (d : ℕ) (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) (Q : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞) :
    (∫⁻ output, Q (output.1, z) ∂definition73RegularContactKernel d .C (epsilon, z)) =
      ∫⁻ output, Q output ∂definition73RegularContactKernel d .O (epsilon, z) := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    rw [definition73RegularContactKernel_eq_dirac .C z incoming radius,
      definition73RegularContactKernel_eq_dirac .O z incoming radius,
      lintegral_dirac, lintegral_dirac]
    rfl
  · rw [definition73RegularContactKernel_eq_zero .C epsilon z contact,
      definition73RegularContactKernel_eq_zero .O epsilon z contact]
    simp only [lintegral_zero_measure]

/-- The actual backward C/O laws have the same two-top-volume average
against every measurable test of the original bottom pair and time.
External parameters of Q remain arbitrary and fixed pointwise. -/
theorem section14_two_top_backward_lintegral_eq
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    {Q : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞} (measurableQ : Measurable Q) :
    (∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ output, Q output
      ∂reverseContactKernel d epsilon top) =
      ∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ output, Q output
        ∂definition73RegularContactKernel d .O (epsilon, top) := by
  have jointMeasurable : Measurable
      (fun p : ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d)) =>
        Q (p.1, p.2.1)) := measurableQ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have reverse := lintegral_collisionRegularContact_eq_reverseContactKernel hd positiveEpsilon
    jointMeasurable
  calc
    (∫⁻ top : PhasePoint d × PhasePoint d, ∫⁻ output, Q output
        ∂reverseContactKernel d epsilon top) =
      ∫⁻ bottom : PhasePoint d × PhasePoint d, ∫⁻ output, Q (output.1, bottom)
        ∂definition73RegularContactKernel d .C (epsilon, bottom) := reverse.symm
    _ = _ := lintegral_congr (fun bottom => forward_kind_time_test d epsilon bottom Q)

end

end Boltzmann.Molecule
