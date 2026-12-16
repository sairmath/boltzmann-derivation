module

public import Boltzmann.Molecule.Definition73OverlapJointAdjoint

/-!
# One serial-pair exchange in the actual O regular joint fiber


Locked Definition 7.3(2b), equation (7.4), and Remark 7.7, printed pages
64--67. Exchange the first bottom phase with the first top phase while
keeping the second bottom phase, second top phase and SAME signed time in
their original places. This is neither a simultaneous branch swap nor an
exchange of the complete incoming and outgoing pairs.

The existing original O regular-contact fiber is zero without strict
contact and a Dirac at the literal copied pair otherwise. These actual
fiber formulas prove equality of the two complete joint readers almost
everywhere, hence their image measures and the integrals of the SAME
arbitrary nonnegative joint observable. No measurability of the observable,
contact-existence, positive epsilon, support or fixed-top premise is supplied.

The statement retains the actual radial/time law and incoming flux through
the unchanged regular kernel. It is not a normalization of every radial
fiber, arbitrary finite-profile symmetry, fixed-end disintegration, or an
identification of the unrestricted paper Delta or general operation law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OverlapJointAdjoint

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

private theorem ae_first_serial_readers_eq {d : ℕ} (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) :
    ∀ᵐ output ∂definition73RegularContactKernel d .O (epsilon, z),
      (z, output) = ((output.2.1, z.2), (output.1, (z.1, output.2.2))) := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + time • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    rw [definition73RegularContactKernel_eq_dirac .O z incoming radius, ae_dirac_eq]
    rfl
  · rw [definition73RegularContactKernel_eq_zero .O epsilon z contact, ae_zero]
    exact Filter.eventually_bot

/-- The complete joint reader measures agree when only the first serial
bottom/top pair is exchanged. The other pair and time are unchanged. -/
theorem overlapJointFiber_map_exchange_first_serial {d : ℕ} (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d) :
    (definition73RegularContactKernel d .O (epsilon, z)).map
        (fun output => (z, output)) =
      (definition73RegularContactKernel d .O (epsilon, z)).map
        (fun output => ((output.2.1, z.2), (output.1, (z.1, output.2.2)))) := by
  exact Measure.map_congr (ae_first_serial_readers_eq epsilon z)

/-- The SAME arbitrary ENN joint test is invariant under this single-pair
reader exchange on the genuine original O regular fiber, including zero fibers. -/
theorem lintegral_overlapJointFiber_exchange_first_serial {d : ℕ} (epsilon : ℝ)
    (z : PhasePoint d × PhasePoint d)
    (Q : (PhasePoint d × PhasePoint d) ×
      (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞) :
    (∫⁻ output, Q (z, output)
      ∂definition73RegularContactKernel d .O (epsilon, z)) =
      ∫⁻ output, Q ((output.2.1, z.2), (output.1, (z.1, output.2.2)))
        ∂definition73RegularContactKernel d .O (epsilon, z) := by
  apply lintegral_congr_ae
  filter_upwards [ae_first_serial_readers_eq epsilon z] with output sameReader
  exact congrArg Q sameReader

end

end Boltzmann.Molecule.OverlapJointAdjoint
