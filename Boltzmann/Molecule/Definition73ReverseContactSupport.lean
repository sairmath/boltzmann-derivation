module

public import Boltzmann.Molecule.Definition73CollisionJointReversal
public import Boltzmann.Molecule.ActualCollisionForwardNullImage
public import Boltzmann.Molecule.Definition73LocalPhaseTimeBridge

/-!
# Every actual reverse C fiber satisfies the original forward contact law

Locked source: Definition 7.3(2a), (7.3), the local evaluation (7.15), and
Remark 7.7, printed pages 64--67 of arXiv:2408.07818v3. The complete context
was reread, with the page 64 vector/radial/flux formulas visually checked.

The actual reverse kernel evaluates the existing C kernel at the supplied
top pair with both velocities reversed, then reverses the output velocities
and signed time. Its true zero-or-Dirac formulas, together with the already
proved strict-contact time-reversal theorem, show that EVERY supplied top
has a fiber supported on genuine original forward incoming contacts. The
original serial output is exactly that same supplied top, in the same order.

Only positive radius is needed for the contact involution. No positive
dimension, nonzero fiber, ordinary-volume exceptional set, normalization,
physical acceptance or original fixed-end disintegration is assumed. This
is a local support result under the constructed kernel itself, not an
almost-everywhere statement in the external top parameter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReverseContactSupport

open Classical MeasureTheory ProbabilityTheory CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- At EVERY supplied top, the actual reverse output consists of an
original forward incoming pair and its same signed contact time. The full
strict/radial/serial conjunction is derived inside that actual fiber, not
by restricting an ordinary-volume almost-everywhere identity. -/
theorem ae_reverseContactKernel_forward_support
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (top : PhasePoint d × PhasePoint d) :
    ∀ᵐ output ∂reverseContactKernel d epsilon top,
      output.1 ∈ definition73IncomingTimes
          (output.2.1.1 - output.2.2.1) (output.2.1.2 - output.2.2.2) ∧
        ‖output.2.1.1 - output.2.2.1 +
          output.1 • (output.2.1.2 - output.2.2.2)‖ = epsilon ∧
          definition73SerialOutput .C epsilon (output.1, output.2) = top := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      ((reversePair top).1.1 - (reversePair top).2.1)
      ((reversePair top).1.2 - (reversePair top).2.2),
      ‖(reversePair top).1.1 - (reversePair top).2.1 +
        time • ((reversePair top).1.2 - (reversePair top).2.2)‖ = epsilon
  · obtain ⟨time, incoming, radius⟩ := contact
    rw [reverseContactKernel_apply,
      definition73RegularContactKernel_eq_dirac .C (reversePair top) incoming radius,
      Measure.map_dirac' measurable_reverseOutput, ae_dirac_eq]
    have reversed := definition73SerialOutput_collision_timeReversal
      he (reversePair top) incoming radius
    simpa only [reverseOutput, reversePair, definition73PhasePairTimeReversal,
      neg_neg, Prod.mk.eta, Filter.eventually_pure] using reversed
  · rw [reverseContactKernel_apply,
      definition73RegularContactKernel_eq_zero .C epsilon (reversePair top) contact,
      Measure.map_zero, ae_zero]
    exact Filter.eventually_bot

/-- The actual forward phase/time kernel at a recovered incoming pair
returns the SAME supplied original top and the SAME signed time. This is
the genuine local Dirac evaluation, not a newly normalized reverse law. -/
theorem ae_reverseContactKernel_forwardPhaseTimeKernel_eq_dirac
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (top : PhasePoint d × PhasePoint d) :
    ∀ᵐ output ∂reverseContactKernel d epsilon top,
      definition73PhaseTimeRegularContactKernel d .C (epsilon, output.2) =
        Measure.dirac (top, output.1) := by
  filter_upwards [ae_reverseContactKernel_forward_support he top] with output support
  rw [definition73PhaseTimeRegularContactKernel_eq_dirac .C output.2
    support.1 support.2.1, support.2.2]

end

end Boltzmann.Molecule.ReverseContactSupport
