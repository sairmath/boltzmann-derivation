module

public import Boltzmann.Estimates.PhysicalGaussianValueInvariant

/-!
# Actual positive frozen gain-loss iterates and one Gaussian value invariant

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual gain/loss equation (1.13) and characteristic formula
(A.6). This is a concrete implementation sequence, not a paper definition
or a solution existence theorem.

The zeroth iterate is the literal transported initial density, and every
successor is the actual positive physical frozen step with that same initial
density. Natural recursion defines the sequence. The transport geometry
proves seed measurability, its exact initial value, and its Gaussian cap;
these are not assumed closure fields. The existing physical value invariant
then closes induction on one time interval chosen before the initial datum
and the iteration index, using one unchanged linear weight schedule.

Only joint measurability, exact time-zero values, and the uniform pointwise
Gaussian VALUE bound are asserted. No ordinary Bol-norm bound, derivative
invariant, contraction, convergence, equation, or identification with the
existing representative is claimed. The actual full sphere and positive
collision kernel remain inside every successor. No fresh weight reserve
is spent at successive indices.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The actual natural-number sequence, seeded by free transport and
advanced by the physical positive frozen gain-loss step with SAME initial
datum. The zero and successor equations hold by definition. -/
def physicalFrozenGainLossIterate (initial : NonnegativePhaseDensity d) :
    ℕ → TimeDependentDensity d
  | 0 => fun t => transportDensity t initial
  | n + 1 => physicalFrozenGainLossStep initial (physicalFrozenGainLossIterate initial n)

/-- A single positive horizon works for every measurable initial datum
with the stated strict amplitude margin and for EVERY actual iterate.
The horizon is chosen before the datum and index. Seed closure follows
from true transport geometry; successor closure uses the proved physical
Gaussian value invariant, not an assumed invariant for the sequence. -/
theorem exists_pos_physicalFrozenGainLossIterate_gaussian_value_invariant
    {A0 A b c beta0 : ℝ} (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hmargin : A0 < A) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, b ≤ beta0 - c * s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        ∀ n : ℕ,
          Measurable (fun p : ℝ × PhasePoint d =>
            physicalFrozenGainLossIterate initial n p.1 p.2) ∧
          (∀ z : PhasePoint d, physicalFrozenGainLossIterate initial n 0 z = initial z) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossIterate initial n t z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0 - c * t) * ‖z.2‖ ^ 2))) := by
  obtain ⟨T, hT, hbase, hstep⟩ :=
    exists_pos_physicalFrozenGainLossStep_gaussian_value_invariant
      (d := d) hb hc hbeta hA0 hmargin
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi initialBound n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · change Measurable (fun p : ℝ × PhasePoint d => initial (freeTransport (-p.1) p.2))
        apply hi.comp
        unfold freeTransport
        fun_prop
      · intro z
        exact congrFun (transportDensity_zero initial) z
      · intro t ht z
        change initial (freeTransport (-t) z) ≤ _
        calc
          _ ≤ ENNReal.ofReal A0 * ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2)) := by
            simpa only [freeTransport_velocity] using initialBound (freeTransport (-t) z)
          _ ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0 - c * t) * ‖z.2‖ ^ 2)) := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal hmargin.le)
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
            have hct : 0 ≤ c * t := mul_nonneg hc.le ht.1
            nlinarith [sq_nonneg ‖z.2‖]
  | succ n ih =>
      exact hstep initial hi initialBound (physicalFrozenGainLossIterate initial n)
        ih.1 ih.2.2

end

end Boltzmann.Kinetic
