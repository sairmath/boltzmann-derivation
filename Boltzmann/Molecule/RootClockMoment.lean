module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The scalar root-clock moment

Locked arXiv:2408.07818v3, printed pages 90--91, equations (9.86) and
(9.92). Peeling the largest clock leaves the integral of a natural power
of the elapsed interval width. This identity uses literal Lebesgue volume
on the open interval, with arbitrary real endpoints a <= b.

Integrability is derived from polynomial continuity on the compact closed
interval. The polynomial is nonnegative on the open interval; the Bochner
integral therefore converts to the lower integral of its ENNReal.ofReal.
The endpoint-null and translation formulas reduce the calculation to the
existing natural-power interval integral. Zero interval width and the
zeroth power are included without extra hypotheses.

No time-domain factorization, projected-volume estimate or tree identity
is assumed or claimed by this scalar calculation.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RootClockMoment

open MeasureTheory Set

noncomputable section

/-- The exact lower-integral moment used by root-clock Fubini, including
equal endpoints and q = 0, without an input integrability hypothesis. -/
theorem lintegral_Ioo_sub_pow (a b : ℝ) (hab : a ≤ b) (q : ℕ) :
    (∫⁻ u in Ioo a b, ENNReal.ofReal ((u - a) ^ q)) =
      ENNReal.ofReal ((b - a) ^ (q + 1) / ((q : ℝ) + 1)) := by
  have continuous : Continuous (fun u : ℝ => (u - a) ^ q) :=
    (continuous_id.sub continuous_const).pow q
  have integrable : IntegrableOn (fun u : ℝ => (u - a) ^ q) (Ioo a b) volume :=
    continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have nonnegative : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioo a b),
      0 ≤ (u - a) ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u member
    exact pow_nonneg (sub_nonneg.mpr member.1.le) q
  have moment : (∫ u in Ioo a b, (u - a) ^ q) =
      (b - a) ^ (q + 1) / ((q : ℝ) + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ q) a]
    simp only [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero q), sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable nonnegative, moment]

end

end Boltzmann.Molecule.RootClockMoment
