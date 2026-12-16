module

public import Boltzmann.Kinetic.BolNorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# A genuine Fatou bridge for the literal ordinary Bol norm

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, norm (1.15) and the derivative argument following (A.10).
This is an exact lower-limit bridge, not a differentiability assertion.

A pointwise lower bound by the liminf of actual weighted integrands
passes first to the ORIGINAL closed-cell supremum, then to the genuine
countable lattice sum by Fatou for counting measure. The direction is
sup(liminf) <= liminf(sup), followed by sum(liminf) <= liminf(sum).
No limsup upper-Fatou inference, exceptional-point replacement, velocity
mask, spatial regularity or function measurability is used. All lattice
functions are measurable because the actual integer lattice is countable.

Infinite norms and integrands are allowed. The uniform-bound consumer
is an exact norm-limit implication, not a proof that a particular
difference quotient converges to a derivative or that a canonical
limsup field at nondifferentiability points is the actual gradient.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Filter
open scoped ENNReal

noncomputable section

/-- The literal ordinary Bol norm obeys a lower-limit comparison when the
actual weighted integrands do, with every phase point and closed cell kept. -/
theorem bolNorm_le_liminf_of_bolIntegrand_le_liminf
    {d : ℕ} {beta : ℝ} {f : NonnegativePhaseDensity d}
    {u : ℕ → NonnegativePhaseDensity d}
    (hpoint : ∀ z : Boltzmann.PhasePoint d,
      bolIntegrand beta f z ≤ liminf (fun n : ℕ ↦ bolIntegrand beta (u n) z) atTop) :
    bolNorm beta f ≤ liminf (fun n : ℕ ↦ bolNorm beta (u n)) atTop := by
  have hcell (k : Fin d → ℤ) : bolLocalSup beta f k ≤
      liminf (fun n : ℕ ↦ bolLocalSup beta (u n) k) atTop := by
    apply iSup_le
    intro z
    apply (hpoint z.1).trans
    exact liminf_le_liminf (Eventually.of_forall fun n ↦
      le_iSup (fun w : {w : Boltzmann.PhasePoint d //
        ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦ bolIntegrand beta (u n) w.1) z)
  have hfatou : (∑' k : Fin d → ℤ,
      liminf (fun n : ℕ ↦ bolLocalSup beta (u n) k) atTop) ≤
        liminf (fun n : ℕ ↦ ∑' k : Fin d → ℤ, bolLocalSup beta (u n) k) atTop := by
    simpa only [lintegral_count] using
      (lintegral_liminf_le (μ := (Measure.count : Measure (Fin d → ℤ)))
        (u := (atTop : Filter ℕ))
        (fun n ↦ measurable_of_countable (bolLocalSup beta (u n))))
  exact (ENNReal.tsum_le_tsum hcell).trans hfatou

/-- An actual uniform sequence norm bound passes to any pointwise weighted
lower limit. No norm finiteness or differentiability is hidden in this
extended inequality; applications must prove the real derivative bridge. -/
theorem bolNorm_le_of_bolIntegrand_le_liminf_of_uniform
    {d : ℕ} {beta : ℝ} {f : NonnegativePhaseDensity d}
    {u : ℕ → NonnegativePhaseDensity d} {C : ℝ≥0∞}
    (hpoint : ∀ z : Boltzmann.PhasePoint d,
      bolIntegrand beta f z ≤ liminf (fun n : ℕ ↦ bolIntegrand beta (u n) z) atTop)
    (hbound : ∀ n : ℕ, bolNorm beta (u n) ≤ C) :
    bolNorm beta f ≤ C := by
  apply (bolNorm_le_liminf_of_bolIntegrand_le_liminf hpoint).trans
  exact liminf_le_of_frequently_le' (Frequently.of_forall hbound)

end

end Boltzmann.Estimates
