module

public import Boltzmann.Estimates.WeightedLatticeLocalization
public import Boltzmann.Kinetic.StandingBound

/-!
# Finite auxiliary Bol lattice sums from actual pointwise Gaussian caps

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. These are non-circular preliminary bounds for the auxiliary
lattice localization, not finiteness of the original unweighted Bol norm.
The cap is genuinely pointwise; a source phase-essential cap alone does
not satisfy it. The constructed Gaussian representatives do satisfy it.

Positive Gaussian weights are cancelled exactly before taking the
literal all-position/all-velocity local supremum. The quantitative
weighted-sum bound is uniform over any family with the same cap, while
its finite constant may depend on the positive localization scale.
This is preliminary boundedness, not the uniform-as-scale-vanishes
evolution estimate required before recovering the ordinary norm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

/-- A genuine pointwise Gaussian cap bounds each literal closed-cell,
all-velocity supremum at every weaker weight. -/
theorem bolLocalSup_le_of_pointwise_gaussian
    {d : ℕ} {beta b A : ℝ} (hbeta : beta ≤ b)
    {f : NonnegativePhaseDensity d}
    (hf : ∀ z : Boltzmann.PhasePoint d,
      f z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (k : Fin d → ℤ) :
    bolLocalSup beta f k ≤ ENNReal.ofReal A := by
  apply iSup_le
  intro z
  calc
    _ ≤ bolIntegrand b f z.1 := bolIntegrand_mono_beta hbeta f z.1
    _ ≤ maxwellianWeight b z.1 *
        (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.1.2‖ ^ 2))) :=
      mul_le_mul' le_rfl (hf z.1)
    _ = _ := by
      rw [maxwellianWeight, mul_left_comm,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]

/-- The actual weighted ordinary-cell sum has a quantitative preliminary
bound; no unweighted summability or regularity is assumed. -/
theorem tsum_latticeExponentialWeight_mul_bolLocalSup_le_of_pointwise_gaussian
    {d : ℕ} {beta b A : ℝ} (hbeta : beta ≤ b) (lambda : ℝ)
    {f : NonnegativePhaseDensity d}
    (hf : ∀ z : Boltzmann.PhasePoint d,
      f z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2))) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      bolLocalSup beta f k) ≤
        (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k)) *
          ENNReal.ofReal A := by
  rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun k ↦
    mul_le_mul' le_rfl (bolLocalSup_le_of_pointwise_gaussian hbeta hf k)

/-- Positive localization gives genuine finite preliminary sums from the
pointwise Gaussian cap, before any desired nonlinear propagation bound. -/
theorem tsum_latticeExponentialWeight_mul_bolLocalSup_ne_top_of_pointwise_gaussian
    {d : ℕ} {beta b A lambda : ℝ} (hbeta : beta ≤ b) (hlambda : 0 < lambda)
    {f : NonnegativePhaseDensity d}
    (hf : ∀ z : Boltzmann.PhasePoint d,
      f z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2))) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      bolLocalSup beta f k) ≠ ⊤ :=
  tsum_latticeExponentialWeight_mul_ne_top hlambda (bolLocalSup beta f)
    (bolLocalSup_le_of_pointwise_gaussian hbeta hf)

end

end Boltzmann.Estimates
