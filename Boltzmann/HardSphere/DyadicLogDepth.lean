module

public import Boltzmann.HardSphere.SignedTimeDyadicCover

/-!
# Exact logarithmic depth for an inverse dyadic width

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the finite dyadic step after (9.28), printed pages 78--79.

Reuse the existing proved signed-time dyadic coverage theorem rather than
repeat its Archimedean argument or introduce another floor/ceiling choice.
Its exact scale inequality is equivalent to the inverse-width comparison,
and its absolute logarithm is exactly log(rho inverse) for 0<rho<=1.
The real cutoff is not rounded. The chosen depth need not be minimal;
rho=1 is included. This is only a numerical bridge for a finite sum, not
a source estimate or an asserted asymptotic comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.DyadicLogDepth

noncomputable section

/-- A genuine natural dyadic depth reaches the given real width, with
the exact logarithmic cost inherited from the proved finite cover. -/
theorem exists_dyadic_depth_le_log
    {rho : ℝ} (hrho : 0 < rho) (hrhoOne : rho ≤ 1) :
    ∃ N : ℕ, ((2 : ℝ) ^ N)⁻¹ ≤ rho ∧
      (N : ℝ) ≤ 1 + Real.log (rho⁻¹) / Real.log 2 := by
  obtain ⟨N, reaches, count, _⟩ :=
    SignedTimeDyadicCover.exists_signed_time_dyadic_cover hrho hrhoOne
  have power_positive : 0 < (2 : ℝ) ^ N := pow_pos (by norm_num) N
  have inverse_width : ((2 : ℝ) ^ N)⁻¹ ≤ rho :=
    (inv_le_iff_one_le_mul₀' power_positive).mpr reaches
  have log_identity : |Real.log rho| = Real.log (rho⁻¹) := by
    rw [abs_of_nonpos (Real.log_nonpos hrho.le hrhoOne), Real.log_inv]
  refine ⟨N, inverse_width, ?_⟩
  simpa only [log_identity] using count

end

end Boltzmann.HardSphere.DyadicLogDepth
