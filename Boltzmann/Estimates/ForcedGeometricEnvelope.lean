module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
# A forced geometric envelope with an explicit larger decay ratio

Source-facing use: locked arXiv:2408.07818v3, complete printed pages
5--7 and 188--189, the spatial-gradient step after (A.10).
The actual physical derivative comparison has a density-error forcing
term. This elementary implication controls its scalar envelope without
discarding that forcing or assuming an unforced contraction.

A nonnegative initial envelope and forcing coefficient, with
0 <= r < q, give the explicit bound (u(0)+C/(q-r))*q^n.
The actual derivative induction must still construct an envelope and
prove the displayed recurrence from its physical inputs. No physical
derivative convergence, differentiability of a limit, equation or
ordinary norm is claimed by this scalar lemma alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

/-- A geometric forcing at ratio r is absorbed into the explicit
prefactor at a strictly larger ratio q. No forcing term is omitted. -/
theorem le_geometric_of_forced_geometric_recurrence
    {u : ℕ → ℝ} {r q C : ℝ}
    (hr : 0 ≤ r) (hrq : r < q) (hC : 0 ≤ C) (hu : 0 ≤ u 0)
    (hstep : ∀ n : ℕ, u (n+1) ≤ r * u n + C * r ^ n) :
    ∀ n : ℕ, u n ≤ (u 0 + C / (q-r)) * q ^ n := by
  let D := u 0 + C / (q-r)
  have hgap : 0 < q-r := sub_pos.mpr hrq
  have hquot : (q-r) * (C / (q-r)) = C := by
    field_simp
  have hforcing : r * D + C ≤ q * D := by
    have hprod : 0 ≤ (q-r) * u 0 := mul_nonneg hgap.le hu
    dsimp only [D]
    nlinarith
  intro n
  change u n ≤ D * q ^ n
  induction n with
  | zero =>
      simpa only [pow_zero, mul_one, D] using
        le_add_of_nonneg_right (div_nonneg hC hgap.le)
  | succ n ih =>
      calc
        u (n+1) ≤ r * u n + C * r ^ n := hstep n
        _ ≤ r * (D * q ^ n) + C * q ^ n :=
          add_le_add (mul_le_mul_of_nonneg_left ih hr)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrq.le n) hC)
        _ = (r * D + C) * q ^ n := by ring
        _ ≤ (q * D) * q ^ n :=
          mul_le_mul_of_nonneg_right hforcing (pow_nonneg (hr.trans hrq.le) n)
        _ = D * q ^ (n+1) := by rw [pow_succ]; ring

end Boltzmann.Kinetic
