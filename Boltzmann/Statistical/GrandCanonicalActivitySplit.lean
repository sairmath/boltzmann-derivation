module

public import Boltzmann.Statistical.GrandCanonical

/-!
# Exact Boltzmann--Grad activity split behind equation (5.82)

After inserting (5.81) into (5.79), the coefficient on printed page 56 has
the scalar product

`epsilon^(-(d - 1) * n) * epsilon^((d - 1/2) * m)`.

The equality displayed in (5.82) splits this as the Boltzmann--Grad activity
at particle number `n - m` times `epsilon^(m/2)`.  The theorem below proves
the exact `ENNReal` form of that identity for the implementation
`boltzmannGradActivity d epsilon =
  (ENNReal.ofReal epsilon)⁻¹ ^ (d - 1)`.

The hypotheses retain the exact scalar dependencies: `1 <= d`, `m <= n`,
and `0 < epsilon`.  The paper assumes `2 <= d`, so it supplies the weaker
dimension premise used here.  The dimension premise is necessary for
identifying the natural subtraction in the activity exponent with the real
exponent `d - 1`; no statement is made for `d = 0`.  The case `m = n` is
included and leaves the zeroth power of the activity.

This module is scalar algebra only.  It does not prove the corrected
local-mass bound in (5.81), construct its factor, construct `H1` or a
cardinality majorant, or connect the equation-(5.80) candidate to an
equation-(5.79) integrand.  It does not exchange a sum and an integral, prove
measurability, reindex binomial or factorial coefficients, cancel the
partition function `Z`, or connect the independent real factorial tail to
`ENNReal`.  It supplies no initial-density identification, cutoff, forest,
cumulant, Proposition-5.18, or zero-time estimate, and it is not a proof of
equation (5.82) as a whole.
-/

@[expose] public section

namespace Boltzmann.Statistical

open scoped ENNReal

noncomputable section

set_option autoImplicit false

private theorem boltzmannGradActivity_mul_correctedLocalFactor
    {d : ℕ} {epsilon : ℝ} (hd : 1 ≤ d) (hepsilon : 0 < epsilon) :
    boltzmannGradActivity d epsilon *
        ENNReal.ofReal
          (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ))) =
      ENNReal.ofReal (Real.rpow epsilon (1 / 2 : ℝ)) := by
  have hexponent :
      (d : ℝ) - (1 / 2 : ℝ) = ((d - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) := by
    rw [Nat.cast_sub hd]
    ring
  have hfactor :
      Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ)) =
        epsilon ^ (d - 1) * Real.rpow epsilon (1 / 2 : ℝ) := by
    calc
      Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ)) =
          Real.rpow epsilon (((d - 1 : ℕ) : ℝ) + (1 / 2 : ℝ)) := by
        rw [hexponent]
      _ = Real.rpow epsilon ((d - 1 : ℕ) : ℝ) *
          Real.rpow epsilon (1 / 2 : ℝ) :=
        Real.rpow_add hepsilon _ _
      _ = epsilon ^ (d - 1) *
          Real.rpow epsilon (1 / 2 : ℝ) := by
        congr 1
        exact Real.rpow_natCast _ _
  have hx0 : ENNReal.ofReal epsilon ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hepsilon)
  have hxpow0 : ENNReal.ofReal epsilon ^ (d - 1) ≠ 0 :=
    pow_ne_zero _ hx0
  have hxpow_top : ENNReal.ofReal epsilon ^ (d - 1) ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hinvpow :
      (ENNReal.ofReal epsilon)⁻¹ ^ (d - 1) =
        (ENNReal.ofReal epsilon ^ (d - 1))⁻¹ :=
    ENNReal.inv_pow.symm
  rw [hfactor, ENNReal.ofReal_mul (pow_nonneg hepsilon.le _),
    ENNReal.ofReal_pow hepsilon.le]
  unfold boltzmannGradActivity
  rw [hinvpow, ← mul_assoc,
    ENNReal.inv_mul_cancel hxpow0 hxpow_top, one_mul]

/-- Exact scalar activity split from the first equality in equation (5.82),
including the boundary case `m = n`. -/
theorem boltzmannGradActivity_pow_mul_correctedLocalFactor_pow
    {d m n : ℕ} {epsilon : ℝ}
    (hd : 1 ≤ d) (hmn : m ≤ n) (hepsilon : 0 < epsilon) :
    boltzmannGradActivity d epsilon ^ n *
        ENNReal.ofReal
            (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ))) ^ m =
      boltzmannGradActivity d epsilon ^ (n - m) *
        ENNReal.ofReal (Real.rpow epsilon ((m : ℝ) / 2)) := by
  rw [← pow_sub_mul_pow (boltzmannGradActivity d epsilon) hmn,
    mul_assoc, ← mul_pow,
    boltzmannGradActivity_mul_correctedLocalFactor hd hepsilon]
  congr 1
  calc
    ENNReal.ofReal (Real.rpow epsilon (1 / 2 : ℝ)) ^ m =
        ENNReal.ofReal ((Real.rpow epsilon (1 / 2 : ℝ)) ^ m) :=
      (ENNReal.ofReal_pow (Real.rpow_nonneg hepsilon.le _) m).symm
    _ = ENNReal.ofReal (Real.rpow epsilon ((m : ℝ) / 2)) := by
      congr 1
      calc
        (Real.rpow epsilon (1 / 2 : ℝ)) ^ m =
            Real.rpow (Real.rpow epsilon (1 / 2 : ℝ)) (m : ℝ) :=
          (Real.rpow_natCast _ _).symm
        _ = Real.rpow epsilon ((1 / 2 : ℝ) * (m : ℝ)) :=
          (Real.rpow_mul hepsilon.le _ _).symm
        _ = Real.rpow epsilon ((m : ℝ) / 2) := by
          congr 1
          ring

end

end Boltzmann.Statistical
