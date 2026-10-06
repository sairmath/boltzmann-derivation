module

public import Boltzmann.Estimates.PageSixtyTwoStepTwoFixedScales

/-!
# The fixed polylogarithmic form of the Proposition-5.18 initial cap

Definition 1.6(3), equation (1.32), defines the terminal particle cap by the
printed real value `A_L = |log epsilon|` and relates each earlier particle cap
to the next one through two natural-number powers of exponent `10 * d`.
The exact recurrence formalized by `proposition325_A_eq_terminal_pow` therefore
expresses `A_0` using the natural exponent

```text
((10 * d)^2)^L.
```

This module preserves that exponent as a natural number.  It is cast to a
real number only at the outer exponent of `|log epsilon|`, where Lean's
`Real.rpow` representation agrees with the real-power interface consumed by
the scalar epsilon-threshold lemmas.  The terminal comparison uses precisely
the lower floor direction `A_L <= |log epsilon|` supplied by
`A_terminal_cast_le_log`; it does not replace the floor semantics recorded by
`A_terminal_spec` with a real-valued particle cap.

The dimension `d` and layer count `L` precede the later compatible parameter
block in both public statements.  Thus their fixed exponent may be chosen
before an epsilon threshold while the parameter block, its epsilon, and its
natural cap vary afterward.

This module does not choose `d`, `L`, or the parameter hierarchy of
Definition 1.6, construct a compatible parameter block, prove a finite set has
cardinality at most `A_0`, prove Proposition 5.18, or prove or silently repair
the inequality printed as equation (5.81).
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule

noncomputable section

set_option autoImplicit false

private theorem A_zero_cast_le_absLog_rpow_raw
    (parameters : Proposition325Parameters) :
    (parameters.A 0 : ℝ) ≤
      |Real.log parameters.epsilon| ^
        ((((10 * parameters.scaleDimension) ^ 2) ^ parameters.L : ℕ) : ℝ) := by
  let exponent : ℕ :=
    ((10 * parameters.scaleDimension) ^ 2) ^ parameters.L
  have hrecurrence : parameters.A 0 =
      parameters.A parameters.L ^ exponent := by
    simpa [exponent] using
      proposition325_A_eq_terminal_pow parameters (k := 0) (Nat.zero_le _)
  calc
    (parameters.A 0 : ℝ) =
        (parameters.A parameters.L : ℝ) ^ exponent := by
      rw [hrecurrence]
      norm_cast
    _ ≤ |Real.log parameters.epsilon| ^ exponent :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) parameters.A_terminal_cast_le_log _
    _ = |Real.log parameters.epsilon| ^ (exponent : ℝ) := by
      rw [Real.rpow_natCast]
    _ = |Real.log parameters.epsilon| ^
        ((((10 * parameters.scaleDimension) ^ 2) ^ parameters.L : ℕ) : ℝ) := by
      rfl

/-- For fixed dimension and layer count, the layer-zero particle cap is at
most the matching fixed real power of the terminal logarithm for every later
compatible parameter block.  The recurrence exponent is a natural number;
only its final use as a `Real.rpow` exponent is real-valued. -/
theorem proposition518_A_zero_cast_le_absLog_rpow_fixedScales
    (d L : ℕ) (parameters : Proposition325Parameters)
    (hd : parameters.DimensionCompatible d) (hL : parameters.L = L) :
    (parameters.A 0 : ℝ) ≤
      |Real.log parameters.epsilon| ^
        ((((10 * d) ^ 2) ^ L : ℕ) : ℝ) := by
  have hscale : parameters.scaleDimension = d := hd
  simpa [hscale, hL] using A_zero_cast_le_absLog_rpow_raw parameters

/-- Every finite set already known to satisfy the Proposition-5.18 `A_0`
cap obeys the corresponding fixed polylogarithmic cardinality bound.  This
theorem consumes, rather than proves, the natural-cardinality premise. -/
theorem proposition518_finset_card_cast_le_absLog_rpow_of_le_A_zero_fixedScales
    (d L : ℕ) (parameters : Proposition325Parameters)
    (hd : parameters.DimensionCompatible d) (hL : parameters.L = L)
    {ι : Type*} (H : Finset ι) (hH : H.card ≤ parameters.A 0) :
    (H.card : ℝ) ≤
      |Real.log parameters.epsilon| ^
        ((((10 * d) ^ 2) ^ L : ℕ) : ℝ) := by
  calc
    (H.card : ℝ) ≤ (parameters.A 0 : ℝ) := by exact_mod_cast hH
    _ ≤ |Real.log parameters.epsilon| ^
        ((((10 * d) ^ 2) ^ L : ℕ) : ℝ) :=
      proposition518_A_zero_cast_le_absLog_rpow_fixedScales
        d L parameters hd hL

end


end Boltzmann.Estimates
