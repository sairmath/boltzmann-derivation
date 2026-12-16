module

public import Boltzmann.Estimates.PageSixtyTwoStepTwoFixedScales

/-!
# Terminal-to-initial particle-cap range for Proposition 5.18

Definition 1.6(3), equation (1.32) on printed page 14, fixes the terminal
particle cap by `A_L = |log epsilon|` and relates every preceding `A_ell` to
the next layer through the exact `Lambda_ell` power recurrences.  On the
natural cardinality carrier used in Lean, `A_terminal_spec` records precisely
which natural numbers lie below the printed real terminal value.

Proposition 5.18 on printed page 54 quantifies over each initial label set
`Q0` satisfying `|Q0| <= A_0`.  For an already existing compatible parameter
record in positive dimension, the exact equation-(1.32) recurrence first
shows `A_L <= A_0`.  Consequently, if `H` is any subset of the literal
one-based carrier `[s]` and `(s : Real) <= |log epsilon|`, then
`|H| <= s <= A_L <= A_0`.  The second public theorem freezes this complete
range bridge without replacing the paper's real terminal cap by an
unrecorded rounding convention.

These statements are conditional on the parameter record, dimension
compatibility, positive dimension, the typed subset, and the displayed
logarithmic range.  They do not choose the dimension, layer count, epsilon,
or hierarchy of Definition 1.6; construct a compatible parameter record;
prove the logarithmic range or a Proposition-5.18 cumulant estimate; identify
`H` with a particular `Q0`, `H0`, or `H1` from the paper's expansion; or
establish any forest, analytic, correlation, or zero-time bound.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule

set_option autoImplicit false

/-- In positive compatible dimension, the terminal equation-(1.32) particle
cap is below the layer-zero particle cap. -/
theorem A_terminal_le_A_zero
    {d : ℕ} (parameters : Proposition325Parameters)
    (hd : parameters.DimensionCompatible d) (hdpos : 1 ≤ d) :
    parameters.A parameters.L ≤ parameters.A 0 := by
  have hAL : 0 < parameters.A parameters.L :=
    parameters.A_positive parameters.L le_rfl
  have hscale : parameters.scaleDimension = d := hd
  have hbase : 0 < (10 * parameters.scaleDimension) ^ 2 := by
    rw [hscale]
    positivity
  rw [proposition325_A_eq_terminal_pow parameters le_rfl,
    proposition325_A_eq_terminal_pow parameters (Nat.zero_le _)]
  apply Nat.pow_le_pow_right hAL
  apply Nat.pow_le_pow_right hbase
  omega

/-- Every subset of `[s]` is below `A 0` whenever `s` is below the terminal
natural particle cap. -/
private theorem paperLabelSubset_card_le_A_zero_of_le_terminal
    {d s : ℕ} (parameters : Proposition325Parameters)
    (hd : parameters.DimensionCompatible d) (hdpos : 1 ≤ d)
    (H : PaperLabelSubset s) (hs : s ≤ parameters.A parameters.L) :
    H.1.card ≤ parameters.A 0 := by
  calc
    H.1.card ≤ (paperParticleLabelSet s).card :=
      Finset.card_le_card (Finset.mem_powerset.mp H.2)
    _ = s := by simp [paperParticleLabelSet]
    _ ≤ parameters.A parameters.L := hs
    _ ≤ parameters.A 0 := A_terminal_le_A_zero parameters hd hdpos

/-- The source-facing real logarithmic range supplies the `A 0` cardinality
premise for every retained subset of the literal carrier `[s]`. -/
theorem paperLabelSubset_card_le_A_zero_of_cast_le_log
    {d s : ℕ} (parameters : Proposition325Parameters)
    (hd : parameters.DimensionCompatible d) (hdpos : 1 ≤ d)
    (H : PaperLabelSubset s)
    (hslog : (s : ℝ) ≤ |Real.log parameters.epsilon|) :
    H.1.card ≤ parameters.A 0 :=
  paperLabelSubset_card_le_A_zero_of_le_terminal
    parameters hd hdpos H ((parameters.A_terminal_spec s).2 hslog)

end Boltzmann.Estimates
