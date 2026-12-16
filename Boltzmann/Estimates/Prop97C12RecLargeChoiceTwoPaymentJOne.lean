module

public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# The Choice 2 term of the J_1 comparison (cc, P12.11 / P12.5)

Locked arXiv:2408.07818v3, proof of Proposition 12.5 (printed pp. 133-135):
"by choosing one of the Choices 1–3, we get
`(υ/2)·#good − d·#{4} ≥ max((υ/2)X, (υ/2)Y − d·X, (L⁻¹υ/2)A − (d+1)(X+ΓY))`"
(12.10), applied to the J_1 pairs of the selected layer.

The actual Choice 2 certifies a good piece for every cyclic cluster other than
the root of its component, so its count is `Y ≤ G₂ + r` with a root debit `r`,
and its `{4}` count is `F₂ ≤ r + e` with a complement debit `e`.  Here:

* `jOne_cyclic_paid`: `υ/2 · Y ≤ (υ/2 · G₂ − d · F₂) + E₂` with the explicit
  debit `E₂ = (υ/2 + d) r + d e`;
* `jOne_three_choice_numeric`: with the true J_1 count
  `B ≤ G₃ + 2 (X + Γ Y)` and the Choice 3 bound `F₃ ≤ X`,
  `υ²/(8h) · B ≤ max(υ/2 · X, max(gain₂, gain₃)) + υΓ/(2h) · E₂`,
  `h = υ(Γ+1) + d`, where `gain_i = υ/2 · G_i − d · F_i` is the gain functional
  of (12.11).

The debit `υΓ/(2h) · E₂` stays explicit: the roots, the complement and the
Choice 1 word debits are paid by their own producers.  Nonclaims: no count, no
word and no Output; scalar comparison only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

/-- **The Choice 2 cyclic gain with its root and complement debits.** -/
theorem jOne_cyclic_paid (d Y G2 F2 r e : ℕ) (cyclic : Y ≤ G2 + r) (four : F2 ≤ r + e) :
    upsilon d / 2 * (Y : ℝ) ≤
      proposition1217Gain d G2 F2 + ((upsilon d / 2 + (d : ℝ)) * (r : ℝ) + (d : ℝ) * (e : ℝ)) := by
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have cyclicReal : (Y : ℝ) ≤ (G2 : ℝ) + (r : ℝ) := by exact_mod_cast cyclic
  have fourReal : (F2 : ℝ) ≤ (r : ℝ) + (e : ℝ) := by exact_mod_cast four
  have halfCyclic := mul_le_mul_of_nonneg_left cyclicReal (by positivity : (0 : ℝ) ≤ upsilon d / 2)
  have fourCost := mul_le_mul_of_nonneg_left fourReal dNonneg
  unfold proposition1217Gain
  linarith only [halfCyclic, fourCost]

/-- **The J_1 comparison with the actual Choice 2 term** (12.10). -/
theorem jOne_three_choice_numeric (d Gamma B X Y G2 F2 G3 F3 r e : ℕ)
    (count : B ≤ G3 + 2 * (X + Gamma * Y)) (four3 : F3 ≤ X)
    (cyclic : Y ≤ G2 + r) (four2 : F2 ≤ r + e) :
    let h := upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)
    let E2 := (upsilon d / 2 + (d : ℝ)) * (r : ℝ) + (d : ℝ) * (e : ℝ)
    upsilon d ^ 2 / (8 * h) * (B : ℝ) ≤
      max (upsilon d / 2 * (X : ℝ))
          (max (proposition1217Gain d G2 F2) (proposition1217Gain d G3 F3)) +
        upsilon d * (Gamma : ℝ) / (2 * h) * E2 := by
  intro h E2
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have gammaNonneg : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
  have xNonneg : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hPos : 0 < h := by
    have : 0 < upsilon d * ((Gamma : ℝ) + 1) := mul_pos uPos (by positivity)
    dsimp only [h]
    linarith only [this, dNonneg]
  set M := max (upsilon d / 2 * (X : ℝ))
    (max (proposition1217Gain d G2 F2) (proposition1217Gain d G3 F3)) with hM
  have first : upsilon d / 2 * (X : ℝ) ≤ M := le_max_left _ _
  have second : proposition1217Gain d G2 F2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have third : proposition1217Gain d G3 F3 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have MNonneg : 0 ≤ M := le_trans (by positivity) first
  -- The Choice 2 term and the Choice 3 term against the same `M`.
  have yPaid : upsilon d / 2 * (Y : ℝ) ≤ M + E2 := by
    have := jOne_cyclic_paid d Y G2 F2 r e cyclic four2
    dsimp only [E2]
    linarith only [this, second]
  have gPaid : upsilon d / 2 * (G3 : ℝ) ≤ M + (d : ℝ) * (X : ℝ) := by
    have fourReal : (F3 : ℝ) ≤ X := by exact_mod_cast four3
    have cost := mul_le_mul_of_nonneg_left fourReal dNonneg
    have : upsilon d / 2 * (G3 : ℝ) = proposition1217Gain d G3 F3 + (d : ℝ) * (F3 : ℝ) := by
      unfold proposition1217Gain; ring
    linarith only [this, third, cost]
  have countReal : (B : ℝ) ≤ (G3 : ℝ) + 2 * ((X : ℝ) + (Gamma : ℝ) * (Y : ℝ)) := by
    exact_mod_cast count
  -- `υ² B ≤ (6υ + 4υΓ + 4d) M + 4υΓ E₂ ≤ 8h M + 4υΓ E₂`.
  have weighted : upsilon d ^ 2 * (B : ℝ) ≤
      upsilon d ^ 2 * ((G3 : ℝ) + 2 * ((X : ℝ) + (Gamma : ℝ) * (Y : ℝ))) :=
    mul_le_mul_of_nonneg_left countReal (by positivity)
  have termG : upsilon d ^ 2 * (G3 : ℝ) ≤ 2 * upsilon d * (M + (d : ℝ) * (X : ℝ)) := by
    have := mul_le_mul_of_nonneg_left gPaid (by positivity : (0 : ℝ) ≤ 2 * upsilon d)
    nlinarith only [this]
  have termY : upsilon d ^ 2 * ((Gamma : ℝ) * (Y : ℝ)) ≤
      2 * upsilon d * (Gamma : ℝ) * (M + E2) := by
    have := mul_le_mul_of_nonneg_left yPaid
      (by positivity : (0 : ℝ) ≤ 2 * upsilon d * (Gamma : ℝ))
    nlinarith only [this]
  have termX : upsilon d * (X : ℝ) ≤ 2 * M := by linarith only [first]
  have termDX : (d : ℝ) * (upsilon d * (X : ℝ)) ≤ (d : ℝ) * (2 * M) :=
    mul_le_mul_of_nonneg_left termX dNonneg
  have cleared : upsilon d ^ 2 * (B : ℝ) ≤ 8 * h * M + 4 * upsilon d * (Gamma : ℝ) * E2 := by
    have uXM : upsilon d * (upsilon d * (X : ℝ)) ≤ upsilon d * (2 * M) :=
      mul_le_mul_of_nonneg_left termX uPos.le
    have spare : (6 * upsilon d + 4 * upsilon d * (Gamma : ℝ) + 4 * (d : ℝ)) * M ≤ 8 * h * M := by
      apply mul_le_mul_of_nonneg_right _ MNonneg
      dsimp only [h]
      nlinarith only [uPos, gammaNonneg, dNonneg, mul_nonneg uPos.le gammaNonneg]
    nlinarith only [weighted, termG, termY, uXM, termDX, spare]
  have eightPos : 0 < 8 * h := by positivity
  calc
    upsilon d ^ 2 / (8 * h) * (B : ℝ) = upsilon d ^ 2 * (B : ℝ) / (8 * h) := by ring
    _ ≤ (8 * h * M + 4 * upsilon d * (Gamma : ℝ) * E2) / (8 * h) :=
      div_le_div_of_nonneg_right cleared eightPos.le
    _ = M + upsilon d * (Gamma : ℝ) / (2 * h) * E2 := by
      field_simp
      ring

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
