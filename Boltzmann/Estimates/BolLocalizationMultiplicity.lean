module

public import Boltzmann.Estimates.BolLocalizationShift

/-!
# Exact multiplicity of Euclidean lattice neighborhoods

Source: the summation after (A.10), complete printed pages 188--189 of
locked arXiv:2408.07818v3. This is a derived reindexing prerequisite,
not the density estimate (A.5). The exact Euclidean neighborhood and
the original pointwise Bol-norm are unchanged.

Translation identifies an incident center-and-neighbor pair with its
displacement and its neighbor. Thus every local supremum occurs exactly
as many times as there are lattice points in the radius-R ball at zero.
The ball is genuinely finite; no finiteness of the function or its sum
is assumed. No covering, regularity, or dimension restriction is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem latticePosition_sub (j k : Fin d → ℤ) :
    latticePosition (j - k) = latticePosition j - latticePosition k := by
  ext i
  simp [latticePosition]

private theorem latticePosition_zero :
    latticePosition (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [latticePosition]

/-- The exact incident-pair carrier is equivalent to a displacement in the
Euclidean ball at zero together with an arbitrary target lattice point. -/
def latticeNeighborhoodSigmaEquiv (R : ℝ) :
    (Σ k : Fin d → ℤ, {j : Fin d → ℤ //
      ‖latticePosition j - latticePosition k‖ ≤ R}) ≃
      ({q : Fin d → ℤ // ‖latticePosition q‖ ≤ R} × (Fin d → ℤ)) where
  toFun p := (⟨p.2.1 - p.1, by
    rw [latticePosition_sub]
    exact p.2.2⟩, p.2.1)
  invFun p := ⟨p.2 - p.1.1, ⟨p.2, by
    rw [latticePosition_sub, sub_sub_cancel]
    exact p.1.2⟩⟩
  left_inv p := by
    rcases p with ⟨k, j, hj⟩
    apply Sigma.ext (sub_sub_cancel j k)
    exact (Subtype.heq_iff_coe_eq (fun q => by simp)).mpr rfl
  right_inv p := by
    rcases p with ⟨⟨q, hq⟩, j⟩
    simp

/-- The exact neighborhood double sum has constant, genuinely finite
multiplicity. The equality remains valid for infinite ENNReal sums. -/
theorem tsum_latticePosition_neighborhood (R : ℝ)
    (F : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' k : Fin d → ℤ,
      ∑' j : {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R}, F j.1) =
      (Nat.card {q : Fin d → ℤ // ‖latticePosition q‖ ≤ R} : ℝ≥0∞) *
        ∑' j : Fin d → ℤ, F j := by
  classical
  have finiteBall : {q : Fin d → ℤ | ‖latticePosition q‖ ≤ R}.Finite := by
    simpa only [latticePosition_zero, sub_zero] using
      finite_latticePosition_neighborhood (0 : Fin d → ℤ) R
  letI : Fintype {q : Fin d → ℤ // ‖latticePosition q‖ ≤ R} := finiteBall.fintype
  calc
    _ = ∑' p : Σ k : Fin d → ℤ,
        {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R}, F p.2.1 :=
      (ENNReal.tsum_sigma' _).symm
    _ = ∑' p : {q : Fin d → ℤ // ‖latticePosition q‖ ≤ R} × (Fin d → ℤ), F p.2 :=
      (latticeNeighborhoodSigmaEquiv R).tsum_eq (fun p => F p.2)
    _ = ∑' _q : {q : Fin d → ℤ // ‖latticePosition q‖ ≤ R}, ∑' j : Fin d → ℤ, F j :=
      ENNReal.tsum_prod (f := fun (_q : {q : Fin d → ℤ //
        ‖latticePosition q‖ ≤ R}) (j : Fin d → ℤ) => F j)
    _ = _ := by
      simp [tsum_fintype, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- The summation bridge for the nearby local suprema in Appendix A,
with the original pointwise Bol-norm and exact Euclidean multiplicity. -/
theorem tsum_neighborhood_bolLocalSup_eq_card_mul_bolNorm (beta R : ℝ)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∑' k : Fin d → ℤ,
      ∑' j : {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R},
        bolLocalSup beta f j.1) =
      (Nat.card {q : Fin d → ℤ // ‖latticePosition q‖ ≤ R} : ℝ≥0∞) * bolNorm beta f :=
  tsum_latticePosition_neighborhood R (bolLocalSup beta f)

/-- The exact Euclidean ball embeds in the integer coordinate box. The
resulting explicit polynomial count does not replace its original carrier. -/
theorem natCard_latticePosition_ball_le {R : ℝ} (hR : 0 ≤ R) :
    Nat.card {q : Fin d → ℤ // ‖latticePosition q‖ ≤ R} ≤
      (2 * (Int.ceil R).toNat + 1) ^ d := by
  classical
  let coordinateBox := {z : ℤ // z ∈ Finset.Icc (-Int.ceil R) (Int.ceil R)}
  let embed : {q : Fin d → ℤ // ‖latticePosition q‖ ≤ R} →
      (Fin d → coordinateBox) := fun q i => ⟨q.1 i, by
    have coordinate : |(q.1 i : ℝ)| ≤ R := by
      have component := PiLp.norm_apply_le (latticePosition q.1) i
      have component' : |(q.1 i : ℝ)| ≤ ‖latticePosition q.1‖ := by
        simpa [latticePosition, Real.norm_eq_abs] using component
      exact component'.trans q.2
    have sides := abs_le.mp (coordinate.trans (Int.le_ceil R))
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast sides.1
    · exact_mod_cast sides.2⟩
  have injective : Function.Injective embed := by
    intro q r h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  have ceil_nonneg : 0 ≤ Int.ceil R := Int.ceil_nonneg hR
  calc
    _ ≤ Nat.card (Fin d → coordinateBox) :=
      Nat.card_le_card_of_injective embed injective
    _ = (2 * (Int.ceil R).toNat + 1) ^ d := by
      rw [Nat.card_fun]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin, coordinateBox,
        Fintype.card_coe, Int.card_Icc]
      congr 1
      omega

/-- The same exact local-supremum double sum obeys the explicit polynomial
multiplicity bound, without any finite-norm or continuity premise. -/
theorem tsum_neighborhood_bolLocalSup_le_polynomial_mul_bolNorm
    (beta : ℝ) {R : ℝ} (hR : 0 ≤ R) (f : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∑' k : Fin d → ℤ,
      ∑' j : {j : Fin d → ℤ // ‖latticePosition j - latticePosition k‖ ≤ R},
        bolLocalSup beta f j.1) ≤
      ((2 * (Int.ceil R).toNat + 1) ^ d : ℕ) * bolNorm beta f := by
  rw [tsum_neighborhood_bolLocalSup_eq_card_mul_bolNorm]
  exact mul_le_mul_left (by exact_mod_cast natCard_latticePosition_ball_le (d := d) hR) _

end

end Boltzmann.Estimates
