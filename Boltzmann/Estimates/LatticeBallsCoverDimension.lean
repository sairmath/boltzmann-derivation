import Mathlib.Algebra.Order.Round
import Boltzmann.Estimates.BolToL1

/-!
# The exact dimension range of the lattice-ball cover

Equation (1.15) uses Euclidean closed unit balls centered at the integer
lattice.  Rounding every coordinate to a nearest integer shows that their
covering radius is at most `sqrt d / 2`, so they cover in dimensions at most
four.  Conversely, when `5 <= d`, the center of an integer lattice cell has
distance at least `sqrt d / 2 > 1` from every lattice point.  Thus the formal
covering premise holds exactly when `d <= 4`.

This result records the obstruction in the printed Euclidean-ball norm; it is
not a repair of the paper's statement for every `d >= 2`.  In particular, it
does not replace the balls by cubes, enlarge their radius, or refine the
lattice.  It only allows the existing conditional estimate to discharge its
covering premise in dimensions zero through four.
-/

namespace Boltzmann.Estimates

open Boltzmann.Kinetic

noncomputable section

private theorem latticeBallsCover_of_dimension_le_four
    {d : ℕ} (hd : d ≤ 4) : LatticeBallsCover d := by
  intro x
  let k : Fin d → ℤ := fun i ↦ round (x i)
  refine ⟨k, ?_⟩
  have hcoordinate : ∀ i : Fin d,
      |x i - (k i : ℝ)| ≤ (1 : ℝ) / 2 := by
    intro i
    exact abs_sub_round (x i)
  have hsum :
      ∑ i : Fin d,
          ((x - Boltzmann.Kinetic.latticePosition k) i) ^ 2 ≤ 1 := by
    calc
      ∑ i : Fin d,
          ((x - Boltzmann.Kinetic.latticePosition k) i) ^ 2 ≤
          ∑ _i : Fin d, ((1 : ℝ) / 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have habs :
            |(x - Boltzmann.Kinetic.latticePosition k) i| ≤
              (1 : ℝ) / 2 := by
          simpa [k, Boltzmann.Kinetic.latticePosition] using hcoordinate i
        have habs_nonneg :
            0 ≤ |(x - Boltzmann.Kinetic.latticePosition k) i| := abs_nonneg _
        nlinarith [sq_abs ((x - Boltzmann.Kinetic.latticePosition k) i)]
      _ = (d : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      _ ≤ 1 := by
        have hdreal : (d : ℝ) ≤ 4 := by exact_mod_cast hd
        linarith
  have hsq :
      ‖x - Boltzmann.Kinetic.latticePosition k‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hsum
  nlinarith [norm_nonneg (x - Boltzmann.Kinetic.latticePosition k)]

private theorem not_latticeBallsCover_of_five_le
    {d : ℕ} (hd : 5 ≤ d) : ¬ LatticeBallsCover d := by
  intro hcover
  let center : Boltzmann.Position d :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _i ↦ (1 : ℝ) / 2)
  obtain ⟨k, hk⟩ := hcover center
  have hcoordinate : ∀ i : Fin d,
      (1 : ℝ) / 2 ≤ |(1 : ℝ) / 2 - (k i : ℝ)| := by
    intro i
    have hnear := round_le ((1 : ℝ) / 2) (k i)
    norm_num at hnear
    exact hnear
  have hsum :
      (d : ℝ) / 4 ≤
        ∑ i : Fin d,
          ((center - Boltzmann.Kinetic.latticePosition k) i) ^ 2 := by
    calc
      (d : ℝ) / 4 = ∑ _i : Fin d, ((1 : ℝ) / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      _ ≤ ∑ i : Fin d,
          ((center - Boltzmann.Kinetic.latticePosition k) i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have habs :
            (1 : ℝ) / 2 ≤
              |(center - Boltzmann.Kinetic.latticePosition k) i| := by
          simpa [center, Boltzmann.Kinetic.latticePosition] using hcoordinate i
        have habs_nonneg :
            0 ≤ |(center - Boltzmann.Kinetic.latticePosition k) i| :=
          abs_nonneg _
        nlinarith [sq_abs ((center - Boltzmann.Kinetic.latticePosition k) i)]
  have hsq :
      (d : ℝ) / 4 ≤
        ‖center - Boltzmann.Kinetic.latticePosition k‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hsum
  have hdreal : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnorm : 1 < ‖center - Boltzmann.Kinetic.latticePosition k‖ := by
    nlinarith [norm_nonneg (center - Boltzmann.Kinetic.latticePosition k)]
  exact (not_lt_of_ge hk) hnorm

/-- The Euclidean closed unit balls around the integer lattice cover position
space exactly in dimensions at most four. -/
theorem latticeBallsCover_iff_dimension_le_four {d : ℕ} :
    LatticeBallsCover d ↔ d ≤ 4 := by
  constructor
  · intro hcover
    by_contra hd
    exact not_latticeBallsCover_of_five_le (by omega) hcover
  · exact latticeBallsCover_of_dimension_le_four

end

end Boltzmann.Estimates
