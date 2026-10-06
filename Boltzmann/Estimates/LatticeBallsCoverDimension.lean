module

public import Mathlib.Algebra.Order.Round
public import Boltzmann.Estimates.BolToL1

/-!
# Author-corrected all-dimensional lattice coverage

Equation (1.15) retains the Euclidean norm and, by author clarification,
uses closed balls of radius `sqrt(d)` about the original integer lattice.
Coordinatewise rounding proves coverage in every natural dimension.

The previous unit-ball obstruction is retained below only for explicitly
named legacy unit-radius definitions. It does not describe the corrected
`bolNorm` or its covering premise.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

/-- Historical unit-radius covering predicate, before the author correction. -/
def LegacyUnitLatticeBallsCover (d : ℕ) : Prop :=
  ∀ x : Boltzmann.Position d, ∃ k : Fin d → ℤ, ‖x - latticePosition k‖ ≤ 1

/-- Historical unit-radius cell used only to retain the old counterexamples. -/
def legacyUnitLatticeCell (d : ℕ) (k : Fin d → ℤ) : Set (Boltzmann.PhasePoint d) :=
  {z | ‖z.1 - latticePosition k‖ ≤ 1}

/-- Historical unit-radius local supremum; this is not corrected equation (1.15). -/
def legacyUnitBolLocalSup {d : ℕ} (beta : ℝ)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ 1},
    bolIntegrand beta f z.1

/-- Historical unit-radius lattice sum, separate from the paper's corrected norm. -/
def legacyUnitBolNorm {d : ℕ} (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, legacyUnitBolLocalSup beta f k

/-- The signed historical unit-radius seminorm. -/
def legacyUnitBolNormReal {d : ℕ} (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ) : ℝ≥0∞ :=
  legacyUnitBolNorm beta (fun z ↦ ENNReal.ofReal |f z|)

private theorem latticeBallsCover_of_dimension_le_four
    {d : ℕ} (hd : d ≤ 4) : LegacyUnitLatticeBallsCover d := by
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
    {d : ℕ} (hd : 5 ≤ d) : ¬ LegacyUnitLatticeBallsCover d := by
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
theorem legacyUnitLatticeBallsCover_iff_dimension_le_four {d : ℕ} :
    LegacyUnitLatticeBallsCover d ↔ d ≤ 4 := by
  constructor
  · intro hcover
    by_contra hd
    exact not_latticeBallsCover_of_five_le (by omega) hcover
  · exact latticeBallsCover_of_dimension_le_four

/-- Rounding gives genuine coverage for the author-corrected Euclidean radius
`sqrt(d)` in every dimension, including zero. -/
theorem latticeBallsCover_all_dimensions (d : ℕ) : LatticeBallsCover d := by
  intro x
  let k : Fin d → ℤ := fun i ↦ round (x i)
  refine ⟨k, ?_⟩
  have hsum : ∑ i : Fin d, ((x - latticePosition k) i) ^ 2 ≤ (d : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin d, ((1 : ℝ) / 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _hi
        have coordinate : |(x - latticePosition k) i| ≤ (1 : ℝ) / 2 := by
          simpa [k, latticePosition] using abs_sub_round (x i)
        nlinarith [sq_abs ((x - latticePosition k) i),
          abs_nonneg ((x - latticePosition k) i)]
      _ = (d : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have square : ‖x - latticePosition k‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hsum
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ),
    norm_nonneg (x - latticePosition k)]

end

end Boltzmann.Estimates
