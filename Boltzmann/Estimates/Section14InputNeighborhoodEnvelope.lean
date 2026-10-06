module

public import Boltzmann.Estimates.Section14InputGaussianEnvelope
public import Boltzmann.Estimates.BolLocalizationMultiplicity
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Continuous input envelopes for the actual diameter comparison in P14.5 -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

private def bump {d : ℕ} (cell : Fin d → ℤ) (x : Position d) : ℝ :=
  max 0 (min 1 (2 + Real.sqrt (d : ℝ) - ‖x - latticePosition cell‖))

private theorem bump_nonnegative {d : ℕ} (cell : Fin d → ℤ) (x : Position d) : 0 ≤ bump cell x :=
  le_max_left _ _

private theorem bump_le_one {d : ℕ} (cell : Fin d → ℤ) (x : Position d) : bump cell x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

/-- A continuous radius-one envelope built from the actual input's Bol
cells. Its finite neighboring-cell norm will retain spatial summability
in P14.5's original input-product difference, rather than replacing the
input or its true gradient by a spatially constant Gaussian. -/
def section14InputNeighborhoodEnvelope {d : ℕ} (beta : ℝ) (input : PhasePoint d → ℝ)
    (z : PhasePoint d) : ℝ :=
  Real.exp (-beta * ‖z.2‖ ^ 2) * ∑' cell : Fin d → ℤ,
    (bolLocalSup beta (fun w => ENNReal.ofReal |input w|) cell).toReal * bump cell z.1

private theorem summable_coefficients {d : ℕ} {beta : ℝ} {input : PhasePoint d → ℝ}
    (finite : bolNormReal beta input ≠ ⊤) :
    Summable (fun cell : Fin d → ℤ => (bolLocalSup beta (fun w => ENNReal.ofReal |input w|) cell).toReal) :=
  ENNReal.summable_toReal finite

private theorem summable_bumps {d : ℕ} {beta : ℝ} {input : PhasePoint d → ℝ}
    (finite : bolNormReal beta input ≠ ⊤) (x : Position d) :
    Summable (fun cell : Fin d → ℤ => (bolLocalSup beta (fun w => ENNReal.ofReal |input w|) cell).toReal * bump cell x) := by
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (bump_nonnegative _ _))
    (fun cell => ?_) (summable_coefficients finite)
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (bump_le_one cell x)

/-- The actual finite Bol norm makes the continuous lattice envelope
jointly continuous, even when the underlying gradient is only measurable. -/
theorem continuous_section14InputNeighborhoodEnvelope {d : ℕ} {beta : ℝ} {input : PhasePoint d → ℝ}
    (finite : bolNormReal beta input ≠ ⊤) : Continuous (section14InputNeighborhoodEnvelope beta input) := by
  have series : Continuous (fun x : Position d => ∑' cell : Fin d → ℤ,
      (bolLocalSup beta (fun w => ENNReal.ofReal |input w|) cell).toReal * bump cell x) := by
    apply continuous_tsum (fun _ => by unfold bump; fun_prop) (summable_coefficients finite)
    intro cell x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (bump_nonnegative _ _))]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (bump_le_one cell x)
  exact (by fun_prop : Continuous (fun z : PhasePoint d => Real.exp (-beta * ‖z.2‖ ^ 2))).mul
    (series.comp continuous_fst)

/-- The actual neighborhood envelope is nonnegative at every phase point. -/
theorem section14InputNeighborhoodEnvelope_nonnegative {d : ℕ} (beta : ℝ) (input : PhasePoint d → ℝ) (z : PhasePoint d) :
    0 ≤ section14InputNeighborhoodEnvelope beta input z := by
  exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (bump_nonnegative _ _)))

/-- Every input value at the same velocity within distance one is bounded
by this envelope at the original position. The actual surface-position
bound n*epsilon<=1 supplies this neighborhood in P14.5. -/
theorem section14_input_nearby_le_envelope {d : ℕ} {beta : ℝ} {input : PhasePoint d → ℝ}
    (finite : bolNormReal beta input ≠ ⊤) (x y : Position d) (v : Velocity d)
    (near : ‖y-x‖ ≤ 1) : |input (y,v)| ≤ section14InputNeighborhoodEnvelope beta input (x,v) := by
  obtain ⟨cell,inside⟩ := latticeBallsCover_all_dimensions d y
  have cellFinite : bolLocalSup beta (fun w => ENNReal.ofReal |input w|) cell ≠ ⊤ :=
    ne_top_of_le_ne_top finite (ENNReal.le_tsum cell)
  have source := le_gaussian_mul_bolLocalSup (beta := beta) (z := (y,v)) (fun w => ENNReal.ofReal |input w|) cell inside
  have realSource := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top cellFinite) source
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at realSource
  have distance : ‖x-latticePosition cell‖ ≤ 1+Real.sqrt (d : ℝ) := by
    have triangle := norm_sub_le_norm_sub_add_norm_sub x y (latticePosition cell)
    rw [norm_sub_rev x y] at triangle
    linarith
  have bumpOne : bump cell x = 1 := by
    unfold bump
    rw [min_eq_left (by linarith), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  have coefficient : (bolLocalSup beta (fun w => ENNReal.ofReal |input w|) cell).toReal ≤
      ∑' j : Fin d → ℤ, (bolLocalSup beta (fun w => ENNReal.ofReal |input w|) j).toReal * bump j x := by
    simpa only [bumpOne, mul_one] using (summable_bumps finite x).le_tsum cell
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg (bump_nonnegative j x))
  exact realSource.trans (mul_le_mul_of_nonneg_left coefficient (Real.exp_nonneg _))

/-- The envelope's Bol norm costs exactly a finite, dimension-only
lattice-neighborhood multiplicity. This supplies summable density and
true-gradient inputs to the existing zero-radius tree bound in P14.5. -/
theorem section14InputNeighborhoodEnvelope_bol_bound {d : ℕ} {beta : ℝ} {input : PhasePoint d → ℝ}
    (finite : bolNormReal beta input ≠ ⊤) :
    bolNormReal beta (section14InputNeighborhoodEnvelope beta input) ≤
      (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 2 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) * bolNormReal beta input := by
  let f : PhasePoint d → ℝ≥0∞ := fun w => ENNReal.ofReal |input w|
  have cellFinite (cell : Fin d → ℤ) : bolLocalSup beta f cell ≠ ⊤ :=
    ne_top_of_le_ne_top finite (ENNReal.le_tsum cell)
  have point (cell : Fin d → ℤ) (z : PhasePoint d) (inside : ‖z.1-latticePosition cell‖ ≤ Real.sqrt (d : ℝ)) :
      bolIntegrand beta (fun w => ENNReal.ofReal |section14InputNeighborhoodEnvelope beta input w|) z ≤
        ∑' j : {j : Fin d → ℤ // ‖latticePosition j-latticePosition cell‖ ≤ 2+2*((d : ℝ)+1)}, bolLocalSup beta f j.val := by
    have weighted : bolIntegrand beta (fun w => ENNReal.ofReal |section14InputNeighborhoodEnvelope beta input w|) z =
        ∑' j : Fin d → ℤ, ENNReal.ofReal ((bolLocalSup beta f j).toReal * bump j z.1) := by
      rw [bolIntegrand, abs_of_nonneg (section14InputNeighborhoodEnvelope_nonnegative beta input z)]
      unfold maxwellianWeight section14InputNeighborhoodEnvelope
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      have cancel : Real.exp (beta * ‖z.2‖ ^ 2) * Real.exp (-beta * ‖z.2‖ ^ 2) = 1 := by
        rw [← Real.exp_add, show beta * ‖z.2‖ ^ 2 + -beta * ‖z.2‖ ^ 2 = 0 by ring, Real.exp_zero]
      rw [← mul_assoc, cancel, one_mul]
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (bump_nonnegative _ _)) (summable_bumps finite z.1)
    rw [weighted]
    let neighborhood : Set (Fin d → ℤ) := {j | ‖latticePosition j-latticePosition cell‖ ≤ 2+2*((d : ℝ)+1)}
    apply le_trans (b := ∑' j : Fin d → ℤ, neighborhood.indicator (fun j => bolLocalSup beta f j) j) ?_
      (le_of_eq (tsum_subtype neighborhood (fun j => bolLocalSup beta f j)).symm)
    apply ENNReal.tsum_le_tsum
    intro j
    by_cases close : ‖latticePosition j-latticePosition cell‖ ≤ 2+2*((d : ℝ)+1)
    · rw [Set.indicator_of_mem (show j ∈ neighborhood from close)]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (cellFinite j)]
      exact mul_le_of_le_one_right' (by simpa using ENNReal.ofReal_le_ofReal (bump_le_one j z.1))
    · have distance : 2+Real.sqrt (d : ℝ) ≤ ‖z.1-latticePosition j‖ := by
        have triangle := norm_sub_le_norm_sub_add_norm_sub (latticePosition j) z.1 (latticePosition cell)
        rw [norm_sub_rev (latticePosition j) z.1] at triangle
        have sqrtBound := bolLocalization_sqrt_le_dimension_add_one d
        push Not at close
        linarith
      have zero : bump j z.1 = 0 := by
        unfold bump
        rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
      rw [zero, mul_zero, ENNReal.ofReal_zero]
      exact bot_le
  calc
    _ ≤ ∑' cell : Fin d → ℤ, ∑' j : {j : Fin d → ℤ //
        ‖latticePosition j-latticePosition cell‖ ≤ 2+2*((d : ℝ)+1)}, bolLocalSup beta f j.val := by
      apply ENNReal.tsum_le_tsum
      intro cell
      exact iSup_le (fun z => point cell z.val z.property)
    _ = _ := tsum_neighborhood_bolLocalSup_eq_card_mul_bolNorm beta _ f

end
end Boltzmann.Estimates
