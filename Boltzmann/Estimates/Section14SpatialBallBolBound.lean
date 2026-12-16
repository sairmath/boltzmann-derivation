module

public import Boltzmann.Estimates.BolLocalizationMultiplicity

/-!
# Section 14: from the localized pointwise bound to the actual Bol norm

A density supported in a spatial ball contributes only to the finitely
many original lattice cells meeting that ball. The ordinary supremum over
ALL velocities and the author-corrected Euclidean cell radius sqrt(d) are
retained. The count is polynomial in the spatial radius, as in the proof
of Proposition 14.3. This geometric lemma does not supply the actual tree
support localization or replace it by an assumption of a Bol-norm bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Classical Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

private theorem lattice_sub {d : ℕ} (first second : Fin d → ℤ) :
    latticePosition (first - second) = latticePosition first - latticePosition second := by
  ext index
  simp [latticePosition]

private theorem centered_ball_card {d : ℕ} (center : Fin d → ℤ) (radius : ℝ) :
    Nat.card {index : Fin d → ℤ // ‖latticePosition index - latticePosition center‖ ≤ radius} =
      Nat.card {index : Fin d → ℤ // ‖latticePosition index‖ ≤ radius} := by
  let shift : {index : Fin d → ℤ // ‖latticePosition index - latticePosition center‖ ≤ radius} ≃
      {index : Fin d → ℤ // ‖latticePosition index‖ ≤ radius} :=
    { toFun := fun index => ⟨index.1 - center, by rw [lattice_sub]; exact index.2⟩
      invFun := fun index => ⟨index.1 + center, by rw [← lattice_sub, add_sub_cancel_right]; exact index.2⟩
      left_inv := fun index => Subtype.ext (sub_add_cancel index.1 center)
      right_inv := fun index => Subtype.ext (add_sub_cancel_right index.1 center) }
  exact Nat.card_congr shift

/-- A genuine pointwise bound on a spatially supported density gives the
ordinary Bol_0 norm with a polynomial lattice count, in every dimension.
No essential supremum or a.e.-to-pointwise inference appears. -/
theorem section14_bolNorm_zero_supported_ball_le {d : ℕ}
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (center : Fin d → ℤ)
    {radius : ℝ} (nonnegative : 0 ≤ radius) (bound : ℝ≥0∞)
    (pointwise : ∀ phase, f phase ≤ bound)
    (supported : ∀ phase, radius < ‖phase.1 - latticePosition center‖ → f phase = 0) :
    bolNorm 0 f ≤
      (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞) * bound := by
  let r := radius + ((d : ℝ) + 1)
  let active : Set (Fin d → ℤ) := {index | ‖latticePosition index - latticePosition center‖ ≤ r}
  have finite : active.Finite := finite_latticePosition_neighborhood center r
  letI : Fintype active := finite.fintype
  have cellBound (index : Fin d → ℤ) : bolLocalSup 0 f index ≤ if index ∈ active then bound else 0 := by
    apply iSup_le
    intro phase
    change maxwellianWeight 0 phase.1 * f phase.1 ≤ _
    rw [maxwellianWeight, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    by_cases inside : index ∈ active
    · rw [ite_eq_left inside]
      exact pointwise phase.1
    · rw [ite_eq_right inside]
      have outside : radius < ‖phase.1.1 - latticePosition center‖ := by
        by_contra! near
        apply inside
        have first : ‖latticePosition index - phase.1.1‖ ≤ Real.sqrt (d : ℝ) := by
          rw [norm_sub_rev]
          exact phase.2
        have triangle := norm_sub_le_norm_sub_add_norm_sub (latticePosition index) phase.1.1 (latticePosition center)
        exact triangle.trans (by linarith [bolLocalization_sqrt_le_dimension_add_one d])
      exact le_of_eq (supported phase.1 outside)
  calc
    _ ≤ ∑' index : Fin d → ℤ, if index ∈ active then bound else 0 := ENNReal.tsum_le_tsum cellBound
    _ = ∑' _index : active, bound := (tsum_subtype active (fun _ => bound)).symm
    _ = (Nat.card active : ℝ≥0∞) * bound := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = (Nat.card {index : Fin d → ℤ // ‖latticePosition index‖ ≤ r} : ℝ≥0∞) * bound :=
      congrArg (fun count : ℕ => (count : ℝ≥0∞) * bound) (centered_ball_card center r)
    _ ≤ _ := by
      have count := natCard_latticePosition_ball_le (d := d) (show 0 ≤ r by dsimp only [r]; positivity)
      have coefficient : (Nat.card {index : Fin d → ℤ // ‖latticePosition index‖ ≤ r} : ℝ≥0∞) ≤
          (((2 * (Int.ceil r).toNat + 1) ^ d : ℕ) : ℝ≥0∞) := by exact_mod_cast count
      exact mul_le_mul_left coefficient bound

end

end Boltzmann.Estimates
