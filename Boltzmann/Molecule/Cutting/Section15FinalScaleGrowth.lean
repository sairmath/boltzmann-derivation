module

public import Boltzmann.Molecule.Cutting.Section15FinalScaleFormula

/-!
# Growth of the exact Section 15 scale step

Source: arXiv:2408.07818v3, pages185–186, proof of Proposition15.1.
All statements are pure numerical lemmas. In particular the connection
count application must separately supply the actual Proposition15.2 bound;
no physical history or good-molecule statement is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere

theorem section15FinalScale_G_lower (q : ℕ) (two : 2 ≤ q) :
    2 * (q : ℝ) + 1 ≤ moleculeCollisionBound q := by
  have choose : (1 : ℝ) ≤ (q.choose 2 : ℝ) := by
    exact_mod_cast (show 1 ≤ q.choose 2 from by
      simpa using Nat.choose_le_choose 2 two)
  have first : 2 * (q : ℝ) + 1 ≤ (2 * (q : ℝ) + 1) * (q.choose 2 : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
  unfold moleculeCollisionBound
  exact first.trans (le_mul_of_one_le_right (by positivity)
    (section15_one_le_bFKCollisionBound q))

theorem section15FinalD_base_le (d : ℕ) (dimension : 2 ≤ d) :
    60 * d ≤ section15FinalD d := by
  exact le_self_pow₀ (by omega) (by omega)

/-- The BFK input in the scale recurrence dominates the original D*K. -/
theorem section15FinalScaleParticle_ge (d k : ℕ) (dimension : 2 ≤ d)
    (positive : 1 ≤ k) :
    section15FinalD d * k ≤ section15FinalScaleParticle d k := by
  unfold section15FinalScaleParticle section15FinalD
  rw [mul_pow (60 * d) k]
  exact Nat.mul_le_mul_left _ (le_self_pow₀ (n := 60 * d) positive (by omega))

theorem section15FinalScaleParticle_two (d k : ℕ) (dimension : 2 ≤ d)
    (positive : 1 ≤ k) :
    2 ≤ section15FinalScaleParticle d k := by
  have base := section15FinalD_base_le d dimension
  have particle := section15FinalScaleParticle_ge d k dimension positive
  nlinarith

theorem section15FinalScaleStep_base_le (d q : ℕ) (dimension : 2 ≤ d)
    (two : 2 ≤ q) :
    60 * (d : ℝ) * moleculeCollisionBound q ≤ (section15FinalScaleStep d q : ℝ) := by
  rw [section15FinalScaleStep_cast]
  have lower := section15FinalScale_G_lower q two
  have dr : (2 : ℝ) ≤ d := by exact_mod_cast dimension
  have qr : (2 : ℝ) ≤ q := by exact_mod_cast two
  exact le_self_pow₀ (by nlinarith) (by omega)

/-- Strictness is essential for the printed conclusion conn > D*K. -/
theorem section15FinalScaleStep_gt_forty_G (d q : ℕ) (dimension : 2 ≤ d)
    (two : 2 ≤ q) :
    40 * moleculeCollisionBound q < (section15FinalScaleStep d q : ℝ) := by
  have lower := section15FinalScale_G_lower q two
  have dr : (2 : ℝ) ≤ d := by exact_mod_cast dimension
  have qr : (2 : ℝ) ≤ q := by exact_mod_cast two
  exact lt_of_lt_of_le (by nlinarith) (section15FinalScaleStep_base_le d q dimension two)

theorem section15FinalScaleStep_ge_particle (d q : ℕ) (dimension : 2 ≤ d)
    (two : 2 ≤ q) :
    q ≤ section15FinalScaleStep d q := by
  have lower := section15FinalScale_G_lower q two
  have step := section15FinalScaleStep_base_le d q dimension two
  have dr : (2 : ℝ) ≤ d := by exact_mod_cast dimension
  have qr : (2 : ℝ) ≤ q := by exact_mod_cast two
  exact_mod_cast (show (q : ℝ) ≤ (section15FinalScaleStep d q : ℝ) from by nlinarith)

theorem section15FinalScaleNext_ge_double (d k : ℕ) (dimension : 2 ≤ d)
    (positive : 1 ≤ k) :
    2 * k ≤ section15FinalScaleNext d k := by
  have first := section15FinalScaleParticle_ge d k dimension positive
  have base := section15FinalD_base_le d dimension
  have second := section15FinalScaleStep_ge_particle d (section15FinalScaleParticle d k)
    dimension (section15FinalScaleParticle_two d k dimension positive)
  change 2 * k ≤ section15FinalScaleStep d (section15FinalScaleParticle d k)
  nlinarith

theorem section15FinalScaleNext_gt_forty_G (d k : ℕ) (dimension : 2 ≤ d)
    (positive : 1 ≤ k) :
    40 * moleculeCollisionBound (section15FinalScaleParticle d k) <
      (section15FinalScaleNext d k : ℝ) :=
  section15FinalScaleStep_gt_forty_G d _ dimension
    (section15FinalScaleParticle_two d k dimension positive)

end Boltzmann.Molecule
