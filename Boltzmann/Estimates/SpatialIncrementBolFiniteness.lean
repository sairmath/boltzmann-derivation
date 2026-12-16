module

public import Boltzmann.Estimates.BolLocalizationMultiplicity
public import Boltzmann.Kinetic.CollisionSpatialIncrement

/-!
# Static ordinary Bol-norm control of actual spatial increments

Source: complete printed pages 188--189 of locked arXiv:2408.07818v3,
the genuine spatial localization (A.9) and lattice summation after (A.10).
These are static preliminary bounds, not propagation or the gradient half
of (A.5).

A translation by `h` takes a closed radius-sqrt(d) cell into the exact neighboring
carrier of radius `‖h‖ + 2 * ((d : ℝ) + 1)`. Its actual finite Euclidean lattice cardinality
is the exact convolution multiplicity. For a finite-valued density, the
absolute real increment is bounded by the sum of its two ORIGINAL density
values; their finiteness is used before either `ofReal_toReal` inversion.
The resulting increment norm is at most `(card + 1)` times the original norm,
and thus genuinely finite whenever the original ordinary norm is finite.

The original closed Euclidean radius-sqrt(d) supremum and all velocities remain
unchanged. The literal covering premise is explicit. There is no velocity or
spatial regularity, measurability, time evolution, desired increment-norm
premise or inferred lattice summability from a position-uniform bound.
In particular, this does not provide a bound proportional to `‖h‖`, a
uniform difference-quotient bound, or a gradient Bol-norm estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

/-- The ordinary norm of a genuine spatial translation is controlled by the
exact finite Euclidean-neighborhood multiplicity. Infinite density values
and infinite norms are allowed in this extended inequality. -/
theorem bolNorm_spatialTranslate_le_card_mul
    {d : ℕ} {beta : ℝ} (hcover : LatticeBallsCover d)
    (q : NonnegativePhaseDensity d) (h : Position d) :
    bolNorm beta (fun z : PhasePoint d ↦ q (z.1 + h, z.2)) ≤
      (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ ‖h‖ + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
        bolNorm beta q := by
  rw [← tsum_neighborhood_bolLocalSup_eq_card_mul_bolNorm beta (‖h‖ + 2 * ((d : ℝ) + 1)) q]
  apply ENNReal.tsum_le_tsum
  intro k
  apply iSup_le
  intro z
  exact bolIntegrand_shift_le_tsum_bolLocalSup hcover q k z.1.1 h z.1.2 z.2 le_rfl

/-- The actual absolute spatial increment has an ordinary Bol norm bounded
by `(card + 1)` times the original ordinary norm. Pointwise finiteness of
the original density precedes the real-to-extended inverse at both positions. -/
theorem bolNorm_spatialDensityIncrement_le_card_add_one_mul
    {d : ℕ} {beta : ℝ} {q : NonnegativePhaseDensity d}
    (hcover : LatticeBallsCover d) (hfinite : ∀ z : PhasePoint d, q z ≠ ⊤)
    (h : Position d) :
    bolNorm beta (fun z : PhasePoint d ↦
      ENNReal.ofReal |spatialDensityIncrement q h z.1 z.2|) ≤
      ((Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ ‖h‖ + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) + 1) *
        bolNorm beta q := by
  have hdelta (z : PhasePoint d) :
      ENNReal.ofReal |spatialDensityIncrement q h z.1 z.2| ≤ q (z.1 + h, z.2) + q z := by
    calc
      _ ≤ ENNReal.ofReal ((q (z.1 + h, z.2)).toReal + (q z).toReal) := by
        apply ENNReal.ofReal_le_ofReal
        unfold spatialDensityIncrement
        exact abs_sub_le_iff.mpr
          ⟨by linarith [ENNReal.toReal_nonneg (a := q z)],
            by linarith [ENNReal.toReal_nonneg (a := q (z.1 + h, z.2))]⟩
      _ = _ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hfinite (z.1 + h, z.2)), ENNReal.ofReal_toReal (hfinite z)]
  calc
    _ ≤ ∑' k : Fin d → ℤ, (
        (∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ ‖h‖ + 2 * ((d : ℝ) + 1)}, bolLocalSup beta q j.1) +
            bolLocalSup beta q k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply iSup_le
      intro z
      calc
        _ ≤ maxwellianWeight beta z.1 * (q (z.1.1 + h, z.1.2) + q z.1) :=
          mul_le_mul' le_rfl (hdelta z.1)
        _ = bolIntegrand beta q (z.1.1 + h, z.1.2) + bolIntegrand beta q z.1 :=
          mul_add _ _ _
        _ ≤ _ := add_le_add
          (bolIntegrand_shift_le_tsum_bolLocalSup hcover q k z.1.1 h z.1.2 z.2 le_rfl)
          (le_iSup (fun w : {w : PhasePoint d // ‖w.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
            bolIntegrand beta q w.1) z)
    _ = (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ ‖h‖ + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
        bolNorm beta q + bolNorm beta q := by
      rw [ENNReal.tsum_add, tsum_neighborhood_bolLocalSup_eq_card_mul_bolNorm]
      rfl
    _ = _ := by rw [add_mul, one_mul]

/-- Finite ordinary density norm genuinely implies finite ordinary norm of
EVERY fixed actual spatial increment; no increment finiteness is assumed. -/
theorem bolNorm_spatialDensityIncrement_ne_top
    {d : ℕ} {beta : ℝ} {q : NonnegativePhaseDensity d}
    (hcover : LatticeBallsCover d) (hfinite : ∀ z : PhasePoint d, q z ≠ ⊤)
    (hnorm : bolNorm beta q ≠ ⊤) (h : Position d) :
    bolNorm beta (fun z : PhasePoint d ↦
      ENNReal.ofReal |spatialDensityIncrement q h z.1 z.2|) ≠ ⊤ := by
  apply ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) hnorm)
    (bolNorm_spatialDensityIncrement_le_card_add_one_mul hcover hfinite h)

end

end Boltzmann.Estimates
