module

public import Boltzmann.Estimates.StrongClosePhasePairVolume

/-!
# Exact normalized strongly close phase-pair volume


Locked arXiv:2408.07818v3, Definition 7.3(4), printed page 64, and
Proposition 9.3(3), printed pages 78--79 and its proof on page 83.
The native close-pair volume contributes epsilon^(2*d*(1-upsilon));
the two newly fixed ends contribute the inverse normalization
epsilon^(-2*(d-1)). Their exact product has exponent 2-2*d*upsilon.
For the printed range 0 < upsilon < 1/(4*d), this exponent is at least
upsilon. The complete ball-volume coefficient and real logarithmic power
are retained, without rounding or absorbing either of them.

This is only the numeric volume step. No regular-source disintegration,
inner {33A} estimate, input norm, time-gap support, or complete {44} gain
is assumed or concluded. The integer normalization uses the existing
natural d-1 convention; positive dimension makes it agree with real d-1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.StrongCloseNormalizedVolume

open MeasureTheory

/-- Combine the exact native volume with the two-end integer normalization.
The support exponent Cstar and the close exponent upsilon remain real. -/
theorem normalized_pair_volume_eq
    {d : ℕ} (hd : 1 ≤ d) {L epsilon : ℝ} (hL : 0 < L) (he : 0 < epsilon)
    (center : Position d) (Cstar upsilon : ℝ) :
    epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2) *
        ((volume : Measure (PhasePoint d × PhasePoint d))
          (StrongClosePhasePairVolume.pairRegion d center
            (L ^ Cstar) (epsilon ^ (1 - upsilon)))).toReal =
      (Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar) * epsilon ^ (2 - 2 * (d : ℝ) * upsilon) := by
  have dimension : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
  have exponentCast : (((-((d - 1 : ℕ) : ℤ) * 2) : ℤ) : ℝ) =
      -2 * ((d : ℝ) - 1) := by
    rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have factor : epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2) =
      epsilon ^ (-2 * ((d : ℝ) - 1)) := by
    rw [← Real.rpow_intCast, exponentCast]
  rw [StrongClosePhasePairVolume.volume_pairRegion_real_powers
    dimension hL he center Cstar upsilon, factor]
  calc
    _ = ((Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar)) *
          (epsilon ^ (-2 * ((d : ℝ) - 1)) *
            epsilon ^ (2 * (d : ℝ) * (1 - upsilon))) := by ring
    _ = _ := by
      rw [← Real.rpow_add he,
        show -2 * ((d : ℝ) - 1) + 2 * (d : ℝ) * (1 - upsilon) =
          2 - 2 * (d : ℝ) * upsilon by ring]

/-- The printed small-epsilon/upsilon range leaves at least epsilon^upsilon,
with the SAME explicit native-volume coefficient and real log power. -/
theorem normalized_pair_volume_le
    {d : ℕ} (hd : 2 ≤ d) {L epsilon : ℝ} (hL : 0 < L)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (center : Position d) (Cstar upsilon : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ))) :
    epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2) *
        ((volume : Measure (PhasePoint d × PhasePoint d))
          (StrongClosePhasePairVolume.pairRegion d center
            (L ^ Cstar) (epsilon ^ (1 - upsilon)))).toReal ≤
      (Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar) * epsilon ^ upsilon := by
  have dimension : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have denominator : 0 < 4 * (d : ℝ) := by linarith
  have scaled : upsilon * (4 * (d : ℝ)) < 1 :=
    (lt_div_iff₀ denominator).mp hupsilon.2
  have dimensionProduct : 0 ≤ ((d : ℝ) - 2) * upsilon :=
    mul_nonneg (sub_nonneg.mpr dimension) hupsilon.1.le
  have exponent : upsilon ≤ 2 - 2 * (d : ℝ) * upsilon := by
    nlinarith
  rw [normalized_pair_volume_eq (by omega : 1 ≤ d) hL he center Cstar upsilon]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge he heOne exponent)
    (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg 4)
      (Real.rpow_nonneg hL.le _))

end Boltzmann.Molecule.StrongCloseNormalizedVolume

end
