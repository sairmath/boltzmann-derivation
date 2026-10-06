module

public import Boltzmann.Estimates.Section14SpatialDyadicPolynomial
public import Boltzmann.Estimates.Section14OriginalInputFullBol

/-!
# Proposition 14.3: the paper's logarithmic spatial factor

Definition 1.6 fixes L before epsilon. The explicit coefficient depending
on L is absorbed at a stated small-epsilon threshold. The remaining
exponential-in-atom-count factor is 2^d per atom, independent of L.
Only the original layer interval and time budget enter the displacement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

noncomputable section

/-- At the paper's explicit small-epsilon threshold, the complete spatial
and velocity-tail coefficient has the required logarithmic form. The
factor raised to the number of atoms depends only on dimension. -/
theorem section14_spatial_factor_le_paper_log
    {L layer : ℕ} (positiveLayers : 0 < L) (inRange : layer ≤ L)
    {beta : ℝ} (positiveBeta : 0 < beta) (tau : Molecule.PositiveLayerWidth)
    {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (d n : ℕ) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (smallEpsilon : epsilon ≤ Real.exp (-(max 1
      (2 * (10 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
        (Nat.factorial (d + 1) : ℝ) / (beta / (320 * (L : ℝ))) ^ (d + 1))))) :
    section14SpatialDyadicCoefficient (beta / (320 * (L : ℝ)))
      (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * n + |(tau.1 : ℝ)|) d ≤
      ENNReal.ofReal (|Real.log epsilon| * ((2 : ℝ) ^ d) ^ n) := by
  let theta := beta / (320 * (L : ℝ))
  let D := 10 * T + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1
  let K := 2 * D ^ d * (Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1)
  let slope := 2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * n + |(tau.1 : ℝ)|
  have positiveTheta : 0 < theta := by dsimp only [theta]; positivity
  have nonnegativeSlope : 0 ≤ slope := by dsimp only [slope]; positivity
  have oneLayer : (1 : ℝ) ≤ L := by exact_mod_cast positiveLayers
  have step : (tau.1 : ℝ) ≤ T := by
    refine le_trans ?_ timeBudget
    simpa only [one_mul] using mul_le_mul_of_nonneg_right oneLayer (NNReal.coe_nonneg tau.1)
  have timeNonnegative : 0 ≤ T := (NNReal.coe_nonneg _).trans step
  have layerReal : (layer : ℝ) ≤ L := by exact_mod_cast inRange
  have clock : ((layer : ℝ) + 1) * (tau.1 : ℝ) ≤ 2 * T := by
    have current := mul_le_mul_of_nonneg_right layerReal (NNReal.coe_nonneg tau.1)
    nlinarith
  have slopeBound : slope ≤ 4 * T * n + T := by
    dsimp only [slope]
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right clock (Nat.cast_nonneg n)]
  have nonnegativeD : 0 ≤ D := by dsimp only [D]; positivity
  have geometric : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self
  have affine : 2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 ≤ D * (2 : ℝ) ^ n := by
    have first : 2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 ≤ D * ((n : ℝ) + 1) := by
      dsimp only [D]
      nlinarith [mul_nonneg timeNonnegative (Nat.cast_nonneg n),
        mul_nonneg (show 0 ≤ 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 by positivity) (Nat.cast_nonneg n)]
    exact first.trans (mul_le_mul_of_nonneg_left geometric nonnegativeD)
  have polynomial : 2 * (2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
      (Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1) ≤ K * ((2 : ℝ) ^ d) ^ n := by
    calc
      _ ≤ 2 * (D * (2 : ℝ) ^ n) ^ d * (Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1) := by gcongr
      _ = _ := by dsimp only [K]; rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have logBound : K ≤ |Real.log epsilon| := by
    have logarithm := (Real.log_le_iff_le_exp positiveEpsilon).mpr smallEpsilon
    have bound : max 1 K ≤ -Real.log epsilon := by linarith
    exact (le_max_right 1 K).trans (bound.trans (neg_le_abs _))
  exact (section14SpatialDyadicCoefficient_le_polynomial positiveTheta nonnegativeSlope d).trans
    (ENNReal.ofReal_le_ofReal (polynomial.trans
      (mul_le_mul_of_nonneg_right logBound (by positivity))))

end

end Boltzmann.Estimates
