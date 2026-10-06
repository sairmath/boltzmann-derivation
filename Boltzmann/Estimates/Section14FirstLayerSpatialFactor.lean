module

public import Boltzmann.Estimates.Section14SpatialDyadicPolynomial
public import Boltzmann.Estimates.Section14ScaledInputBol

/-!
# Proposition 14.4: spatial coefficient independent of the layer count

In the paper's time-shifted first-layer domain every clock lies in (0,tau).
At the Gaussian velocity scale, tau/sqrt(beta/(40 L)) is uniformly bounded
by sqrt(40 T^2/beta), because L tau <= T. The exact spatial dyadic sum
therefore has an exponential-in-atom-count bound depending only on d,T,beta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates
open scoped ENNReal
noncomputable section

/-- The explicit spatial factor per atom in the first-layer time frame;
it is independent of the layer count and diameter. -/
def section14FirstLayerSpatialConstant (d : ℕ) (T beta : ℝ) : ℝ :=
  (1 + 2 * (10 * Real.sqrt (40 * T ^ 2 / beta) + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
    (Nat.factorial (d + 1) : ℝ) / ((1 : ℝ) / 8) ^ (d + 1)) * (2 : ℝ) ^ d

/-- The entire actual scaled spatial coefficient satisfies the no-log
bound needed in (14.19), uniformly in L and epsilon. -/
theorem section14_firstLayer_spatial_factor
    {L : ℕ} (positiveLayers : 0 < L) {beta : ℝ} (positiveBeta : 0 < beta)
    (tau : Molecule.PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (d n : ℕ) (hasAtom : 0 < n) :
    section14SpatialDyadicCoefficient ((1 : ℝ) / 8)
      ((2 * (((1 : ℝ) + 1) * (tau.1 : ℝ)) * n + |(tau.1 : ℝ)|) /
        Real.sqrt (beta / (40 * (L : ℝ)))) d ≤
      ENNReal.ofReal ((section14FirstLayerSpatialConstant d T beta) ^ n) := by
  let gamma := beta / (40 * (L : ℝ))
  let R := Real.sqrt (40 * T ^ 2 / beta)
  let D := 10 * R + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1
  let K := 2 * D ^ d * (Nat.factorial (d + 1) : ℝ) / ((1 : ℝ) / 8) ^ (d + 1)
  let slope := (2 * (((1 : ℝ) + 1) * (tau.1 : ℝ)) * n + |(tau.1 : ℝ)|) / Real.sqrt gamma
  have positiveGamma : 0 < gamma := by dsimp only [gamma]; positivity
  have oneLayer : (1 : ℝ) ≤ L := by exact_mod_cast positiveLayers
  have step : (tau.1 : ℝ) ≤ T := by
    refine le_trans ?_ timeBudget
    simpa only [one_mul] using mul_le_mul_of_nonneg_right oneLayer (NNReal.coe_nonneg tau.1)
  have timeNonnegative : 0 ≤ T := (NNReal.coe_nonneg _).trans step
  have squareStep : (L : ℝ) * (tau.1 : ℝ) ^ 2 ≤ T ^ 2 := by
    have first := mul_le_mul_of_nonneg_right timeBudget (NNReal.coe_nonneg tau.1)
    have second := mul_le_mul_of_nonneg_left step timeNonnegative
    nlinarith
  have scaledStep : (tau.1 : ℝ) / Real.sqrt gamma ≤ R := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = 40 * (L : ℝ) * (tau.1 : ℝ) ^ 2 / beta := by
        rw [div_pow, Real.sq_sqrt positiveGamma.le]
        dsimp only [gamma]
        field_simp
      _ ≤ 40 * T ^ 2 / beta := div_le_div_of_nonneg_right (by nlinarith [squareStep]) positiveBeta.le
  have nonnegativeSlope : 0 ≤ slope := by dsimp only [slope]; positivity
  have nonnegativeR : 0 ≤ R := Real.sqrt_nonneg _
  have slopeBound : slope ≤ 4 * R * n + R := by
    have multiplied := mul_le_mul_of_nonneg_right scaledStep (show 0 ≤ 4 * (n : ℝ) + 1 by positivity)
    dsimp only [slope]
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    calc
      _ = ((tau.1 : ℝ) / Real.sqrt gamma) * (4 * (n : ℝ) + 1) := by ring
      _ ≤ R * (4 * (n : ℝ) + 1) := multiplied
      _ = _ := by ring
  have nonnegativeD : 0 ≤ D := by dsimp only [D]; positivity
  have nonnegativeK : 0 ≤ K := by dsimp only [K]; positivity
  have geometric : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self
  have affine : 2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 ≤ D * (2 : ℝ) ^ n := by
    have first : 2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 ≤ D * ((n : ℝ) + 1) := by
      dsimp only [D]
      nlinarith [mul_nonneg nonnegativeR (Nat.cast_nonneg n),
        mul_nonneg (show 0 ≤ 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 by positivity) (Nat.cast_nonneg n)]
    exact first.trans (mul_le_mul_of_nonneg_left geometric nonnegativeD)
  have polynomial : 2 * (2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
      (Nat.factorial (d + 1) : ℝ) / ((1 : ℝ) / 8) ^ (d + 1) ≤ K * ((2 : ℝ) ^ d) ^ n := by
    calc
      _ ≤ 2 * (D * (2 : ℝ) ^ n) ^ d * (Nat.factorial (d + 1) : ℝ) / ((1 : ℝ) / 8) ^ (d + 1) := by gcongr
      _ = _ := by dsimp only [K]; rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have Kpower : K ≤ (1 + K) ^ n := by
    have one : 1 ≤ 1 + K := le_add_of_nonneg_right nonnegativeK
    have power := pow_le_pow_right₀ one (show 1 ≤ n by omega)
    simp only [pow_one] at power
    exact (show K ≤ 1 + K from le_add_of_nonneg_left zero_le_one).trans power
  have final : K * ((2 : ℝ) ^ d) ^ n ≤ (section14FirstLayerSpatialConstant d T beta) ^ n := by
    calc
      _ ≤ (1 + K) ^ n * ((2 : ℝ) ^ d) ^ n := by gcongr
      _ = _ := by rw [← mul_pow]; rfl
  exact (section14SpatialDyadicCoefficient_le_polynomial (by norm_num) nonnegativeSlope d).trans
    (ENNReal.ofReal_le_ofReal (polynomial.trans final))

end
end Boltzmann.Estimates
