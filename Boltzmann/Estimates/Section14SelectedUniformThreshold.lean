module

public import Mathlib.Data.Finset.Lattice.Fold
public import Boltzmann.Estimates.ActualCompositeWeakEventGain
public import Boltzmann.Estimates.ActualOCompositeWeakEventGain
public import Boltzmann.Estimates.Definition93OriginalThirtyThreeCommonThreshold

/-!
# A fixed-dimension, fixed-L, fixed-width threshold for selected Section 14 gains

Take the finite minimum of the existing local thresholds over 0 ≤ ell ≤ L.
The same threshold absorbs the actual propagated spatial radius into one
logarithmic power, uniformly in the original atom count and layer. No
small-width conclusion is inferred from small epsilon. Consumer: actual
localized qCase ordered estimates in (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14SelectedUniformThreshold
open Classical
noncomputable section

def threshold (d L : ℕ) (tau : PositiveLayerWidth) : ℝ :=
  min (Real.exp (-(max 1 (2 * ((L : ℝ) + 1) * (tau.1 : ℝ) + 1))))
    (min (Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))))
      ((Finset.range (L + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩
        (fun ell => OriginalThirtyThreeCommonThreshold.commonThreshold d ell (tau.1 : ℝ))))

theorem threshold_pos (d L : ℕ) (tau : PositiveLayerWidth) : 0 < threshold d L tau := by
  apply lt_min (Real.exp_pos _)
  apply lt_min (Real.exp_pos _)
  exact (Finset.lt_inf'_iff _).mpr (fun ell _ => OriginalThirtyThreeCommonThreshold.commonThreshold_pos d ell _)

theorem bounds (d L : ℕ) (tau : PositiveLayerWidth) {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ threshold d L tau) :
    epsilon ≤ Real.exp (-1) ∧
      epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
        (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) ∧
      (∀ ell ≤ L, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold d ell (tau.1 : ℝ)) ∧
      1 ≤ |Real.log epsilon| ∧ 2 * ((L : ℝ) + 1) * (tau.1 : ℝ) + 1 ≤ |Real.log epsilon| := by
  have first := small.trans (min_le_left _ _)
  have second := small.trans (min_le_right _ _)
  have logarithm : Real.log epsilon ≤ -(max 1 (2 * ((L : ℝ) + 1) * (tau.1 : ℝ) + 1)) :=
    (Real.log_le_iff_le_exp positive).mpr first
  have logBound : max 1 (2 * ((L : ℝ) + 1) * (tau.1 : ℝ) + 1) ≤ |Real.log epsilon| :=
    (by linarith : max 1 (2 * ((L : ℝ) + 1) * (tau.1 : ℝ) + 1) ≤ -Real.log epsilon).trans (neg_le_abs _)
  refine ⟨first.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _))),
    second.trans (min_le_left _ _), ?_, (le_max_left _ _).trans logBound, (le_max_right _ _).trans logBound⟩
  intro ell inRange
  exact (second.trans (min_le_right _ _)).trans
    (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le inRange)))

/-- The actual propagation radius fits one fixed logarithmic power for all
ell ≤ L and all atom counts allowed by the paper logarithmic cutoff. -/
theorem propagated_radius_le (d L ell atoms : ℕ) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ threshold d L tau)
    (inRange : ell ≤ L) (Cn Cv Cs speed spatialRadius : ℝ) (speedNonnegative : 0 ≤ speed)
    (atomBound : (atoms : ℝ) ≤ |Real.log epsilon| ^ Cn)
    (speedBound : speed ≤ |Real.log epsilon| ^ Cv)
    (spatialBound : spatialRadius ≤ |Real.log epsilon| ^ Cs) :
    (atoms : ℝ) * (2 * (((ell : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius ≤
      |Real.log epsilon| ^ (max 0 Cn + max 0 Cv + max 0 Cs + 1) := by
  have numerical := bounds d L tau positive small
  let z := |Real.log epsilon|
  let K := 2 * ((L : ℝ) + 1) * (tau.1 : ℝ)
  let exponent := max 0 Cn + max 0 Cv + max 0 Cs
  have one : 1 ≤ z := numerical.2.2.2.1
  have zPositive : 0 < z := lt_of_lt_of_le zero_lt_one one
  have positiveK : 0 ≤ K := by dsimp only [K]; positivity
  have timeBound : 2 * (((ell : ℝ) + 1) * (tau.1 : ℝ)) ≤ K := by
    have layer : (ell : ℝ) ≤ (L : ℝ) := by exact_mod_cast inRange
    dsimp only [K]
    nlinarith [tau.1.coe_nonneg]
  have ns : (atoms : ℝ) * speed ≤ z ^ (Cn + Cv) := by
    rw [Real.rpow_add zPositive]
    exact mul_le_mul atomBound speedBound speedNonnegative (Real.rpow_nonneg zPositive.le _)
  have pairPower : z ^ (Cn + Cv) ≤ z ^ exponent :=
    Real.rpow_le_rpow_of_exponent_le one (by
      dsimp only [exponent]
      linarith [le_max_right (0 : ℝ) Cn, le_max_right (0 : ℝ) Cv, le_max_left (0 : ℝ) Cs])
  have spatialPower : z ^ Cs ≤ z ^ exponent :=
    Real.rpow_le_rpow_of_exponent_le one (by
      dsimp only [exponent]
      linarith [le_max_left (0 : ℝ) Cn, le_max_left (0 : ℝ) Cv, le_max_right (0 : ℝ) Cs])
  have treeBound : (atoms : ℝ) * (2 * (((ell : ℝ) + 1) * (tau.1 : ℝ)) * speed) ≤ K * z ^ exponent := by
    calc
      _ ≤ (atoms : ℝ) * (K * speed) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right timeBound speedNonnegative) (Nat.cast_nonneg _)
      _ = K * ((atoms : ℝ) * speed) := by ring
      _ ≤ K * z ^ exponent := mul_le_mul_of_nonneg_left (ns.trans pairPower) positiveK
  calc
    _ ≤ K * z ^ exponent + z ^ exponent := add_le_add treeBound (spatialBound.trans spatialPower)
    _ = (K + 1) * z ^ exponent := by ring
    _ ≤ z * z ^ exponent := mul_le_mul_of_nonneg_right numerical.2.2.2.2 (Real.rpow_nonneg zPositive.le _)
    _ = z ^ (exponent + 1) := by
      rw [Real.rpow_add zPositive exponent 1, Real.rpow_one]
      ring

end
end Boltzmann.Molecule.Section14SelectedUniformThreshold
