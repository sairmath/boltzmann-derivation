module

public import Boltzmann.Estimates.Section14ActualWeightedComparison

/-! # Proposition 14.4: identification of the actual tree series with the prescribed solution -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L)
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)

local notation "H" => ENNReal.toReal (bolNormReal (Boltzmann.layerBeta L beta previous) input)
local notation "K" => section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)
local notation "sigma" => section14IntermediateBeta L beta previous

include hd positiveLayers betaPositive largeLayers timeBudget inRange measurable spatial finite

/-- Under the explicit Gaussian comparison time condition, the actual
original tree series equals the specified mild Boltzmann solution along
its original characteristic at every point and every closed-interval
clock. The weighted difference supremum is proved finite from the two
Gaussian backgrounds and forced to zero by the derived comparison step;
no positivity of the signed tree series or equality premise is used.
Consumer: P14.4's prescribed solution and then P6.1/Theorem1. -/
theorem section14ActualTreeSeries_eq_prescribedSolution
    (smallTime : 4096 * K * H < 1)
    {initial : NonnegativePhaseDensity d} {density : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution (tau.val : ℝ) initial density)
    (initialRead : ∀ phase, input phase = (initial phase).toReal)
    (densityMeasurable : Measurable (fun p : ℝ × PhasePoint d => density p.1 p.2))
    {b b0 c C : ℝ} (bPositive : 0 < b) (b0Positive : 0 < b0) (cPositive : 0 < c)
    (amplitudeNonnegative : 0 ≤ C) (bLe : b ≤ sigma) (amplitude : H / (1 - 4096 * K * H) ≤ C)
    (densitySource : ∀ s ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ phase : PhasePoint d,
      (density s phase).toReal ≤ C * Real.exp (-b * ‖phase.2‖ ^ 2))
    (base : b0 ≤ b - c * (tau.val : ℝ))
    (comparisonTime : (4 * C) * (Estimates.collisionLocalizationMass (b0 / 2) d).toReal *
      (2 * Real.sqrt (tau.val : ℝ) / Real.sqrt c + (1 + 2 / b0) * (tau.val : ℝ)) < 1) :
    ∀ time ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ phase : PhasePoint d,
      section14ActualTreeSeries tau time input phase = (density time (freeTransport time phase)).toReal := by
  let Domain := {s : ℝ // s ∈ paperSolutionTimeInterval (tau.val : ℝ)} × PhasePoint d
  let delta := fun p : Domain => Real.exp ((b - c * p.1.val) * ‖p.2.2‖ ^ 2) *
    |section14ActualTreeSeries tau p.1.val input p.2 - (density p.1.val (freeTransport p.1.val p.2)).toReal|
  have capF (s : ℝ) (phase : PhasePoint d) :
      |section14ActualTreeSeries tau s input phase| ≤ C * Real.exp (-b * ‖phase.2‖ ^ 2) := by
    have actual := section14ActualTreeSeries_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange s input measurable spatial finite smallTime phase
    apply actual.trans
    apply mul_le_mul amplitude _ (Real.exp_nonneg _) amplitudeNonnegative
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ‖phase.2‖]
  have nonnegative (p : Domain) : 0 ≤ delta p := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have bounded (p : Domain) : delta p ≤ 2 * C := by
    have densityCap : |(density p.1.val (freeTransport p.1.val p.2)).toReal| ≤
        C * Real.exp (-b * ‖p.2.2‖ ^ 2) := by
      simpa only [abs_of_nonneg ENNReal.toReal_nonneg, freeTransport_velocity] using
        densitySource p.1.val p.1.property (freeTransport p.1.val p.2)
    have expBound : Real.exp (-(c * p.1.val) * ‖p.2.2‖ ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg cPositive.le p.1.property.1)) (sq_nonneg _)
    calc
      _ ≤ Real.exp ((b - c * p.1.val) * ‖p.2.2‖ ^ 2) *
          (|section14ActualTreeSeries tau p.1.val input p.2| + |(density p.1.val (freeTransport p.1.val p.2)).toReal|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_nonneg _)
      _ ≤ Real.exp ((b - c * p.1.val) * ‖p.2.2‖ ^ 2) *
          (C * Real.exp (-b * ‖p.2.2‖ ^ 2) + C * Real.exp (-b * ‖p.2.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (capF p.1.val p.2) densityCap) (Real.exp_nonneg _)
      _ = 2 * C * Real.exp (-(c * p.1.val) * ‖p.2.2‖ ^ 2) := by
        rw [show C * Real.exp (-b * ‖p.2.2‖ ^ 2) + C * Real.exp (-b * ‖p.2.2‖ ^ 2) =
          (2 * C) * Real.exp (-b * ‖p.2.2‖ ^ 2) by ring, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ 2 * C * 1 := mul_le_mul_of_nonneg_left expBound (by positivity)
      _ = _ := mul_one _
  have rangeBounded : BddAbove (Set.range delta) := ⟨2 * C, by rintro _ ⟨p, rfl⟩; exact bounded p⟩
  let zero : Domain := (⟨0, ⟨le_rfl, NNReal.coe_nonneg _⟩⟩, (0, 0))
  have rangeNonempty : (Set.range delta).Nonempty := ⟨delta zero, Set.mem_range_self zero⟩
  let D := sSup (Set.range delta)
  have leD (p : Domain) : delta p ≤ D := le_csSup rangeBounded (Set.mem_range_self p)
  have dNonnegative : 0 ≤ D := (nonnegative zero).trans (leD zero)
  have difference (s : ℝ) (hs : s ∈ paperSolutionTimeInterval (tau.val : ℝ)) (phase : PhasePoint d) :
      |section14ActualTreeSeries tau s input phase - (density s (freeTransport s phase)).toReal| ≤
        D * Real.exp (-(b - c * s) * ‖phase.2‖ ^ 2) := by
    have bound := (le_div_iff₀ (Real.exp_pos ((b - c * s) * ‖phase.2‖ ^ 2))).mpr
      (by simpa only [delta, mul_comm] using leD (⟨s, hs⟩, phase))
    simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using bound
  let q := (4 * C) * (Estimates.collisionLocalizationMass (b0 / 2) d).toReal *
    (2 * Real.sqrt (tau.val : ℝ) / Real.sqrt c + (1 + 2 / b0) * (tau.val : ℝ))
  have contraction (p : Domain) : delta p ≤ q * D := by
    have timeBase : b0 ≤ b - c * p.1.val := by
      nlinarith [mul_nonneg cPositive.le (sub_nonneg.mpr p.1.property.2)]
    have step := section14ActualSeries_weighted_difference_bound hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange input measurable spatial finite smallTime solution initialRead densityMeasurable
      bPositive b0Positive cPositive amplitudeNonnegative dNonnegative bLe amplitude densitySource p.1.val p.1.property
      timeBase (fun s hs phase => difference s ⟨hs.1.le, hs.2.le.trans p.1.property.2⟩ phase) p.2
    have timeBound : 2 * Real.sqrt p.1.val / Real.sqrt c + (1 + 2 / b0) * p.1.val ≤
        2 * Real.sqrt (tau.val : ℝ) / Real.sqrt c + (1 + 2 / b0) * (tau.val : ℝ) := by
      exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt p.1.property.2) (by norm_num))
          (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left p.1.property.2 (by positivity))
    apply step.trans
    exact (mul_le_mul_of_nonneg_left timeBound (by positivity :
      0 ≤ (4 * C * D) * (Estimates.collisionLocalizationMass (b0 / 2) d).toReal)).trans_eq (by dsimp only [q]; ring)
  have dLe : D ≤ q * D := csSup_le rangeNonempty (by rintro _ ⟨p, rfl⟩; exact contraction p)
  have dZero : D = 0 := by
    have qSmall : q < 1 := comparisonTime
    nlinarith
  intro time member phase
  have bound := difference time member phase
  rw [dZero, zero_mul] at bound
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))

end
end Boltzmann.Molecule
