module

public import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSource

/-!
# High-velocity tail of the actual covered PLUS payload (integral side)

Outside the literal velocity cap `|log epsilon|^Cv` on every edge, the
covered PLUS payload is peeled by its own Gaussian: one fifth of the
original bottom Gaussian is spent on the tail set and the remaining fifth
is kept in the weighted source integral. The tail is therefore at most
`exp(-(beta/5) * (c * |log epsilon|^Cv)^2)` times that weighted integral,
and the Gaussian factor is absorbed by any power of `|log epsilon|` once
`Cv ≥ 1`.

The velocity propagation on the payload support — a high edge velocity
forces a high original bottom velocity at the fixed ratio `c` — is the
source-side readback supplied by NATIVE (R3); it appears here as an
explicit hypothesis with `c` a free positive parameter. The weighted
source integral itself is bounded by the dyadic reserve and the (9.75)
fold; no capped-sector, word-rate or full-rate statement is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredOriginalPlusVelocityTail

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family}

/-- The high-velocity tail set on the all-edge chart: some edge velocity
exceeds the literal cap. Public so the connected tail bound (NATIVE's
actual propagation ratio) can state the same tail integral. -/
def velocityTailSet (Cv epsilon : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∃ edge : source.molecule.data.incidence.Edge,
    |Real.log epsilon| ^ Cv < ‖(raw.1 edge).2‖}

private theorem measurableSet_velocityTailSet (Cv epsilon : ℝ) :
    MeasurableSet (velocityTailSet (source := source) (d := d) Cv epsilon) := by
  simp only [velocityTailSet, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro edge
  exact measurableSet_lt measurable_const
    ((measurable_snd.comp ((measurable_pi_apply edge).comp measurable_fst)).norm)

/-- Pointwise peel: on the tail set, one fifth of the bottom Gaussian pays
the tail factor and the second fifth stays in the weighted bound. -/
private theorem covered_payload_tail_le
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau) (beta : ℝ) (betaPositive : 0 < beta)
    (c Cv : ℝ) (cPositive : 0 < c)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (propagation : ∀ raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence,
      Section92ActualCoveredOriginalPlusSource.coveredPlusPayload p hd two f0 finite input raw ≠ 0 →
      (∃ edge : source.molecule.data.incidence.Edge,
        |Real.log p.epsilon| ^ Cv < ‖(raw.1 edge).2‖) →
      ∃ bottom : source.molecule.data.incidence.BottomEnd,
        c * |Real.log p.epsilon| ^ Cv < ‖(raw.1 bottom.val).2‖)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    (velocityTailSet (source := source) (d := d) Cv p.epsilon).indicator
        (Section92ActualCoveredOriginalPlusSource.coveredPlusPayload p hd two f0 finite input) raw ≤
      ENNReal.ofReal (Real.exp (-(beta / 5) * (c * |Real.log p.epsilon| ^ Cv) ^ 2)) *
        ENNReal.ofReal (source.gain.factor d p.epsilon *
          ((Bq + 1) ^ source.molecule.data.incidence.lineCount *
            Real.exp (-(beta / 5) *
              ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2))) := by
  by_cases tail : raw ∈ velocityTailSet (source := source) (d := d) Cv p.epsilon
  · rw [Set.indicator_of_mem tail]
    by_cases zero : Section92ActualCoveredOriginalPlusSource.coveredPlusPayload p hd two f0 finite
        input raw = 0
    · rw [zero]
      exact bot_le
    · obtain ⟨bottom, large⟩ := propagation raw zero tail
      have gaussian := Section92ActualCoveredOriginalPlusSource.coveredPlusPayload_le_original_gaussian
        p hd two f0 finite input tau_same beta betaPositive q ell before highest T horizon
          Bq BqNonnegative solutionBound raw
      refine gaussian.trans ?_
      have capNonnegative : 0 ≤ c * |Real.log p.epsilon| ^ Cv :=
        mul_nonneg cPositive.le (Real.rpow_nonneg (abs_nonneg _) _)
      have energy : (c * |Real.log p.epsilon| ^ Cv) ^ 2 ≤
          ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2 :=
        (pow_le_pow_left₀ capNonnegative large.le 2).trans
          (Finset.single_le_sum (s := Finset.univ)
            (f := fun edge : source.molecule.data.incidence.BottomEnd => ‖(raw.1 edge.val).2‖ ^ 2)
            (fun edge _ => sq_nonneg _) (Finset.mem_univ bottom))
      have peel : Real.exp (-(2 * beta / 5) *
            ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2) ≤
          Real.exp (-(beta / 5) *
            ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2) *
            Real.exp (-(beta / 5) * (c * |Real.log p.epsilon| ^ Cv) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have scaled := mul_le_mul_of_nonneg_left energy (by positivity : (0:ℝ) ≤ beta / 5)
        linarith
      have factorNonnegative : 0 ≤ source.gain.factor d p.epsilon *
          ((Bq + 1) ^ source.molecule.data.incidence.lineCount) :=
        mul_nonneg (source.gain.factor_pos d p.epsilon_positive).le
          (pow_nonneg (by linarith) _)
      have product : source.gain.factor d p.epsilon *
            ((Bq + 1) ^ source.molecule.data.incidence.lineCount *
              Real.exp (-(2 * beta / 5) *
                ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)) ≤
          Real.exp (-(beta / 5) * (c * |Real.log p.epsilon| ^ Cv) ^ 2) *
            (source.gain.factor d p.epsilon *
              ((Bq + 1) ^ source.molecule.data.incidence.lineCount *
                Real.exp (-(beta / 5) *
                  ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2))) := by
        calc
          _ = (source.gain.factor d p.epsilon *
              ((Bq + 1) ^ source.molecule.data.incidence.lineCount)) *
                Real.exp (-(2 * beta / 5) *
                  ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2) := by
            ring
          _ ≤ (source.gain.factor d p.epsilon *
              ((Bq + 1) ^ source.molecule.data.incidence.lineCount)) *
                (Real.exp (-(beta / 5) *
                  ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2) *
                  Real.exp (-(beta / 5) * (c * |Real.log p.epsilon| ^ Cv) ^ 2)) :=
            mul_le_mul_of_nonneg_left peel factorNonnegative
          _ = _ := by ring
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal product
  · rw [Set.indicator_of_notMem tail]
    exact bot_le

/-- **High-velocity tail (integral side).** The covered PLUS payload
integrated over the high-velocity tail set is at most the Gaussian tail
factor times the weighted source integral. The propagation hypothesis is
NATIVE's source-side readback; the weighted integral is the reserve and
fold's obligation. -/
theorem actual_covered_plus_velocity_tail_le_weighted
    (input : QualifiedSourceInput source family d p.epsilon)
    (tau_same : input.tau = p.tau) (beta : ℝ) (betaPositive : 0 < beta)
    (c Cv : ℝ) (cPositive : 0 < c)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (propagation : ∀ raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence,
      Section92ActualCoveredOriginalPlusSource.coveredPlusPayload p hd two f0 finite input raw ≠ 0 →
      (∃ edge : source.molecule.data.incidence.Edge,
        |Real.log p.epsilon| ^ Cv < ‖(raw.1 edge).2‖) →
      ∃ bottom : source.molecule.data.incidence.BottomEnd,
        c * |Real.log p.epsilon| ^ Cv < ‖(raw.1 bottom.val).2‖) :
    (∫⁻ raw, (velocityTailSet (source := source) (d := d) Cv p.epsilon).indicator
        (Section92ActualCoveredOriginalPlusSource.coveredPlusPayload p hd two f0 finite input) raw
      ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon) ≤
      ENNReal.ofReal (Real.exp (-(beta / 5) * (c * |Real.log p.epsilon| ^ Cv) ^ 2)) *
        ∫⁻ raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence,
          ENNReal.ofReal (source.gain.factor d p.epsilon *
          ((Bq + 1) ^ source.molecule.data.incidence.lineCount *
            Real.exp (-(beta / 5) *
              ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)))
          ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon := by
  calc
    _ ≤ ∫⁻ raw, ENNReal.ofReal (Real.exp (-(beta / 5) * (c * |Real.log p.epsilon| ^ Cv) ^ 2)) *
        ENNReal.ofReal (source.gain.factor d p.epsilon *
          ((Bq + 1) ^ source.molecule.data.incidence.lineCount *
            Real.exp (-(beta / 5) *
              ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2)))
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon := by
      apply lintegral_mono
      intro raw
      exact covered_payload_tail_le p hd two f0 finite input tau_same beta betaPositive c Cv
        cPositive q ell before highest T horizon Bq BqNonnegative solutionBound propagation raw
    _ = _ := lintegral_const_mul'
        (ENNReal.ofReal (Real.exp (-(beta / 5) * (c * |Real.log p.epsilon| ^ Cv) ^ 2)))
        (fun raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
          ENNReal.ofReal (source.gain.factor d p.epsilon *
          ((Bq + 1) ^ source.molecule.data.incidence.lineCount *
            Real.exp (-(beta / 5) *
              ∑ edge : source.molecule.data.incidence.BottomEnd, ‖(raw.1 edge.val).2‖ ^ 2))))
        ENNReal.ofReal_ne_top

/-- The Gaussian tail factor is absorbed by any power of `|log epsilon|`
at a fixed rate. One clean elementary bound: `exp(-a * x^2) ≤ (n/a)^n *
x^(-K)` with `n = ⌈K/2⌉ + 1`, from `1 + y ≤ exp y`. -/
theorem velocity_tail_factor_le_log_power (a : ℝ) (aPositive : 0 < a) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-a * x ^ 2) ≤ C * x ^ (-K) := by
  let n : ℕ := Nat.ceil (K / 2) + 1
  have nPositive : (0:ℝ) < (n : ℝ) := by dsimp only [n]; positivity
  have kn : K ≤ 2 * (n : ℝ) := by
    have ceil := Nat.le_ceil (K / 2)
    dsimp only [n]
    have cast : (Nat.ceil (K / 2) + 1 : ℕ) = (Nat.ceil (K / 2) : ℝ) + 1 := by
      exact_mod_cast rfl
    rw [cast]
    linarith
  refine ⟨((n : ℝ) / a) ^ n, by positivity, ?_⟩
  intro x xOne
  have yPositive : 0 < a * x ^ 2 := by positivity
  have key : (a * x ^ 2 / (n : ℝ)) ^ n ≤ Real.exp (a * x ^ 2) := by
    calc
      (a * x ^ 2 / (n : ℝ)) ^ n ≤ (1 + a * x ^ 2 / (n : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [yPositive]) n
      _ ≤ (Real.exp (a * x ^ 2 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a * x ^ 2 / (n : ℝ))]) n
      _ = Real.exp ((n : ℝ) * (a * x ^ 2 / (n : ℝ))) := by
        rw [Real.exp_nat_mul]
      _ = Real.exp (a * x ^ 2) := by
        congr 1
        field_simp [nPositive.ne']
  have scaled : x ^ (2 * n) ≤ ((n : ℝ) / a) ^ n * Real.exp (a * x ^ 2) := by
    have rewrite : x ^ (2 * n) = ((n : ℝ) / a) ^ n * (a * x ^ 2 / (n : ℝ)) ^ n := by
      rw [← mul_pow,
        show (n : ℝ) / a * (a * x ^ 2 / (n : ℝ)) = x ^ 2 by field_simp [aPositive.ne', nPositive.ne'],
        ← pow_mul]
    rw [rewrite]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  have inverse : Real.exp (-a * x ^ 2) ≤ ((n : ℝ) / a) ^ n * (x ^ (2 * n))⁻¹ := by
    have cancel : Real.exp (-a * x ^ 2) * x ^ (2 * n) ≤ ((n : ℝ) / a) ^ n := by
      calc
        Real.exp (-a * x ^ 2) * x ^ (2 * n) ≤
            Real.exp (-a * x ^ 2) * (((n : ℝ) / a) ^ n * Real.exp (a * x ^ 2)) :=
          mul_le_mul_of_nonneg_left scaled (Real.exp_pos _).le
        _ = ((n : ℝ) / a) ^ n := by
          rw [neg_mul, Real.exp_neg, ← mul_assoc, mul_right_comm, inv_mul_cancel₀ (Real.exp_pos _).ne',
            one_mul]
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (by linarith : (0:ℝ) < x) _)).mpr cancel
  have shrink : (x ^ (2 * n))⁻¹ ≤ x ^ (-K) := by
    rw [← Real.rpow_natCast x (2 * n), ← Real.rpow_neg (by positivity : 0 ≤ x)]
    apply Real.rpow_le_rpow_of_exponent_le xOne
    have : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by exact_mod_cast rfl
    rw [this]
    linarith
  exact inverse.trans (mul_le_mul_of_nonneg_left shrink (by positivity))

/-- **Tail absorption.** With `Cv ≥ 1` and `epsilon ≤ e⁻¹`, the Gaussian
tail factor at the covered reserve rate is bounded by a constant (chosen
after `K`, `beta` and `c`) times `|log epsilon| ^ (-K)`. -/
theorem velocity_tail_factor_le (beta c Cv K : ℝ) (betaPositive : 0 < beta)
    (cPositive : 0 < c) (cvOne : 1 ≤ Cv) :
    ∃ C : ℝ, 0 < C ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ Real.exp (-1) →
      Real.exp (-(beta / 5) * (c * |Real.log epsilon| ^ Cv) ^ 2) ≤
        C * |Real.log epsilon| ^ (-K) := by
  obtain ⟨C, cPositiveC, bound⟩ := velocity_tail_factor_le_log_power
    (beta * c ^ 2 / 5) (by positivity) K
  refine ⟨C, cPositiveC, ?_⟩
  intro epsilon epsilonPositive small
  have logNegative : Real.log epsilon < 0 :=
    Real.log_neg epsilonPositive (small.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num)))
  have logLarge : 1 ≤ |Real.log epsilon| := by
    have logBound := Real.log_le_log epsilonPositive small
    rw [Real.log_exp] at logBound
    rw [abs_of_neg logNegative]
    linarith
  have grow : c ^ 2 * |Real.log epsilon| ^ 2 ≤ (c * |Real.log epsilon| ^ Cv) ^ 2 := by
    have hy : (0:ℝ) ≤ |Real.log epsilon| := abs_nonneg _
    rw [mul_pow, ← Real.rpow_two (|Real.log epsilon| ^ Cv), ← Real.rpow_two |Real.log epsilon|,
      ← Real.rpow_mul hy Cv 2]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    apply Real.rpow_le_rpow_of_exponent_le logLarge
    linarith [cvOne]
  have scaled := mul_le_mul_of_nonneg_left grow (by positivity : (0:ℝ) ≤ beta / 5)
  have exponent : -(beta / 5) * (c * |Real.log epsilon| ^ Cv) ^ 2 ≤
      -(beta * c ^ 2 / 5) * |Real.log epsilon| ^ 2 := by
    linarith
  exact (Real.exp_le_exp.mpr exponent).trans (bound |Real.log epsilon| logLarge)

end
end Boltzmann.Estimates.Section92ActualCoveredOriginalPlusVelocityTail
