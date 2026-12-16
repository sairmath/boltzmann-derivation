module

public import Boltzmann.Estimates.Proposition518Equation579H0SelectedForestMixedPowerCompression
public import Boltzmann.Estimates.Proposition518Equation579H0SelectedForestPreAbsorption
public import Boltzmann.Estimates.Proposition518Equation579WeightedOuterLogSqAbsorption

/-!
# Selected-forest mixed-power epsilon rate around equation (5.79)

## Source map and scope

Equations (5.77)--(5.80), printed on page 55, retain the powers contributed
by `H1` and the selected Penrose forest after the local spatial integrals have
been bounded.  This module connects that exact mixed-power sum to the weighted
finite generating function and then applies the logarithmic-square scalar
absorber.  It is a corrected terminal rate step toward equations
(5.81)--(5.82), printed on page 56.

The scalar endpoint imported here uses the page-62 Step-5 logarithmic-power
infrastructure and the page-62 final finite-sum absorber.  Those scalar bounds
control the outer factors left by the exact retained-label and selected-edge
generating functions; they do not alter either finite carrier.

The first theorem preserves the literal `H0`, `H1`, certified-output carrier,
selected forest, and exact `h0Candidate = H0` filter through the definition of
`equation579H0SelectedPreAbsorptionMixedPowerSum`.  It explicitly bridges the
implementation representations
`ofReal (epsilon ^ (initialLinkUpsilon d * |H1|))` and
`ofReal (epsilon ^ initialLinkUpsilon d) ^ |H1|`.

The second theorem fixes `d`, the finite density factor `rho`, and the target
power before choosing one positive epsilon threshold.  It uses the same
epsilon in both branch weights and explicitly bridges
`ofReal (epsilon ^ (d : ℝ))` and `ofReal epsilon ^ d`.  The threshold is
chosen before the parameters, dependencies, particle count, and nonempty
retained label set `H0`.

## Nonclaims

This module does not infer a termwise fact from an aggregate identity.  It
does not prove a sum--integral interchange, a uniform-in-`rho` rate, a
positive target exponent without an additional caller hypothesis, complete
equation (5.82), Proposition 5.18, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem ofReal_initialLinkUpsilon_mul_card
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) (k : ℕ) :
    ENNReal.ofReal
        (epsilon ^ (initialLinkUpsilon d * (k : ℝ))) =
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d) ^ k := by
  rw [Real.rpow_mul hepsilon.le, Real.rpow_natCast]
  rw [ENNReal.ofReal_pow
    (Real.rpow_nonneg hepsilon.le (initialLinkUpsilon d)) k]

private theorem ofReal_epsilon_rpow_nat_eq_ofReal_pow
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (d : ℕ) :
    ENNReal.ofReal (epsilon ^ (d : ℝ)) =
      ENNReal.ofReal epsilon ^ d := by
  rw [← ENNReal.ofReal_rpow_of_pos hepsilon]
  exact ENNReal.rpow_natCast _ d

/-- The exact mixed power left by fixed-branch integration is compressed by
the weighted selected-output and retained-label generating functions.  Both
implementation representations are bridged explicitly. -/
theorem equation579H0SelectedPreAbsorptionMixedPowerSum_le_weightedOuter
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H0 : PaperLabelSubset s) (hH0 : H0.1.Nonempty) (rho : ℝ≥0∞) :
    equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho ≤
      (1 + rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d)) ^ (s ^ 2) *
        ((s : ℝ≥0∞) *
            ENNReal.ofReal
              (parameters.epsilon ^ initialLinkUpsilon d) *
            (1 + ENNReal.ofReal
              (parameters.epsilon ^ initialLinkUpsilon d)) ^ s +
          ((s ^ 2 : ℕ) : ℝ≥0∞) *
            (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
              euclideanBallVolumeConstant d))) := by
  classical
  unfold equation579H0SelectedPreAbsorptionMixedPowerSum
  calc
    (∑ H1 : PaperLabelSubset s,
      ∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          ENNReal.ofReal
              (parameters.epsilon ^
                (initialLinkUpsilon d * (H1.1.card : ℝ))) *
            (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
              euclideanBallVolumeConstant d)) ^
              ((equation579UnorderedPenroseSpecification H1).selected
                F.1).card
        else 0) =
      ∑ H1 : PaperLabelSubset s,
        ENNReal.ofReal
            (parameters.epsilon ^ initialLinkUpsilon d) ^ H1.1.card *
          ∑ F : {output : Equation579UnorderedPenroseForest H1 //
              output ∈ (equation579UnorderedPenroseSpecification H1).range
                (equation579UnorderedPenrosePossibleEdges H1)},
            if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
                (equation579UnorderedPenroseSpecification H1) F = H0 then
              (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
                euclideanBallVolumeConstant d)) ^
                ((equation579UnorderedPenroseSpecification H1).selected
                  F.1).card
            else 0 := by
      apply Finset.sum_congr rfl
      intro H1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      by_cases hretained :
          (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0
      · simp only [hretained, ite_eq_left]
        rw [ofReal_initialLinkUpsilon_mul_card
          parameters.epsilon_positive H1.1.card]
      · simp [hretained]
    _ ≤ (1 + rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d)) ^ (s ^ 2) *
        ((s : ℝ≥0∞) *
            ENNReal.ofReal
              (parameters.epsilon ^ initialLinkUpsilon d) *
            (1 + ENNReal.ofReal
              (parameters.epsilon ^ initialLinkUpsilon d)) ^ s +
          ((s ^ 2 : ℕ) : ℝ≥0∞) *
            (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
              euclideanBallVolumeConstant d))) :=
      equation579_sum_H1_retained_mixed_rpow_le H0 hH0
        (ENNReal.ofReal
          (parameters.epsilon ^ initialLinkUpsilon d))
        (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d))

/-- For every target below both positive branch exponents, one threshold
compresses the exact mixed retained sum to that epsilon rate.  The finite
spatial-density constant is fixed before the threshold. -/
theorem exists_pos_equation579H0SelectedPreAbsorptionMixedPowerSum_le_epsilonPower
    (d : ℕ) (rho : ℝ≥0∞) (hd : 0 < d) (hrho : rho ≠ ⊤)
    (targetRate : ℝ)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters) {s : ℕ},
          (s : ℝ) ≤ |Real.log parameters.epsilon| →
          ∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
            equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho ≤
              ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  let constant : ℝ≥0∞ := rho * euclideanBallVolumeConstant d
  have hconstant : constant ≠ ⊤ := by
    apply ENNReal.mul_ne_top hrho
    unfold euclideanBallVolumeConstant
    exact ENNReal.ofReal_ne_top
  obtain ⟨epsilon0, hepsilon0, hscalar⟩ :=
    exists_pos_logCap_mixedWeightedOuter_le_epsilonPower
      constant hconstant
      (initialLinkUpsilon_pos d) (by exact_mod_cast hd)
      htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hepsilon data s hs H0 hH0
  have hepsilonPower :=
    ofReal_epsilon_rpow_nat_eq_ofReal_pow
      parameters.epsilon_positive d
  have hweight :
      rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
          euclideanBallVolumeConstant d) =
        constant * ENNReal.ofReal
          (parameters.epsilon ^ (d : ℝ)) := by
    rw [hepsilonPower]
    simp only [constant]
    ac_rfl
  calc
    equation579H0SelectedPreAbsorptionMixedPowerSum data H0 rho ≤
        (1 + rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
            euclideanBallVolumeConstant d)) ^ (s ^ 2) *
          ((s : ℝ≥0∞) *
              ENNReal.ofReal
                (parameters.epsilon ^ initialLinkUpsilon d) *
              (1 + ENNReal.ofReal
                (parameters.epsilon ^ initialLinkUpsilon d)) ^ s +
            ((s ^ 2 : ℕ) : ℝ≥0∞) *
              (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
                euclideanBallVolumeConstant d))) :=
      equation579H0SelectedPreAbsorptionMixedPowerSum_le_weightedOuter
        data H0 hH0 rho
    _ = (1 + constant * ENNReal.ofReal
            (parameters.epsilon ^ (d : ℝ))) ^ (s ^ 2) *
          ((s : ℝ≥0∞) *
              ENNReal.ofReal
                (parameters.epsilon ^ initialLinkUpsilon d) *
              (1 + ENNReal.ofReal
                (parameters.epsilon ^ initialLinkUpsilon d)) ^ s +
            ((s ^ 2 : ℕ) : ℝ≥0∞) *
              (constant * ENNReal.ofReal
                (parameters.epsilon ^ (d : ℝ)))) := by rw [hweight]
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ targetRate) :=
      hscalar parameters.epsilon parameters.epsilon_positive hepsilon s hs

#print axioms equation579H0SelectedPreAbsorptionMixedPowerSum_le_weightedOuter
#print axioms
  exists_pos_equation579H0SelectedPreAbsorptionMixedPowerSum_le_epsilonPower

end

end Boltzmann.Estimates
