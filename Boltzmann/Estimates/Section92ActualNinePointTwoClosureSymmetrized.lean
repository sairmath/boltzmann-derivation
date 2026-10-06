module

public import Boltzmann.Estimates.Section92ActualNinePointTwoClosureWitness
public import Boltzmann.Estimates.Section92ActualCellSymmetrizationB
public import Boltzmann.Estimates.Section92ActualNinePointTwoNoOBornAssembly

/-!
# The sector input on the Outputs without O-born empty ends, through the cell symmetrization

Locked arXiv:2408.07818v3: the per-leaf (9.81) and the paragraph after it
(printed p. 90), the (9.54) counts (pp. 85–86), the lower gaps (9.23)
(pp. 78–82), Definition 9.4 (pp. 83–84), Definition 8.9 (splitting into
sub-cases, p. 69) and Proposition 9.7 (p. 79).

The deficit ledger input at incoming-witness choices restricted to the Outputs
admissible for the cell symmetrization (`SymmetrizedAdmissibleB`: no O-born empty
end, cells invariant under grafting the source empty-end coordinates) gives the
capped (9.81) leaf sum with the canonical deficit on those Outputs
(`Section92ActualNinePointTwoClosureWitness`). An arbitrary Output core without
O-born empty ends is replaced by its symmetrization
`PerLeafCore.symmetrize hε output` (`Section92ActualCellSymmetrizationOutput`),
which is admissible, keeps the (9.23) gaps, and keeps the (9.54) counts at
`max 1 C954` (`Section92ActualCellSymmetrizationB`). Along the leaf equivalence
the bad counts and the canonical unpaid ends are the same and the good counts only
increase, and the leaf scalar decreases in the good count once
`|log ε| ^ K₀ ε ^ υ ≤ 1` (a smallness of `ε` fixed after `K₀`). The left side
(the capped payload integral of the source) does not depend on the Output.

## What is proved

* `leafScalar_le_of_goodCount_le`: the (9.81) leaf scalar
  `|log ε| ^ (K (ρ + g)) ε ^ (υ (g - u) - (d - 1) b) Y Z` decreases in `g` when
  every `|log ε| ^ (K n) ε ^ (υ n) ≤ 1`.
* `cappedLeafSumDeficitInputNB_of_ledgerDeficitWitnessTransfersWS`:
  `LedgerDeficitWitnessTransfersInputWS d Γ hd (SymmetrizedAdmissibleB d) →
  CappedLeafSumDeficitInputNB d Γ hd`, with the deficit of a leaf of the ORIGINAL
  Output its number of canonical unpaid ends.

## Nonclaims

The restricted witness input (equivalently the terminal theorem
`MatchedEmptyTerminalWTargetB`) is not produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoClosure

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualNinePointTwoAssembly Section92ActualNinePointTwoDeficitAssembly
open Section92ActualNinePointTwoNoOBornAssembly Section92ActualOBornEmptyEnds
open Section92ActualPerLeafRateB
open Section92ActualLinkEmptyMatchingB Section92ActualLinkLedgerWitnessB
open Section92ActualCellSymmetrization
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open scoped ENNReal BigOperators

noncomputable section

/-! ## The leaf scalar decreases in the good count -/

section Scalar

-- copy of the private exists_log_good_payment in Section92WholeRateNumericAbsorption
private theorem exists_log_good_payment (K margin : ℝ)
    (costNonnegative : 0 ≤ K) (marginPositive : 0 < margin) :
    ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero < 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilonZero → ∀ good : ℕ,
        |Real.log epsilon| ^ (K * (good : ℝ)) *
          epsilon ^ (margin * (good : ℝ)) ≤ 1 := by
  let threshold := max 2 ((2 * K / margin) ^ 2)
  have thresholdPositive : 0 < threshold :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Real.exp (-threshold), Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos thresholdPositive)
  · intro epsilon epsilonPositive small good
    have logBound : Real.log epsilon ≤ -threshold := by
      have comparison := Real.log_le_log epsilonPositive small
      rwa [Real.log_exp] at comparison
    have logNegative : Real.log epsilon < 0 :=
      logBound.trans_lt (neg_neg_of_pos thresholdPositive)
    let scale := |Real.log epsilon|
    have scaleEq : scale = -Real.log epsilon := abs_of_neg logNegative
    have large : threshold ≤ scale := by rw [scaleEq]; linarith
    have scalePositive : 0 < scale := thresholdPositive.trans_le large
    have rootPositive : 0 < Real.sqrt scale := Real.sqrt_pos.mpr scalePositive
    have rootBound : 2 * K / margin ≤ Real.sqrt scale :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans large)
    have weightedRoot : 2 * K ≤ margin * Real.sqrt scale := by
      have weighted := (div_le_iff₀ marginPositive).mp rootBound
      simpa only [mul_comm] using weighted
    have logarithm : Real.log scale ≤ 2 * Real.sqrt scale := by
      have bound := Real.log_le_sub_one_of_pos rootPositive
      rw [Real.log_sqrt scalePositive.le] at bound
      linarith
    have logarithmicCost : K * Real.log scale ≤ margin * scale := by
      have first := mul_le_mul_of_nonneg_left logarithm costNonnegative
      have second := mul_le_mul_of_nonneg_right weightedRoot rootPositive.le
      rw [mul_assoc margin, Real.mul_self_sqrt scalePositive.le] at second
      nlinarith
    change scale ^ (K * (good : ℝ)) * epsilon ^ (margin * (good : ℝ)) ≤ 1
    rw [Real.rpow_def_of_pos scalePositive, Real.rpow_def_of_pos epsilonPositive,
      ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have paid := mul_le_mul_of_nonneg_right logarithmicCost (Nat.cast_nonneg good)
    have logepsilon : Real.log epsilon = -scale := by linarith [scaleEq]
    rw [logepsilon]
    nlinarith [paid]

/-- **The (9.81) leaf scalar decreases in the good count** once the logarithm of
every good gain is paid by its epsilon gain: with `|log ε| ^ (K n) ε ^ (υ n) ≤ 1`
for every `n`, raising the good count `g` (with the deficit `u`, the bad count
`b` and the nonnegative factors `Y`, `Z` fixed) does not raise
`|log ε| ^ (K (ρ + g)) ε ^ (υ (g - u) - (d - 1) b) Y Z`. -/
theorem leafScalar_le_of_goodCount_le {d : ℕ} {epsilon K : ℝ} (epsilonPositive : 0 < epsilon)
    (logPositive : 0 < |Real.log epsilon|)
    (payment : ∀ n : ℕ,
      |Real.log epsilon| ^ (K * (n : ℝ)) * epsilon ^ (upsilon d * (n : ℝ)) ≤ 1)
    (rho : ℕ) {good good' : ℕ} (more : good ≤ good') (unpaid bad : ℕ) {Y Z : ℝ}
    (YNonnegative : 0 ≤ Y) (ZNonnegative : 0 ≤ Z) :
    |Real.log epsilon| ^ (K * ((rho : ℝ) + (good' : ℝ))) *
          epsilon ^ (upsilon d * ((good' : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) *
        Y * Z ≤
      |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
          epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) *
        Y * Z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le more
  rw [Nat.cast_add]
  have logSplit : |Real.log epsilon| ^ (K * ((rho : ℝ) + ((good : ℝ) + (n : ℝ)))) =
      |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
        |Real.log epsilon| ^ (K * (n : ℝ)) := by
    rw [← Real.rpow_add logPositive]
    congr 1
    ring
  have epsilonSplit : epsilon ^ (upsilon d * (((good : ℝ) + (n : ℝ)) - (unpaid : ℝ)) -
      ((d : ℝ) - 1) * (bad : ℝ)) =
      epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) *
        epsilon ^ (upsilon d * (n : ℝ)) := by
    rw [← Real.rpow_add epsilonPositive]
    congr 1
    ring
  rw [logSplit, epsilonSplit]
  have base : 0 ≤ |Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
      epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg logPositive.le _) (Real.rpow_nonneg epsilonPositive.le _)
  calc _ = (|Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
          epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ))) *
        (|Real.log epsilon| ^ (K * (n : ℝ)) * epsilon ^ (upsilon d * (n : ℝ))) * (Y * Z) := by
        ring
    _ ≤ (|Real.log epsilon| ^ (K * ((rho : ℝ) + (good : ℝ))) *
          epsilon ^ (upsilon d * ((good : ℝ) - (unpaid : ℝ)) - ((d : ℝ) - 1) * (bad : ℝ))) *
        1 * (Y * Z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (payment n) base)
          (mul_nonneg YNonnegative ZNonnegative)
    _ = _ := by ring

end Scalar

/-! ## The sector input on the Outputs without O-born empty ends -/

section Symmetrized

/-- **Goal 1: the capped (9.81) sector input with deficits on the Outputs without
O-born empty ends, from the deficit ledger input at incoming-witness choices
restricted to the Outputs admissible for the cell symmetrization.** Constants:
`C₀` of the restricted bridge; `K₀` of the restricted bridge at the (9.54)
constant `max 1 C954`; the threshold the minimum of the restricted bridge's and of
the threshold below which `|log ε| ^ (K₀ n) ε ^ (υ n) ≤ 1`. At an Output core
`output` without O-born empty ends (with the (9.23) gaps and the (9.54) counts
at `C954`) the restricted bridge is applied to `output.symmetrize hε`; the deficit
of a leaf is `#canonicalUnpaidB output leaf`, with its side conditions
`canonicalUnpaid_bounds_of_member`. -/
theorem cappedLeafSumDeficitInputNB_of_ledgerDeficitWitnessTransfersWS (d Gamma : ℕ)
    (hd : 2 ≤ d)
    (transfers : LedgerDeficitWitnessTransfersInputWS d Gamma hd (SymmetrizedAdmissibleB d)) :
    CappedLeafSumDeficitInputNB d Gamma hd := by
  have canonical := cappedLeafSumCanonicalInputS_of_ledgerDeficitWitnessTransfersWS d Gamma hd
    (SymmetrizedAdmissibleB d) transfers
  intro beta Bq betaPositive BqNonnegative
  obtain ⟨C₀, C₀Positive, perLayers⟩ := canonical beta Bq betaPositive BqNonnegative
  refine ⟨C₀, C₀Positive, fun layers C954 Cv CvOne => ?_⟩
  obtain ⟨K₀, K₀Nonnegative, perWidth⟩ := perLayers layers (max 1 C954) Cv CvOne
  refine ⟨K₀, K₀Nonnegative, fun Delta DeltaSmall => ?_⟩
  obtain ⟨epsilonC, positiveC, cappedAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonG, positiveG, -, goodPayment⟩ :=
    exists_log_good_payment K₀ (upsilon d) K₀Nonnegative (upsilon_pos d)
  refine ⟨min epsilonC epsilonG, lt_min positiveC positiveG, ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated noOBorn count954 q
    ell before highest T horizon solutionBound schedule
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have smallC : p.epsilon ≤ epsilonC := small.trans (min_le_left _ _)
  have smallG : p.epsilon ≤ epsilonG := small.trans (min_le_right _ _)
  have logPositive : 0 < |Real.log p.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) p.Gamma
    linarith
  -- the symmetrized core: admissible, with the (9.23) gaps and the (9.54) counts at `max 1 C954`
  have separated' := thirtyThreeBSeparatedOnRestrictionCore_symmetrize epsilonPositive output
    separated
  have admissible' : SymmetrizedAdmissibleB d (output.symmetrize epsilonPositive) :=
    ⟨fun leaf => noOBorn (output.symmetrizeLeafEquiv epsilonPositive leaf),
      fun leaf w s => output.symmetrize_mem_originalCell_subst epsilonPositive leaf w s⟩
  have count954' : ∀ leaf : Leaf (output.symmetrize epsilonPositive).word,
      Eq954LeafCountBoundCore (max 1 C954) (output.symmetrize epsilonPositive) leaf :=
    fun leaf => eq954LeafCountBoundCore_symmetrize epsilonPositive output (le_max_left _ _) leaf
      (eq954LeafCountBoundCore_mono (le_max_right _ _)
        (count954 (output.symmetrizeLeafEquiv epsilonPositive leaf)))
  refine ⟨fun leaf => (canonicalUnpaidB output leaf).card,
    fun leaf => canonicalUnpaid_bounds_of_member output leaf member, fun X one => ?_⟩
  have YNonnegative : 0 ≤ (C₀ * (Delta.1 : ℝ)) ^ source.molecule.data.incidence.atomCount :=
    pow_nonneg (mul_nonneg C₀Positive.le (NNReal.coe_nonneg _)) _
  have ZNonnegative : 0 ≤ ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d :=
    Finset.prod_nonneg fun edge _ => pow_nonneg (zero_le_one.trans (one edge)) d
  refine (cappedAt p dimensionEq layersEq GammaEq smallC logSmall tauRange two f0 finite source
    constants input capLayer member tau_same density_same rhoOne
    (output.symmetrize epsilonPositive) noTwo separated' admissible' count954' q ell before
    highest T horizon solutionBound schedule X one).trans ?_
  rw [← (output.symmetrizeLeafEquiv epsilonPositive).sum_comp]
  refine Finset.sum_le_sum fun leaf _ => ENNReal.ofReal_le_ofReal ?_
  rw [output.symmetrize_badCount epsilonPositive leaf,
    canonicalUnpaidB_symmetrize epsilonPositive output leaf]
  exact leafScalar_le_of_goodCount_le epsilonPositive logPositive
    (goodPayment p.epsilon epsilonPositive smallG) _
    (output.symmetrize_goodCount epsilonPositive leaf) _ _ YNonnegative ZNonnegative

end Symmetrized

end

end Boltzmann.Estimates.Section92ActualNinePointTwoClosure
