module

public import Boltzmann.Estimates.Section92ActualNinePointTwoDeficitAssembly
public import Boltzmann.Estimates.Section92ActualLinkDeficitInputB

/-!
# The deficit ledger input supplies the sector input with deficits

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80), the local bounds (9.78)–(9.79), the per-leaf
(9.81) and the paragraph after it (printed pp. 88–90), Definition 9.4(3f) (p. 84),
Definition 3.20(1c) (p. 31) and Definition 7.1 (p. 62).

The deficit ledger input `LedgerDeficitWeightedNodeTerminalTransfersInput`
(`Section92ActualLinkDeficitInputB`) fixes the unpaid good empty ends of every leaf to the
canonical ones, `canonicalUnpaidB` (one root per atom-free initial-link tree,
`Section92ActualLinkEmptyMatchingB`). Its per-leaf bound
`exists_actual_word_981_capped_per_leaf_ledger_canonicalB` has the deficit `#canonicalUnpaidB`
in the epsilon exponent and carries the two side conditions `2 · #canonicalUnpaidB ≤ #good` and
`2 · #canonicalUnpaidB ≤ ρ` (proved from the source's membership in `F` or bounded `F^err`).

## What is proved

* `cappedLeafSumDeficitInput_of_ledgerDeficitTransfers`: the deficit ledger input supplies
  `CappedLeafSumDeficitInput` (`Section92ActualNinePointTwoDeficitAssembly`) with
  `unpaid leaf = #canonicalUnpaidB output leaf`: the proof of
  `cappedLeafSumInput_of_ledgerTransfers`, at the clock parameter `γ = min 1 (β/40)`, with
  `C₀ = nineEightyOneConstant d Γ γ Bq`, `K₀ = nineEightyOneLogExponent d L C954 Cv (2 K₁)` and a
  threshold also containing `e^{-c₁²}` and `e^{-(Bq+1)}`; the counting hypotheses are proved
  (`unselectedSourceAtomsCountB`, `unselectedTerminalsCountB`, `source_lineCount_le_leaf`).
* `ninePointTwoPerLeafInputsBoundedDeficit_of_ledgerDeficitTransfers` and
  `theoremOneClassicalExplicitRateStatement_of_ledgerDeficitTransfers`: Theorem 1 from the
  deficit ledger input, the (9.54) counts and the two other named producers.

## Nonclaims

No node or terminal transfer, no (9.54) count and neither of the two other named producers is
proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualNinePointTwoDeficitBridge

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open RawIncidence
open Section92ActualNinePointTwoAssembly Section92ActualNinePointTwoDeficitAssembly
open Section92ActualPerLeafRateB Section92ActualLeafCountsB
open Section92ActualLinkEmptyMatchingB Section92ActualLinkDeficitInputB
open scoped ENNReal BigOperators

noncomputable section

section Bridge

/-- **The capped (9.81) per-leaf bound with deficits from the deficit ledger input**: the proof
of `cappedLeafSumInput_of_ledgerTransfers` with
`exists_actual_word_981_capped_per_leaf_ledger_canonicalB`; the deficit of a leaf is the number
of its canonical unpaid ends, whose two side conditions that per-leaf bound supplies. -/
theorem cappedLeafSumDeficitInput_of_ledgerDeficitTransfers (d Gamma : ℕ) (hd : 2 ≤ d)
    (transfers : LedgerDeficitWeightedNodeTerminalTransfersInput d Gamma hd) :
    CappedLeafSumDeficitInput d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative
  set gamma := min 1 (beta / 40) with gammaDef
  have gammaPositive : 0 < gamma := lt_min one_pos (by positivity)
  have gammaUpper : gamma ≤ 1 := min_le_left _ _
  have gammaReserve : gamma ≤ beta / 40 := min_le_right _ _
  refine ⟨nineEightyOneConstant d Gamma gamma Bq,
    nineEightyOneConstant_pos d Gamma gammaPositive BqNonnegative, ?_⟩
  intro layers C954 Cv CvOne
  obtain ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, perWidth⟩ :=
    transfers beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨nineEightyOneLogExponent d layers C954 Cv (2 * K₁),
    nineEightyOneLogExponent_nonneg d layers C954 (by linarith), ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilonT, positiveT, transfersAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonE, positiveE, perLeafBound⟩ :=
    exists_actual_word_981_capped_per_leaf_ledger_canonicalB layers Gamma Delta Cv beta gamma hd
      betaPositive gammaPositive gammaUpper gammaReserve C954
  refine ⟨min epsilonT (min epsilonE (min (Real.exp (-(c₁ ^ 2))) (Real.exp (-(Bq + 1))))),
    lt_min positiveT (lt_min positiveE (lt_min (Real.exp_pos _) (Real.exp_pos _))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated count954 q ell
    before highest T horizon solutionBound schedule
  have epsilonPositive := p.epsilon_positive
  have smallT : p.epsilon ≤ epsilonT := small.trans (min_le_left _ _)
  have smallE : p.epsilon ≤ epsilonE := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallC₁ : p.epsilon ≤ Real.exp (-(c₁ ^ 2)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallBq : p.epsilon ≤ Real.exp (-(Bq + 1)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have logLarge : c₁ ^ 2 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by positivity) smallC₁
  have BqLog : Bq + 1 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by linarith) smallBq
  obtain ⟨gammaFold, gammaFoldUpper, links, ledger, cost, t, canonical, transfer, terminal,
    unitNodes, lossNodes, terminalBound⟩ := transfersAt p dimensionEq layersEq GammaEq smallT
      logSmall tauRange two f0 finite source constants input capLayer member tau_same density_same
      rhoOne output noTwo separated q ell before highest T horizon solutionBound
  obtain ⟨_B, _oneB, perOutput⟩ := perLeafBound p dimensionEq layersEq GammaEq smallE two f0
    finite source .regular constants input capLayer member
  obtain ⟨sides, bound⟩ := perOutput output noTwo separated tau_same tauRange q ell before highest
    T horizon Bq BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁
    K₁Nonnegative logLarge BqLog links ledger cost t canonical transfer terminal unitNodes
    lossNodes terminalBound count954 (fun leaf => unselectedSourceAtomsCountB output leaf noTwo)
    (fun leaf => unselectedTerminalsCountB output leaf noTwo) rhoOne
    (fun leaf => source_lineCount_le_leaf output leaf)
  exact ⟨fun leaf => (canonicalUnpaidB output leaf).card, sides,
    fun X one => bound schedule X one⟩

end Bridge

/-! ## Theorem 1 from the deficit ledger input -/

section TheoremOne

open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

/-- The named inputs with deficits from the deficit ledger input and the (9.54) counts. -/
theorem ninePointTwoPerLeafInputsBoundedDeficit_of_ledgerDeficitTransfers {d Gamma : ℕ}
    {hd : 2 ≤ d} (transfers : LedgerDeficitWeightedNodeTerminalTransfersInput d Gamma hd)
    (eq954Regular : ∃ C954 : ℕ, Eq954RegularInput d C954)
    (eq954Error : ∀ cStarBound : ℝ, ∃ C954 : ℕ,
      Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound) C954) :
    NinePointTwoPerLeafInputsBoundedDeficit d Gamma hd :=
  ⟨cappedLeafSumDeficitInput_of_ledgerDeficitTransfers d Gamma hd transfers, eq954Regular,
    eq954Error⟩

/-- **Theorem 1 from the deficit ledger input** (multi-link weighted node and terminal transfers
with the bounds of the global ledger, unpaid ends canonical), the (9.54) counts (the
error-family constant depending on a bound of `C*`) and the two other named producers. -/
theorem theoremOneClassicalExplicitRateStatement_of_ledgerDeficitTransfers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (transfers : LedgerDeficitWeightedNodeTerminalTransfersInput d Gamma hd)
    (eq954Regular : ∃ C954 : ℕ, Eq954RegularInput d C954)
    (eq954Error : ∀ cStarBound : ℝ, ∃ C954 : ℕ,
      Eq954ErrorInputOn d (fun constants => constants.cStar ≤ cStarBound) C954)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_ninePointTwoDeficitInputs d Gamma hd positiveGamma
    (ninePointTwoPerLeafInputsBoundedDeficit_of_ledgerDeficitTransfers transfers eq954Regular
      eq954Error)
    coveredThrough proposition63

end TheoremOne

end

end Boltzmann.Estimates.Section92ActualNinePointTwoDeficitBridge
