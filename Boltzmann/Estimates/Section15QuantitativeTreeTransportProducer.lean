module

public import Boltzmann.Estimates.Section15QuantitativeTreeTransportWord
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalLayers

/-!
# Section 15 tree, file 11: the transport producer

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3, Case 2, with the analog (15.2) of (9.51) and the leaf count
`C^{|M|} |log ε|^{C* ρ}` of Proposition 9.7.

GAIN's output on the carrier `C = M°^{+j}` is read on `M°` through the
relayered word of the previous module: the splitting tree, the cut trees,
the cells and hence the partition of the whole original variable space are
literally the same; legality, classification and once-only payment are read
back; the counters are equal. What changes is the root number and the
constants:
* the ledger: GAIN's regular (9.51) on `C` with `|H′| = s(C) = s(M°) + j` gives,
  on every leaf, `(υ/2)·#good + (d−1)(s(M°) − #bad) ≥ C13₉₇⁻¹ρ(C) − (d−1)j`;
  with `j = 2 − κ ≤ 2`, `ρ' ≤ ρ(C)` and `C13₉₇ ≤ C13` this is at least
  `C13⁻¹ρ' − 2(d−1)`;
* the leaf count: `C₉₇^{|M|}|log ε|^{C*₉₇ρ(C)}` with `ρ(C) ≤ 2ρ' + κ + 2 + 2Γ`
  is at most `C^{|M|}|log ε|^{C*(1 + ρ' + κ)}` once `C₉₇ ≤ C`,
  `C*₉₇(2Γ + 2) ≤ C*` and `|log ε| ≥ 1` (from `ε₀ ≤ e⁻¹`).

The result is file 11's producer `artificialRootTransportProducer`.

Nonclaims: GAIN's Proposition 9.7 for the relaxed caps is a premise of the
target (`ArtificialRootTransport`), not a result here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeTransport

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
open Boltzmann.Estimates.Section15QuantitativeTree

noncomputable section

/-! ## Numerical lemmas -/

/-- `|log ε| ≥ 1` for `0 < ε ≤ e⁻¹`. -/
theorem one_le_abs_log {epsilon : ℝ} (positive : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-1)) : 1 ≤ |Real.log epsilon| := by
  have upper : Real.log epsilon ≤ -1 := by
    calc
      Real.log epsilon ≤ Real.log (Real.exp (-1)) := Real.log_le_log positive small
      _ = -1 := Real.log_exp (-1)
  rw [abs_of_neg (by linarith)]
  linarith

/-- The artificial-root growth of `ρ` is paid by `(2Γ + 2)(1 + ρ' + κ)`. -/
theorem growth_le (Gamma rhoPrime kappa : ℝ) (gamma : 0 ≤ Gamma) (rho : 0 ≤ rhoPrime)
    (kap : 0 ≤ kappa) :
    2 * rhoPrime + kappa + 2 + 2 * Gamma ≤ (2 * Gamma + 2) * (1 + rhoPrime + kappa) := by
  nlinarith [mul_nonneg gamma rho, mul_nonneg gamma kap]

/-- The leaf count of GAIN's output fits the page-178 leaf count. -/
theorem leafCount_le {Gamma : ℕ} {gainConstants constants : Constants} {epsilonZero : ℝ}
    (relations : TransportConstants Gamma gainConstants constants epsilonZero)
    {epsilon : ℝ} (logLarge : 1 ≤ |Real.log epsilon|) (atoms rhoC rhoPrime kappa : ℕ)
    (growth : rhoC ≤ 2 * rhoPrime + kappa + 2 + 2 * Gamma) {count : ℝ}
    (gainBound : count ≤ gainConstants.caseBase ^ atoms *
      Real.rpow |Real.log epsilon| (gainConstants.cStar * (rhoC : ℝ))) :
    count ≤ constants.caseBase ^ atoms *
      Real.rpow |Real.log epsilon|
        (constants.cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) := by
  have baseOne := gainConstants.caseBase_one
  have starOne := gainConstants.cStar_one
  have base : gainConstants.caseBase ^ atoms ≤ constants.caseBase ^ atoms :=
    pow_le_pow_left₀ (by linarith) relations.caseBase_le atoms
  have growthReal : (rhoC : ℝ) ≤ 2 * (rhoPrime : ℝ) + (kappa : ℝ) + 2 + 2 * (Gamma : ℝ) := by
    exact_mod_cast growth
  have paid := growth_le (Gamma : ℝ) (rhoPrime : ℝ) (kappa : ℝ) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have exponent : gainConstants.cStar * (rhoC : ℝ) ≤
      constants.cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) := by
    have nonneg : 0 ≤ 1 + (rhoPrime : ℝ) + (kappa : ℝ) := by positivity
    calc
      gainConstants.cStar * (rhoC : ℝ) ≤
          gainConstants.cStar * ((2 * (Gamma : ℝ) + 2) * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) :=
        mul_le_mul_of_nonneg_left (growthReal.trans paid) (by linarith)
      _ = (gainConstants.cStar * (2 * (Gamma : ℝ) + 2)) * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) := by
        ring
      _ ≤ constants.cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ)) :=
        mul_le_mul_of_nonneg_right relations.cStar_le nonneg
  have power : Real.rpow |Real.log epsilon| (gainConstants.cStar * (rhoC : ℝ)) ≤
      Real.rpow |Real.log epsilon| (constants.cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le logLarge exponent
  calc
    count ≤ gainConstants.caseBase ^ atoms *
        Real.rpow |Real.log epsilon| (gainConstants.cStar * (rhoC : ℝ)) := gainBound
    _ ≤ constants.caseBase ^ atoms *
        Real.rpow |Real.log epsilon| (constants.cStar * (1 + (rhoPrime : ℝ) + (kappa : ℝ))) := by
      apply mul_le_mul base power (Real.rpow_nonneg (abs_nonneg _) _)
      exact pow_nonneg (by linarith [relations.caseBase_le]) atoms

/-- GAIN's regular (9.51) on the carrier gives the artificial-root lower bound
on the relayered ledger. -/
theorem ledger_lower {d : ℕ} {gainConstants constants : Constants}
    (cThirteen : gainConstants.cThirteen ≤ constants.cThirteen) (dimension : 2 ≤ d)
    (rhoPrime rhoC sourceRoots chosen good bad : ℕ) (rhoLe : rhoPrime ≤ rhoC) (chosenLe : chosen ≤ 2)
    (gain : gainConstants.cThirteen⁻¹ * (rhoC : ℝ) - 0 ≤
      RawIncidence.upsilon d / 2 * (good : ℝ) +
        ((d : ℝ) - 1) * (((sourceRoots + chosen : ℕ) : ℝ) - (bad : ℝ))) :
    constants.cThirteen⁻¹ * (rhoPrime : ℝ) - 2 * ((d : ℝ) - 1) ≤
      RawIncidence.upsilon d / 2 * (good : ℝ) + ((d : ℝ) - 1) * ((sourceRoots : ℝ) - (bad : ℝ)) := by
  have positive := gainConstants.cThirteen_pos
  have inverse : constants.cThirteen⁻¹ ≤ gainConstants.cThirteen⁻¹ :=
    inv_anti₀ positive cThirteen
  have rhoReal : (rhoPrime : ℝ) ≤ (rhoC : ℝ) := by exact_mod_cast rhoLe
  have scaled : constants.cThirteen⁻¹ * (rhoPrime : ℝ) ≤ gainConstants.cThirteen⁻¹ * (rhoC : ℝ) :=
    calc
      constants.cThirteen⁻¹ * (rhoPrime : ℝ) ≤ gainConstants.cThirteen⁻¹ * (rhoPrime : ℝ) :=
        mul_le_mul_of_nonneg_right inverse (Nat.cast_nonneg _)
      _ ≤ gainConstants.cThirteen⁻¹ * (rhoC : ℝ) :=
        mul_le_mul_of_nonneg_left rhoReal (inv_nonneg.mpr positive.le)
  have dReal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast dimension
  have chosenReal : (chosen : ℝ) ≤ 2 := by exact_mod_cast chosenLe
  have shift : ((d : ℝ) - 1) * (chosen : ℝ) ≤ 2 * ((d : ℝ) - 1) := by nlinarith
  push_cast at gain
  nlinarith

/-! ## The producer (target T) -/

theorem artificialRootTransportProducer : ArtificialRootTransportProducer := by
  intro d Gamma L gainConstants constants epsilonZero relations parameters compatible sameL sameGamma
    epsilonSmall ell source qualified large links selection _rootsFact _lowerEq lowerLe upperLe input
    aligned outputs
  let roots : ExplicitRoots (carrier source selection) := ⟨_, rfl⟩
  obtain ⟨out⟩ := outputs roots (carrierInput input) (carrierInput_aligned input aligned)
  have chosenTop := selection.chosenTopLines (removal source)
  have logLarge : 1 ≤ |Real.log parameters.epsilon| :=
    one_le_abs_log parameters.epsilon_positive (epsilonSmall.le.trans relations.epsilonZero_le)
  have lowerRho := removal_truncationLowerRho source
  have kappa := removal_truncationTopKappa source
  refine ⟨{ word := relayeredWord out.word
            legal := fun leaf => relayered_legal out.word out.legal leaf
            leafCount := ?_
            classified := fun leaf => relayered_classified input out.word leaf (out.classified leaf)
            paidOnce := fun leaf => relayered_paidOnce out.word leaf (out.paidOnce leaf)
            estimate := ?_ }⟩
  · -- the page-178 leaf count
    unfold LeafCountBound
    rw [relayered_card_leaf, lowerRho, kappa]
    have growth : (carrier source selection).definition71Rho ≤
        2 * truncationLowerRho source + truncationTopKappa source + 2 + 2 * Gamma := by
      rw [← sameGamma]
      exact upperLe
    exact leafCount_le relations logLarge _ _ _ _ growth out.leafCount
  · -- the artificial-root lower bound on every leaf
    intro leaf
    have rootsCard : roots.labels.card =
        Proposition97Blueprint.rootCard (removal source) + selection.lines.card := by
      rw [← q97_qualified_rootCard_eq roots]
      exact artificial_rootCard chosenTop
    have gain : gainConstants.cThirteen⁻¹ * ((carrier source selection).definition71Rho : ℝ) - 0 ≤
        RawIncidence.upsilon d / 2 * (goodCount (carrierInput input) out.word leaf : ℝ) +
          ((d : ℝ) - 1) * (((Proposition97Blueprint.rootCard (removal source) +
            selection.lines.card : ℕ) : ℝ) - (badCount out.word leaf : ℝ)) := by
      rw [← rootsCard]
      exact out.estimate leaf
    unfold ledger
    rw [relayered_goodCount, relayered_badCount]
    have rhoLe : truncationLowerRho (removal source) ≤ (carrier source selection).definition71Rho := by
      rw [lowerRho]
      exact lowerLe
    have chosenLe : selection.lines.card ≤ 2 := by
      rw [selection.card_eq]
      omega
    exact ledger_lower relations.cThirteen_le input.dimension _ _ _ _ _ _ rhoLe chosenLe gain

end

end Boltzmann.Estimates.Section15QuantitativeTreeTransport
