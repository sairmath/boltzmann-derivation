module

public import Boltzmann.Estimates.Prop97ErrorFinaleRelaxedUP

/-!
# The `F^err` finale: conditional assembly of the normalized-error I2

Locked source: arXiv:2408.07818v3, end of Section 13.5, "The finale: the
case when `M ∈ F^err_{Λ_ℓ}`" (printed page 169), both paragraphs.

For a normalized `F^err` candidate and its aligned input:
* if `ρ ≤ C*·C13·|H|`, part (a) on the relaxed chart
  (`errorFinale_normalizedOutput`) gives the output;
* otherwise `ρ > C*·C13·|H| ≥ C12·|H|` (the constant relation
  `C12 ≤ C*·C13`), so `|H| < C12⁻¹ρ`, the candidate satisfies the shared
  package (`SmallRootClauses.of_normalizedError`), and the generic small-root
  target gives GAIN's qualified `Output` on the same candidate and chart, with
  the regular (9.51); the error loss `C*|H| ≥ 0` only weakens it
  (`normalizedOutput_of_output`).

The same generic target gives the regular family's small-root branch
(`regularSmallRoot_of_smallRoot`), so both families share one proof.

Nonclaims: the generic small-root target `SmallRootProducer` is a premise,
not a result; no Proposition 9.7 for the regular family, no HUB majorant and
no Section 9.2 rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97ErrorFinale

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Qualified

noncomputable section

/-! ## Weakening by the error loss -/

/-- A qualified `Output` on a normalized candidate's own `.regular` chart is a
normalized-error `Output`: the same word, leaves, classification and ledger;
the regular (9.51) implies the error one since `C*|H| ≥ 0`. -/
def normalizedOutput_of_output {constants : Constants} {source : InitialGainMolecule} {d : ℕ}
    {epsilon : ℝ} (input : Proposition97NormalizedError.SourceInput source d epsilon)
    (out : Output constants input.toQualifiedSourceInput) :
    Proposition97NormalizedError.Output constants input where
  word := out.word
  legal := out.legal
  leafCount := out.leafCount
  classified := out.classified
  paidOnce := out.paidOnce
  estimate leaf := by
    have regular : constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) - 0 ≤
        (upsilon d / 2) * (goodCount input.toQualifiedSourceInput out.word leaf : ℝ) +
          ((d : ℝ) - 1) * ((rootCard source : ℝ) - (badCount out.word leaf : ℝ)) :=
      out.estimate leaf
    have loss : 0 ≤ constants.cStar * (rootCard source : ℝ) :=
      mul_nonneg (le_trans zero_le_one constants.cStar_one) (Nat.cast_nonneg _)
    change constants.cThirteen⁻¹ * (source.definition71Rho : ℝ) -
        constants.cStar * (rootCard source : ℝ) ≤
      (upsilon d / 2) * (goodCount input.toQualifiedSourceInput out.word leaf : ℝ) +
        ((d : ℝ) - 1) * ((rootCard source : ℝ) - (badCount out.word leaf : ℝ))
    linarith

/-! ## The small-root range -/

/-- Past the part (a) range, the candidate is in the small-root range:
`C*·C13·|H| < ρ` and `C12 ≤ C*·C13` give `|H| < C12⁻¹ρ`. -/
theorem smallRoot_of_errorRange {cTwelve cThirteen cStar rho H : ℝ} (h12 : 0 < cTwelve)
    (relation : cTwelve ≤ cStar * cThirteen) (hH : 0 ≤ H) (large : cStar * cThirteen * H < rho) :
    H < cTwelve⁻¹ * rho := by
  have step : cTwelve * H < rho := lt_of_le_of_lt (mul_le_mul_of_nonneg_right relation hH) large
  calc
    H = cTwelve⁻¹ * (cTwelve * H) := by rw [← mul_assoc, inv_mul_cancel₀ h12.ne', one_mul]
    _ < cTwelve⁻¹ * rho := mul_lt_mul_of_pos_left step (inv_pos.mpr h12)

/-! ## The assembly -/

/-- **The normalized-error I2 from the generic small-root target.** Under
`caseBase ≥ 2` and `C12 ≤ C*·C13`, part (a) covers `ρ ≤ C*·C13·|H|` and the
generic small-root target, weakened by the error loss, covers the rest. -/
theorem actualNormalizedErrorProducer_of_smallRoot (d L Gamma : ℕ)
    (constants : CombinationConstants) (hbase : 2 ≤ constants.caseBase)
    (relation : constants.cTwelve ≤ constants.cStar * constants.cThirteen) (epsilonZero : ℝ)
    (smallRoot : SmallRootProducer d L Gamma constants epsilonZero) :
    ActualNormalizedErrorProducer d L Gamma constants.toConstants epsilonZero := by
  intro parameters compatible sameL sameGamma epsilonSmall ell source member input aligned
  by_cases range : (source.definition71Rho : ℝ) ≤
      constants.cStar * constants.cThirteen * (rootCard source : ℝ)
  · exact errorFinale_normalizedOutput constants.toConstants hbase member range
      (one_le_abs_log_epsilon parameters) input
  · have smallRootRange : (rootCard source : ℝ) <
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) :=
      smallRoot_of_errorRange constants.cTwelve_pos relation (Nat.cast_nonneg _)
        (lt_of_not_ge range)
    obtain ⟨out⟩ := smallRoot parameters compatible sameL sameGamma epsilonSmall ell source
      (SmallRootClauses.of_normalizedError member) smallRootRange input.toQualifiedSourceInput
      aligned
    exact ⟨normalizedOutput_of_output input out⟩

/-- **The regular instance of the same target**: the generic small-root
target gives the regular family's part of GAIN's
`ActualSmallRootCombinationProducer`, through `SmallRootClauses.of_regular`. -/
theorem regularSmallRoot_of_smallRoot (d L Gamma : ℕ) (constants : CombinationConstants)
    (epsilonZero : ℝ) (smallRoot : SmallRootProducer d L Gamma constants epsilonZero) :
    ∀ parameters : Proposition325Parameters,
      parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
      parameters.epsilon < epsilonZero →
      ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
        QualifiedMember (parameters.fParameters ell) .regular source →
        (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
        ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
          ActualInputAligned parameters input → Nonempty (Output constants.toConstants input) :=
  fun parameters compatible sameL sameGamma epsilonSmall ell source member smallRootRange input
      aligned =>
    smallRoot parameters compatible sameL sameGamma epsilonSmall ell source
      (SmallRootClauses.of_regular member) smallRootRange input aligned

end

end Boltzmann.HardSphere.Proposition97ErrorFinale
