module

public import Boltzmann.Estimates.Prop97ErrorFinaleAssembly
public import Boltzmann.Estimates.Prop97ActualClauseGainDominantProducer

/-!
# The `F^err` finale needs only the non-gain-dominant small-root branch

Locked arXiv:2408.07818v3, Proposition 9.7 (printed p. 79) with the `F^err`
finale (printed p. 169: the case `ρ ≫ C*·#H` reruns Sections 11–13), the
estimate (9.51) (p. 79), and Definition 9.4 (p. 76) with the isolated initial
gains of the author-approved correction to Proposition 5.18.

GAIN's published `actual_clause_gain_dominant_small_root_producer` gives the
qualified `Output` for every source with `8·ρ ≤ #(gain ends)` (bare `ρ` of the
molecule), in the small-root range `#H < C12⁻¹·ρ`, for either family's input
chart, from three source clauses only: `NoTwoOvSegments`, Clause B and the
nonempty lifespans of all particle lines. All three are fields of the shared
package `SmallRootClauses`, which both the regular family and the normalized
`F^err` candidates satisfy. Splitting `SmallRootProducer` on gain dominance
therefore leaves only the complementary target:

* `ComplementarySmallRootProducer`: `SmallRootProducer` restricted to sources
  with `#(gain ends) < 8·ρ`;
* `smallRootProducer_of_complementary`: with `2 ≤ d` and GAIN's constant
  condition `9 / υ(d) ≤ C13`, a complementary producer at a positive threshold
  gives the whole `SmallRootProducer` at the minimum of that threshold and
  GAIN's;
* `actualNormalizedErrorProducer_of_complementary`: hence the normalized-error
  I2 `ActualNormalizedErrorProducer`, under `caseBase ≥ 2` and `C12 ≤ C*·C13`,
  exactly as in `actualNormalizedErrorProducer_of_smallRoot`.

The thresholds are fixed before every source and state; the dominance split is
a decidable case split on the source, not a premise.

## Nonclaims

`ComplementarySmallRootProducer` is GAIN's open branch and is not produced
here. No regular-family membership is assumed for `F^err` candidates, and no
constant condition is added beyond GAIN's own `9 / υ(d) ≤ C13`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97ErrorFinale

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Qualified

/-- **The complementary small-root target**: `SmallRootProducer` for the
sources whose gain ends number less than `8·ρ`. -/
def ComplementarySmallRootProducer (d L Gamma : ℕ) (constants : CombinationConstants)
    (epsilonZero : ℝ) : Prop :=
  ∀ parameters : Proposition325Parameters,
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon < epsilonZero →
    ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
      SmallRootClauses (parameters.fParameters ell) source →
      (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
      source.gain.ends.card < 8 * source.molecule.definition71Rho →
      ∀ input : QualifiedSourceInput source .regular d parameters.epsilon,
        ActualInputAligned parameters input → Nonempty (Output constants.toConstants input)

/-- **The small-root target from its complementary branch**: GAIN's
gain-dominant producer covers `8·ρ ≤ #(gain ends)`. -/
theorem smallRootProducer_of_complementary (d L Gamma : ℕ) (hd : 2 ≤ d)
    (constants : CombinationConstants) (thirteenBound : 9 / upsilon d ≤ constants.cThirteen)
    (epsilonZero : ℝ) (positive : 0 < epsilonZero)
    (complementary : ComplementarySmallRootProducer d L Gamma constants epsilonZero) :
    ∃ epsilonOne : ℝ, 0 < epsilonOne ∧ epsilonOne ≤ epsilonZero ∧
      SmallRootProducer d L Gamma constants epsilonOne := by
  obtain ⟨epsilonGain, gainPositive, _, dominant⟩ :=
    actual_clause_gain_dominant_small_root_producer d L Gamma hd constants thirteenBound
  refine ⟨min epsilonZero epsilonGain, lt_min positive gainPositive, min_le_left _ _, ?_⟩
  intro parameters compatible sameL sameGamma small ell source clauses smallRoot input aligned
  by_cases gainDominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card
  · exact dominant parameters compatible sameL sameGamma
      (lt_of_lt_of_le small (min_le_right _ _)) ell .regular source clauses.noTwo
      clauses.clauseB clauses.lifespans smallRoot gainDominant input aligned
  · exact complementary parameters compatible sameL sameGamma
      (lt_of_lt_of_le small (min_le_left _ _)) ell source clauses smallRoot
      (lt_of_not_ge gainDominant) input aligned

/-- **The normalized-error I2 from the complementary small-root branch.**
Part (a) covers `ρ ≤ C*·C13·#H`; GAIN's gain-dominant producer and the
complementary branch cover the small-root range. -/
theorem actualNormalizedErrorProducer_of_complementary (d L Gamma : ℕ) (hd : 2 ≤ d)
    (constants : CombinationConstants) (hbase : 2 ≤ constants.caseBase)
    (relation : constants.cTwelve ≤ constants.cStar * constants.cThirteen)
    (thirteenBound : 9 / upsilon d ≤ constants.cThirteen)
    (epsilonZero : ℝ) (positive : 0 < epsilonZero)
    (complementary : ComplementarySmallRootProducer d L Gamma constants epsilonZero) :
    ∃ epsilonOne : ℝ, 0 < epsilonOne ∧ epsilonOne ≤ epsilonZero ∧
      ActualNormalizedErrorProducer d L Gamma constants.toConstants epsilonOne := by
  obtain ⟨epsilonOne, onePositive, oneLe, smallRoot⟩ :=
    smallRootProducer_of_complementary d L Gamma hd constants thirteenBound epsilonZero positive
      complementary
  exact ⟨epsilonOne, onePositive, oneLe,
    actualNormalizedErrorProducer_of_smallRoot d L Gamma constants hbase relation epsilonOne
      smallRoot⟩

end Boltzmann.HardSphere.Proposition97ErrorFinale
