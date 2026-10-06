module

public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Boltzmann.Estimates.Prop1213OriginalRhoReduction

/-!
# The rho bridge and Reduction 1's layer-selection inputs on the small-root branch

Locked arXiv:2408.07818v3, Section 12.2 (printed p. 132), Reduction 1
(p. 135) and Definition 12.12 (p. 142). Definition 12.12 assumes, "as in
Reduction 1", that `|H| ≤ (C12*)⁻¹ ρ` and that the total number of cyclic
clusters satisfies `R ≤ (C10*)⁻¹ ρ`; the opposite case `R ≥ (C10*)⁻¹ ρ` is
Proposition 12.11 (p. 140).

The P9.7 small-root hypothesis bounds the root count by the corrected
Definition 7.1 `ρ` (`InitialGainMolecule.definition71Rho`), whose `|H₀|` counts
the isolated initial gains. The corrected Section 12.12-12.17 pieces read the
linked-only `ρ` of the underlying molecule (`q1213OriginalReduction`). On the
non-gain-dominant branch `#(gain ends) < 8 ρ_link` the corrected `ρ` is below
`9 ρ_link`, so a layer-selection constant with `9 · C12 ≤ C12*` turns the
small-root hypothesis into the root clause of `q1213OriginalReduction`.

* `definition71Rho_lt_nine_mul`: the rho bridge on that branch;
* `rootLines_card_le_of_smallRoot`: the root clause of Definition 12.12;
* `q1213OriginalReduction_or_manyRecollisions`: on the small-root,
  non-gain-dominant branch, either the whole `q1213OriginalReduction` holds,
  or `R > (C10*)⁻¹ ρ_link`, which is the Proposition 12.11 branch.

## Nonclaims

No selector, operation word, gain or Proposition 12.11 producer is asserted.
The recollision clause is not derived from the small-root hypothesis: it is the
condition of one branch of a genuine dichotomy, the other branch being
returned explicitly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97C12

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The non-gain-dominant branch forces a positive linked-only rho. -/
theorem linkedRho_pos_of_gain_lt (source : InitialGainMolecule)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho) :
    0 < source.molecule.definition71Rho := by
  omega

/-- **The rho bridge**: on the non-gain-dominant branch the corrected
Definition 7.1 rho is below nine times the linked-only rho. -/
theorem definition71Rho_lt_nine_mul (source : InitialGainMolecule)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho) :
    source.definition71Rho < 9 * source.molecule.definition71Rho := by
  rw [InitialGainMolecule.definition71Rho_eq]
  omega

/-- The root count of the P9.7 target is the number of root particle lines. -/
theorem rootCard_eq_rootLines_card (source : InitialGainMolecule) :
    Proposition97Blueprint.rootCard source = source.molecule.data.layers.rootLines.card := by
  unfold Proposition97Blueprint.rootCard
  rw [LayerData.linesCrossingAt_top_eq_rootLines]

/-- **The root clause of Definition 12.12**: small roots against the
corrected rho, on the non-gain-dominant branch, are small roots against the
linked-only rho for any layer-selection constants with `9 · C12 ≤ C12*`. -/
theorem rootLines_card_le_of_smallRoot (source : InitialGainMolecule)
    (cTwelve : ℝ) (K : LayerSelectionConstants) (pay : 9 * K.cTwelve ≤ cTwelve)
    (smallRoot : (Proposition97Blueprint.rootCard source : ℝ) <
      cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho) :
    (source.molecule.data.layers.rootLines.card : ℝ) ≤
      K.cTwelve⁻¹ * (source.molecule.definition71Rho : ℝ) := by
  have kOne : (1 : ℝ) ≤ K.cTwelve := K.one_le_cTwelve
  have kPositive : (0 : ℝ) < K.cTwelve := zero_lt_one.trans_le kOne
  have twelvePositive : (0 : ℝ) < cTwelve := by linarith
  have bridge : (source.definition71Rho : ℝ) ≤ 9 * (source.molecule.definition71Rho : ℝ) := by
    exact_mod_cast (definition71Rho_lt_nine_mul source gainSmall).le
  have linkedNonnegative : (0 : ℝ) ≤ (source.molecule.definition71Rho : ℝ) := by positivity
  have ratio : cTwelve⁻¹ * 9 ≤ K.cTwelve⁻¹ := by
    rw [← div_eq_inv_mul, inv_eq_one_div, div_le_div_iff₀ twelvePositive kPositive]
    linarith
  rw [← rootCard_eq_rootLines_card]
  calc (Proposition97Blueprint.rootCard source : ℝ)
      ≤ cTwelve⁻¹ * (source.definition71Rho : ℝ) := smallRoot.le
    _ ≤ cTwelve⁻¹ * (9 * (source.molecule.definition71Rho : ℝ)) :=
        mul_le_mul_of_nonneg_left bridge (inv_nonneg.mpr twelvePositive.le)
    _ = (cTwelve⁻¹ * 9) * (source.molecule.definition71Rho : ℝ) := by ring
    _ ≤ K.cTwelve⁻¹ * (source.molecule.definition71Rho : ℝ) :=
        mul_le_mul_of_nonneg_right ratio linkedNonnegative

/-- **Reduction 1's layer-selection inputs on the small-root branch.** On the
small-root, non-gain-dominant branch, either Definition 12.12's two inputs
`q1213OriginalReduction` hold, or the total recollision number exceeds
`(C10*)⁻¹ ρ_link`, the branch of Proposition 12.11. -/
theorem q1213OriginalReduction_or_manyRecollisions (source : InitialGainMolecule)
    (cTwelve : ℝ) (K : LayerSelectionConstants) (pay : 9 * K.cTwelve ≤ cTwelve)
    (smallRoot : (Proposition97Blueprint.rootCard source : ℝ) <
      cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho) :
    q1213OriginalReduction source.molecule K ∨
      K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) <
        (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ) := by
  by_cases few : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
      K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)
  · exact Or.inl ⟨rootLines_card_le_of_smallRoot source cTwelve K pay smallRoot gainSmall, few⟩
  · exact Or.inr (lt_of_not_ge few)

end Boltzmann.HardSphere.Proposition97C12
