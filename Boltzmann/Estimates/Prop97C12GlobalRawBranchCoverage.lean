module

public import Boltzmann.Estimates.Prop97C12RhoReduction

/-!
# The numerical branch cover preceding the original Reduction 1 split

For the same original initial-gain molecule, split first at the corrected-rho
root threshold, then at the initial-gain threshold, then at the linked-rho
recollision threshold. The small-root, non-gain-dominant clauses use the
published corrected-to-linked rho bridge and the original layer-selection
inputs. This is the raw branch cover for the later common-constant assembly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97C12

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Every original source satisfies one of the four numerical branch
qualifications, with the same source and the same selection constants. -/
theorem actual_raw_original_branch_coverage (source : InitialGainMolecule)
    (constants : Proposition97Blueprint.CombinationConstants)
    (K : LayerSelectionConstants) (pay : 9 * K.cTwelve ≤ constants.cTwelve) :
    (constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤
      (Proposition97Blueprint.rootCard source : ℝ)) ∨
    (((Proposition97Blueprint.rootCard source : ℝ) <
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
      8 * source.molecule.definition71Rho ≤ source.gain.ends.card) ∨
    (((Proposition97Blueprint.rootCard source : ℝ) <
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
      source.gain.ends.card < 8 * source.molecule.definition71Rho ∧
      q1213OriginalReduction source.molecule K) ∨
    (((Proposition97Blueprint.rootCard source : ℝ) <
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) ∧
      source.gain.ends.card < 8 * source.molecule.definition71Rho ∧
      K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ) <
        (layerSelectionTotalRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation : ℝ)) := by
  by_cases large : constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤
      (Proposition97Blueprint.rootCard source : ℝ)
  · exact Or.inl large
  have small := lt_of_not_ge large
  by_cases dominant : 8 * source.molecule.definition71Rho ≤ source.gain.ends.card
  · exact Or.inr (Or.inl ⟨small, dominant⟩)
  have gainSmall := Nat.lt_of_not_ge dominant
  rcases q1213OriginalReduction_or_manyRecollisions source constants.cTwelve K pay small gainSmall with
    few | many
  · exact Or.inr (Or.inr (Or.inl ⟨small, gainSmall, few⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨small, gainSmall, many⟩))

end Boltzmann.HardSphere.Proposition97C12
