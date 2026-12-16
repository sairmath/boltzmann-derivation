module

public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Choose the actual half-NONE combination constants before epsilon

Once the genuine layer-selection constants and their source scale are fixed,
choose the original E threshold constant, weighted gain constant and combined
logarithmic case coefficient. The sparse threshold remains local to the half.
The fixed case base pays one original E split and one sparse continuation.
These choices also retain the existing large-root numerical gain requirement.
This numerical choice does not assert a selector or an operation-word producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The source scale and layer-selection constants precede epsilon. The
original E constant can grow independently of C5, and the final gain constant
can then pay both the half-NONE estimate and the existing large-root bound. -/
theorem half_none_combination_constants_of_selection_constants
    (d L : ℕ) (K : LayerSelectionConstants) (cEight : ℝ) :
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    ∃ constants : CombinationConstants,
      constants.caseBase = (268435456 : ℝ) ∧
      9 * K.cTwelve ≤ constants.cTwelve ∧
      1440 * cEight ≤ constants.cTwelve ∧
      5760 * cEight ≤ upsilon d * constants.cThirteen ∧
      9 / upsilon d ≤ constants.cThirteen ∧
      34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen ∧
      2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤
        constants.cStar := by
  intro B
  let twelve : ℝ := max 1 (max (9 * K.cTwelve) (1440 * cEight))
  have twelveOne : 1 ≤ twelve := le_max_left _ _
  have twelvePositive : 0 < twelve := zero_lt_one.trans_le twelveOne
  have rootPayment : 9 * K.cTwelve ≤ twelve :=
    (le_max_left _ _).trans (le_max_right _ _)
  have residualPayment : 1440 * cEight ≤ twelve :=
    (le_max_right _ _).trans (le_max_right _ _)
  let thirteen : ℝ := max 1 (max (5760 * cEight / upsilon d)
    (max (9 / upsilon d) (34 * (3 : ℝ) ^ (d + 1) * twelve)))
  have thirteenOne : 1 ≤ thirteen := le_max_left _ _
  have thirteenPositive : 0 < thirteen := zero_lt_one.trans_le thirteenOne
  have halfGain : 5760 * cEight / upsilon d ≤ thirteen :=
    (le_max_left _ _).trans (le_max_right _ _)
  have directGain : 9 / upsilon d ≤ thirteen :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have largeRootGain : 34 * (3 : ℝ) ^ (d + 1) * twelve ≤ thirteen :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let star : ℝ := max 1
    (2 * ((B : ℝ) + 1) / twelve + (7 * (B : ℝ) + 1) / 160)
  let constants : CombinationConstants :=
    { caseBase := 268435456
      caseBase_one := by norm_num
      cStar := star
      cStar_one := le_max_left _ _
      cThirteen := thirteen
      cThirteen_pos := thirteenPositive
      cTwelve := twelve
      cTwelve_pos := twelvePositive }
  refine ⟨constants, rfl, rootPayment, residualPayment, ?_, directGain,
    largeRootGain, le_max_right _ _⟩
  have paid := (div_le_iff₀ (upsilon_pos d)).mp halfGain
  simpa only [mul_comm] using paid

end Boltzmann.HardSphere.Proposition97Qualified
