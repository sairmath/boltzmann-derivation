module

public import Boltzmann.Molecule.Cutting.ToyCutModelIPlusActual
public import Boltzmann.Molecule.Cutting.ToyCutModelIPlusGoodness
public import Boltzmann.Molecule.Cutting.ToyCutWeightedArithmetic
public import Boltzmann.Molecule.Cutting.ToyCutGoodShapeCount

/-!
# The literal weighted gain of the same actual Model I plus run

Locked source: printed pages 99 and 112, equations (11.1) and (11.6).
The finite inequality retains the original component penalty and minus-one.
Only the separate quantitative corollary requires a small component ratio
and large rho. The same supplied run, actual outputs and original support
are used throughout; no source-rho identification or new execution is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- The full finite weighted inequality with the original component-ratio
parameter. Nonnegative delta alone is not used to claim a positive gain. -/
theorem toyCutModelIPlus_actual_weighted_finite (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {delta : ℚ}
    (hmodel : data.incidence.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun .modelIPlus U D
      (data.incidence.toyX orientation U D) data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    let actual := data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    let decorated := data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
      data.incidence d id
    (initialLinkUpsilon d / 10 - ((d : ℝ) + initialLinkUpsilon d / 2) * (delta : ℝ)) *
        ((data.incidence.toyX orientation U D).card : ℝ) - initialLinkUpsilon d / 10 ≤
      (initialLinkUpsilon d / 2) *
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  have outputs := data.toyCutModelIPlus_actual_outputs hdata
    hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts hmodel hpos run hfin
  have good := data.toyCutModelIPlus_actual_good_outputs hdata
    hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts hmodel hpos
    d epsilon support hgood run hfin
  have hu : 0 < initialLinkUpsilon d := initialLinkUpsilon_pos d
  let X := data.incidence.toyX orientation U D
  let K := data.incidence.bondComponentNumber X
  have componentReal : (K : ℝ) ≤ (delta : ℝ) * (X.card : ℝ) := by
    exact_mod_cast hmodel.2.2.2
  have fourReal :
      (((data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ
        data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)).outputs.filter
          fun output => decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ)
        ≤ (K : ℝ) := by
    exact_mod_cast outputs.2.1
  have goodReal : ((X.card : ℝ) - 1) / 5 - (K : ℝ) ≤
      (((data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
        data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
        data.incidence d id).1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) := by
    exact_mod_cast good.2
  have hgoodWeight := mul_le_mul_of_nonneg_left goodReal (by positivity :
    0 ≤ initialLinkUpsilon d / 2)
  have hfourWeight := mul_le_mul_of_nonneg_left fourReal (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hcomponentWeight := mul_le_mul_of_nonneg_left componentReal (by positivity :
    0 ≤ (d : ℝ) + initialLinkUpsilon d / 2)
  dsimp only
  change (initialLinkUpsilon d / 10 - ((d : ℝ) + initialLinkUpsilon d / 2) * (delta : ℝ)) *
    (X.card : ℝ) - initialLinkUpsilon d / 10 ≤ _
  nlinarith

/-- Explicit small-ratio and large-rho hypotheses give (11.1) for the
same actual run, with a positive coefficient independent of its length. -/
theorem toyCutModelIPlus_actual_weighted (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {delta : ℚ}
    (hmodel : data.incidence.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun .modelIPlus U D
      (data.incidence.toyX orientation U D) data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅)
    (hdelta : (delta : ℝ) ≤ initialLinkUpsilon d / (20 * ((d : ℝ) + initialLinkUpsilon d / 2)))
    (hlarge : 4 ≤ rho) :
    let actual := data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    let decorated := data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
      data.incidence d id
    0 < initialLinkUpsilon d / 40 ∧
      (initialLinkUpsilon d / 40) * (rho : ℝ) ≤
      (initialLinkUpsilon d / 2) *
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) ∧
      (initialLinkUpsilon d / 40) * (rho : ℝ) ≤
      (initialLinkUpsilon d / 2) *
        ((actual.outputs.filter fun output => decide
          (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  have finite := data.toyCutModelIPlus_actual_weighted_finite hdata hmodel hpos
    d epsilon support hgood run hfin
  have hrho : rho ≤ (data.incidence.toyX orientation U D).card := by
    have h := hmodel.1.crossingLowerBound
    rw [data.incidence.toy_cross_card_eq_X_card orientation U D hmodel.2.1] at h
    exact h
  have bound := toy_weighted_gain_of_small_component_ratio (rho := (rho : ℝ))
    (initialLinkUpsilon_pos d)
    (Nat.cast_nonneg d) (by exact_mod_cast hlarge) (by exact_mod_cast hrho)
    hdelta finite

  have good := data.toyCutModelIPlus_actual_good_outputs hdata
    hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts hmodel hpos
    d epsilon support hgood run hfin
  have forget := congrArg Prod.fst (data.incidence.toyCutMainActionsReaders_forget
    hmodel.1.cMolecule Finset.univ data hdata data.incidence.toyCutInitialStateMap
    (steps.map Prod.snd) data.incidence d id)
  dsimp only at forget
  have counts := toyCutReadOutput_good_count_eq_shape_count forget good.1
  dsimp only
  refine ⟨bound.1, bound.2, ?_⟩
  rw [← counts]
  exact bound.2

end Boltzmann.Molecule.MoleculeData
