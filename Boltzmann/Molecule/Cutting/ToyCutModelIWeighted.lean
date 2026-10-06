module

public import Boltzmann.Molecule.Cutting.ToyCutModelIActual
public import Boltzmann.Molecule.Cutting.ToyCutModelIGoodness
public import Boltzmann.Molecule.Cutting.ToyCutWeightedArithmetic
public import Boltzmann.Molecule.Cutting.ToyCutGoodShapeCount

/-!
# The literal weighted gain of the same actual Model I run

Locked source: printed pages 99 and 104, equations (11.1) and (11.2).
The finite inequality retains the original minus-one and unique-Four terms.
A separate explicit large-rho condition gives a positive linear coefficient.
Both actual counts use the supplied run and its literal original-source readers;
no new execution or identification of rho with Definition 7.1 is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- The full finite weighted bound for the supplied complete Model I run,
with the literal good-output and Four counts of that same actual execution. -/
theorem toyCutModelI_actual_weighted_finite (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ}
    (hmodel : data.incidence.ToyModelI orientation U D rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun .modelI U D
      (data.incidence.toyX orientation U D) data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    let actual := data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    let decorated := data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
      data.incidence d id
    initialLinkUpsilon d * (rho : ℝ) / 10 - initialLinkUpsilon d / 10 - (d : ℝ) ≤
      (initialLinkUpsilon d / 2) *
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  have outputs := data.toyCutModelI_actual_outputs hdata
    hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts hmodel run hfin
  have good := data.toyCutModelI_actual_good_outputs hdata
    hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts hmodel
    d epsilon support hgood run hfin
  have hcross : data.incidence.ToyAtMostOneCross orientation U D :=
    fun n hn => le_of_eq (hmodel.2 n hn)
  have hrho : rho ≤ U.card := by
    have h := hmodel.1.crossingLowerBound
    rw [data.incidence.toy_cross_card_eq_X_card orientation U D hcross, hmodel.toyX_eq] at h
    exact h
  have hrhoReal : (rho : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hrho
  have hu : 0 < initialLinkUpsilon d := initialLinkUpsilon_pos d
  dsimp only
  rw [outputs.2.1]
  simp only [Nat.cast_one, mul_one]
  have goodReal : ((U.card : ℝ) - 1) / 5 ≤
      (((data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
        data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
        data.incidence d id).1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) := by
    exact_mod_cast good.2
  have hgoodWeight := mul_le_mul_of_nonneg_left goodReal (by positivity :
    0 ≤ initialLinkUpsilon d / 2)
  have hrhoWeight := mul_le_mul_of_nonneg_left hrhoReal hu.le
  nlinarith

/-- One explicit finite version of the large-rho comparison after (11.2).
The original weighted coefficients are unchanged and the resulting coefficient
is proved positive. -/
theorem toyCutModelI_actual_weighted (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ}
    (hmodel : data.incidence.ToyModelI orientation U D rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun .modelI U D
      (data.incidence.toyX orientation U D) data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅)
    (hlarge : 2 + 20 * (d : ℝ) / initialLinkUpsilon d ≤ (rho : ℝ)) :
    let actual := data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    let decorated := data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
      data.incidence d id
    0 < initialLinkUpsilon d / 20 ∧
      (initialLinkUpsilon d / 20) * (rho : ℝ) ≤
      (initialLinkUpsilon d / 2) *
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) ∧
      (initialLinkUpsilon d / 20) * (rho : ℝ) ≤
      (initialLinkUpsilon d / 2) *
        ((actual.outputs.filter fun output => decide
          (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  have finite := data.toyCutModelI_actual_weighted_finite hdata hmodel
    d epsilon support hgood run hfin
  have hu : 0 < initialLinkUpsilon d := initialLinkUpsilon_pos d
  have threshold : 2 * (initialLinkUpsilon d / 10 + (d : ℝ)) /
      (initialLinkUpsilon d / 10) ≤ (rho : ℝ) := by
    have heq : 2 * (initialLinkUpsilon d / 10 + (d : ℝ)) /
        (initialLinkUpsilon d / 10) =
        2 + 20 * (d : ℝ) / initialLinkUpsilon d := by
      field_simp
      ring
    rw [heq]
    exact hlarge
  have bound := toy_weighted_gain_of_threshold
    (coefficient := initialLinkUpsilon d / 10)
    (loss := initialLinkUpsilon d / 10 + (d : ℝ))
    (rho := (rho : ℝ)) (by positivity) (by
      dsimp only at finite
      convert finite using 1
      ring) threshold
  have half : (initialLinkUpsilon d / 10) / 2 = initialLinkUpsilon d / 20 := by ring
  rw [half] at bound

  have good := data.toyCutModelI_actual_good_outputs hdata
    hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts hmodel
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
