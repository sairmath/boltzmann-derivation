module

public import Boltzmann.Molecule.Cutting.ToyCutTwoConnActual
public import Boltzmann.Molecule.Cutting.ToyCutTwoConnGoodOutputs
public import Boltzmann.Molecule.Cutting.ToyCrossCapacity
public import Boltzmann.Molecule.Cutting.ToyCutWeightedArithmetic

/-!
# The literal weighted gain of the supplied actual Model III run

Locked source: equation (11.1), printed page 99, and Proposition 11.22,
printed pages 119--120. The existing actual endpoints count Four outputs
and good ThirtyThree outputs of the same supplied two-connection run and
its positional action encoding. Goodness uses the literal reader image of
the original support. No trace, molecule, or reader is replaced.

The original two-port cross-bond capacity gives rho at most twice |X|.
Keeping this factor two yields the finite coefficient upsilon*kappa/8,
with the unique Four's full dimension loss retained. The large-rho
corollary states an explicit sufficient threshold for the paper's
asymptotic comparison. It makes no assertion about Proposition 11.24.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- The actual Model III score on the supplied complete run, before any
large-rho simplification. The unique Four contributes the full loss `d`. -/
theorem toyCutModelIII_actual_weighted_finite (data : MoleculeData)
    (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {kappa : ℚ}
    (hmodel : data.incidence.ToyModelIII orientation U D rho kappa) (hrho : 0 < rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.ToyTwoConnState data.incidence}
    {steps : List (RawIncidence.ToyTwoConnState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyTwoConnRun U D data.incidence.toyTwoConnInitial steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hfin : fin.up.remaining = ∅) :
    let actual := data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap ops
    let decorated := data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap ops data.incidence d id
    initialLinkUpsilon d * (kappa : ℝ) / 8 * (rho : ℝ) - (d : ℝ) ≤
      (initialLinkUpsilon d / 2) *
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  let M := data.incidence
  let actual := M.toyCutMainActions hmodel.1.cMolecule Finset.univ
    data hdata M.toyCutInitialStateMap ops
  let decorated := M.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
    data hdata M.toyCutInitialStateMap ops M d id
  let G := (decorated.1.filter fun output => decide
    (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
      (output.2 '' support) Finset.univ Finset.univ)).length
  let F := (actual.outputs.filter fun output => decide
    (output.incidence.PieceIsFour Finset.univ Finset.univ)).length
  have counts := data.toyCutTwoConn_actual_outputs hdata hmodel.1 run paired
  have quantitative := data.toyCutTwoConn_actual_proposition1122
    hdata hmodel hrho run paired hfin
  have good := data.toyCutTwoConn_actual_good_outputs hdata hmodel.1.cMolecule
    hmodel.1.cover d epsilon support hgood run paired
  have hfour : F = 1 := quantitative.1
  have goodCount : G = M.toyUpCount M.PieceIsThirtyThree
      (steps.map fun entry => (entry.1.up, entry.2)) := good.2
  have gain : (kappa / 2) * (M.toyX orientation U D).card ≤ (G : ℚ) := by
    rw [goodCount, ← counts.2.2]
    exact quantitative.2.2
  have gainReal : ((kappa : ℝ) / 2) * ((M.toyX orientation U D).card : ℝ) ≤
      (G : ℝ) := by exact_mod_cast gain
  have capacity : rho ≤ 2 * (M.toyX orientation U D).card :=
    hmodel.1.crossingLowerBound.trans
      (M.toy_cross_card_le_twice_X_card orientation hdata.atomsHaveTwoBottomPorts U D)
  have capacityReal : (rho : ℝ) ≤ 2 * ((M.toyX orientation U D).card : ℝ) := by
    exact_mod_cast capacity
  have kappaPos : 0 < (kappa : ℝ) := by exact_mod_cast hmodel.2.1
  have goodRho : ((kappa : ℝ) / 4) * (rho : ℝ) ≤ (G : ℝ) := by
    calc
      _ ≤ ((kappa : ℝ) / 4) * (2 * ((M.toyX orientation U D).card : ℝ)) :=
        mul_le_mul_of_nonneg_left capacityReal (by positivity)
      _ = ((kappa : ℝ) / 2) * ((M.toyX orientation U D).card : ℝ) := by ring
      _ ≤ (G : ℝ) := gainReal
  have weighted := mul_le_mul_of_nonneg_left goodRho
    (le_of_lt (div_pos (initialLinkUpsilon_pos d) (by norm_num : (0 : ℝ) < 2)))
  change initialLinkUpsilon d * (kappa : ℝ) / 8 * (rho : ℝ) - (d : ℝ) ≤
    (initialLinkUpsilon d / 2) * (G : ℝ) - (d : ℝ) * (F : ℝ)
  rw [hfour, Nat.cast_one, mul_one]
  calc
    _ = (initialLinkUpsilon d / 2) * (((kappa : ℝ) / 4) * (rho : ℝ)) - (d : ℝ) := by ring
    _ ≤ _ := sub_le_sub_right weighted _

/-- A sufficient finite large-rho condition gives the literal (11.1) score
with the positive coefficient `upsilon*kappa/16`. This threshold makes the
paper's asymptotic comparison explicit; it is not a threshold stated in the
paper. Both the good count and the actual ThirtyThree shape count are shown
on the unchanged run, action encoding, actual molecules and readers. -/
theorem toyCutModelIII_actual_weighted (data : MoleculeData)
    (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {kappa : ℚ}
    (hmodel : data.incidence.ToyModelIII orientation U D rho kappa) (hrho : 0 < rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support)
    {fin : RawIncidence.ToyTwoConnState data.incidence}
    {steps : List (RawIncidence.ToyTwoConnState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyTwoConnRun U D data.incidence.toyTwoConnInitial steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hfin : fin.up.remaining = ∅)
    (hlarge : 16 * (d : ℝ) / (initialLinkUpsilon d * (kappa : ℝ)) ≤ (rho : ℝ)) :
    let actual := data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap ops
    let decorated := data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
      data hdata data.incidence.toyCutInitialStateMap ops data.incidence d id
    0 < initialLinkUpsilon d * (kappa : ℝ) / 16 ∧
    (initialLinkUpsilon d * (kappa : ℝ) / 16) * (rho : ℝ) ≤
      (initialLinkUpsilon d / 2) *
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) ∧
    (initialLinkUpsilon d * (kappa : ℝ) / 16) * (rho : ℝ) ≤
      (initialLinkUpsilon d / 2) *
        ((actual.outputs.filter fun output => decide
          (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℝ) -
      (d : ℝ) * ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  have finite := data.toyCutModelIII_actual_weighted_finite
    hdata hmodel hrho d epsilon support hgood run paired hfin
  have kappaPos : 0 < (kappa : ℝ) := by exact_mod_cast hmodel.2.1
  have coefficientPos : 0 < initialLinkUpsilon d * (kappa : ℝ) / 8 :=
    div_pos (mul_pos (initialLinkUpsilon_pos d) kappaPos) (by norm_num)
  have threshold : 2 * (d : ℝ) / (initialLinkUpsilon d * (kappa : ℝ) / 8) ≤
      (rho : ℝ) := by
    convert hlarge using 1
    ring
  have result := toy_weighted_gain_of_threshold coefficientPos finite threshold
  have half : (initialLinkUpsilon d * (kappa : ℝ) / 8) / 2 =
      initialLinkUpsilon d * (kappa : ℝ) / 16 := by ring
  rw [half] at result
  have good := data.toyCutTwoConn_actual_good_outputs hdata hmodel.1.cMolecule
    hmodel.1.cover d epsilon support hgood run paired
  have counts := data.toyCutTwoConn_actual_outputs hdata hmodel.1 run paired
  have countEq := good.2.trans counts.2.2.symm
  dsimp only
  refine ⟨result.1, result.2, ?_⟩
  have shapeBound := result.2
  rw [countEq] at shapeBound
  exact shapeBound

end Boltzmann.Molecule.MoleculeData
