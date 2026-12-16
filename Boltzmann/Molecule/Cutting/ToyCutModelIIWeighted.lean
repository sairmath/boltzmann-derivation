module

public import Boltzmann.Molecule.Cutting.ToyCutModelIIActual
public import Boltzmann.Molecule.Cutting.ToyCutModelIIGoodOutputs
public import Boltzmann.Molecule.Cutting.ToyCutWeightedArithmetic

/-!
# The literal weighted gain of the supplied actual Model II execution

Locked source: Section 11.1 and equation (11.1), printed page 99;
Definition 11.15 and equation (11.8), page 114; Proposition 11.19 and
equation (11.9), page 116. The source's positive comparison ratio is the
existing rational parameter kappa. The explicit finite threshold below
spells out the stated large-rho implication; it is not a numeral printed
in the paper.

Both count predicates use the same supplied lower DOWN and upper 3COMPUP
runs, their action encodings, and the actual free/fixed outputs of one
original lower-layer cut. Goodness retains the original support through
the existing readers. The score keeps the exact coefficients upsilon/2
and -d, including the loss from the unique Four. No run, executor, or
carrier is redefined. The model's rho remains its displayed parameter;
this does not identify it with a different source rho or close 11.24.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The literal actual Model II score retains the finite loss from its
unique Four, with the original positive model ratio and rho parameter. -/
theorem toyCutModelII_actual_weighted_finite (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {kappa : ℚ}
    (hmodel : data.incidence.ToyModelII orientation U D rho kappa)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    let M := data.incidence
    let F := M.toyFreePiece D
    let L := data.toyCutOutput hdata D true
    let H := data.toyCutOutput hdata D false
    let hL := data.toyCutOutput_wellFormed hdata D true
    let hH := data.toyCutOutput_wellFormed hdata D false
    let lowerMap := data.toyCutInitialFreeStateMap hdata hmodel.1.cMolecule D
    let upperMap := data.toyCutModelIIUpperStateMap hdata hmodel.1
    ∀ {lowerFin : F.toyReverse.UpState}
      {lowerSteps : List (F.toyReverse.UpState × Finset F.Atom)}
      {lowerOps : List (RawIncidence.ToyMainAction F)}
      {upperFin : RawIncidence.ToyThreeCompState M}
      {upperSteps : List (RawIncidence.ToyThreeCompState M × Finset M.Atom)}
      {upperOps : List (RawIncidence.ToyMainAction M)}
      (_lowerRun : F.ToyDownRun F.toyReverse.initialUpState lowerSteps lowerFin)
      (_lowerPaired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) lowerSteps lowerOps)
      (_lowerEnd : lowerFin.remaining = ∅)
      (_upperRun : M.ToyThreeCompRun (M.toyThreeCompInitial U) upperSteps upperFin)
      (_upperPaired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) upperSteps upperOps)
      (_upperEnd : upperFin.up.remaining = ∅),
      let lowerActual := F.toyCutMainActions (M.toyFreePiece_isCMolecule hmodel.1.cMolecule D)
        Finset.univ L hL lowerMap lowerOps
      let upperActual := M.toyCutMainActions hmodel.1.cMolecule U H hH upperMap upperOps
      let lowerReaders := F.toyCutMainActionsReaders
        (M.toyFreePiece_isCMolecule hmodel.1.cMolecule D)
        Finset.univ L hL lowerMap lowerOps M d (data.toyCutOutputReader hdata D true d)
      let upperReaders := M.toyCutMainActionsReaders hmodel.1.cMolecule
        U H hH upperMap upperOps M d (data.toyCutOutputReader hdata D false d)
      let goodCount := ((lowerReaders.1 ++ upperReaders.1).filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length
      let fourCount := ((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length
      let score := (initialLinkUpsilon d / 2) * (goodCount : ℝ) - (d : ℝ) * (fourCount : ℝ)
      (initialLinkUpsilon d * (kappa : ℝ) / 20) * (rho : ℝ) - (d : ℝ) ≤ score := by
  dsimp only
  intro lowerFin lowerSteps lowerOps upperFin upperSteps upperOps
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd
  let M := data.incidence
  let F := M.toyFreePiece D
  let L := data.toyCutOutput hdata D true
  let H := data.toyCutOutput hdata D false
  let hL := data.toyCutOutput_wellFormed hdata D true
  let hH := data.toyCutOutput_wellFormed hdata D false
  let lowerMap := data.toyCutInitialFreeStateMap hdata hmodel.1.cMolecule D
  let upperMap := data.toyCutModelIIUpperStateMap hdata hmodel.1
  let lowerActual := F.toyCutMainActions (M.toyFreePiece_isCMolecule hmodel.1.cMolecule D)
    Finset.univ L hL lowerMap lowerOps
  let upperActual := M.toyCutMainActions hmodel.1.cMolecule U H hH upperMap upperOps
  let lowerReaders := F.toyCutMainActionsReaders
    (M.toyFreePiece_isCMolecule hmodel.1.cMolecule D)
    Finset.univ L hL lowerMap lowerOps M d (data.toyCutOutputReader hdata D true d)
  let upperReaders := M.toyCutMainActionsReaders hmodel.1.cMolecule
    U H hH upperMap upperOps M d (data.toyCutOutputReader hdata D false d)
  let goodCount := ((lowerReaders.1 ++ upperReaders.1).filter fun output => decide
    (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
      (output.2 '' support) Finset.univ Finset.univ)).length
  let fourCount := ((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
    (output.incidence.PieceIsFour Finset.univ Finset.univ)).length
  have actual := data.toyCutModelII_actual hdata hmodel
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd
  have good := data.toyCutModelII_actual_good_outputs hdata hmodel d epsilon support hgood
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd
  have hfour : fourCount = 1 := actual.2.1
  have hgoodRat : (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
      (goodCount : ℚ) := good.2.2
  have hgoodReal : (M.bondComponentNumber (M.toyX orientation U D) : ℝ) / 10 ≤
      (goodCount : ℝ) := by
    have scaledRat : (M.bondComponentNumber (M.toyX orientation U D) : ℚ) ≤
        10 * (goodCount : ℚ) := by linarith
    have scaledReal : (M.bondComponentNumber (M.toyX orientation U D) : ℝ) ≤
        10 * (goodCount : ℝ) := by exact_mod_cast scaledRat
    linarith
  have hrhoNat : rho ≤ (M.toyX orientation U D).card :=
    hmodel.1.crossingLowerBound.trans_eq
      (M.toy_cross_card_eq_X_card orientation U D hmodel.2.1)
  have hrho : (rho : ℝ) ≤ ((M.toyX orientation U D).card : ℝ) := by
    exact_mod_cast hrhoNat
  have hkappa : (0 : ℝ) < (kappa : ℝ) := by
    exact_mod_cast hmodel.2.2.2.1
  have hratio : (kappa : ℝ) * ((M.toyX orientation U D).card : ℝ) ≤
      (M.bondComponentNumber (M.toyX orientation U D) : ℝ) := by
    exact_mod_cast hmodel.2.2.2.2
  have hcount := (mul_le_mul_of_nonneg_left hrho hkappa.le).trans hratio
  have hu := initialLinkUpsilon_pos d
  have scaledCount := mul_le_mul_of_nonneg_left hgoodReal
    (div_nonneg hu.le (by norm_num : (0 : ℝ) ≤ 2))
  have scaledSource := mul_le_mul_of_nonneg_left hcount hu.le
  change (initialLinkUpsilon d * (kappa : ℝ) / 20) * (rho : ℝ) - (d : ℝ) ≤
    (initialLinkUpsilon d / 2) * (goodCount : ℝ) - (d : ℝ) * (fourCount : ℝ)
  rw [hfour, Nat.cast_one, mul_one]
  nlinarith [scaledCount, scaledSource]

/-- An explicit sufficient large-rho regime gives the positive coefficient
in (11.1) on those same actual outputs, without selecting another run. -/
theorem toyCutModelII_actual_weighted (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {kappa : ℚ}
    (hmodel : data.incidence.ToyModelII orientation U D rho kappa)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    let M := data.incidence
    let F := M.toyFreePiece D
    let L := data.toyCutOutput hdata D true
    let H := data.toyCutOutput hdata D false
    let hL := data.toyCutOutput_wellFormed hdata D true
    let hH := data.toyCutOutput_wellFormed hdata D false
    let lowerMap := data.toyCutInitialFreeStateMap hdata hmodel.1.cMolecule D
    let upperMap := data.toyCutModelIIUpperStateMap hdata hmodel.1
    ∀ {lowerFin : F.toyReverse.UpState}
      {lowerSteps : List (F.toyReverse.UpState × Finset F.Atom)}
      {lowerOps : List (RawIncidence.ToyMainAction F)}
      {upperFin : RawIncidence.ToyThreeCompState M}
      {upperSteps : List (RawIncidence.ToyThreeCompState M × Finset M.Atom)}
      {upperOps : List (RawIncidence.ToyMainAction M)}
      (_lowerRun : F.ToyDownRun F.toyReverse.initialUpState lowerSteps lowerFin)
      (_lowerPaired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) lowerSteps lowerOps)
      (_lowerEnd : lowerFin.remaining = ∅)
      (_upperRun : M.ToyThreeCompRun (M.toyThreeCompInitial U) upperSteps upperFin)
      (_upperPaired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) upperSteps upperOps)
      (_upperEnd : upperFin.up.remaining = ∅)
      (_hlarge : 40 * (d : ℝ) / (initialLinkUpsilon d * (kappa : ℝ)) ≤ (rho : ℝ)),
      let lowerActual := F.toyCutMainActions (M.toyFreePiece_isCMolecule hmodel.1.cMolecule D)
        Finset.univ L hL lowerMap lowerOps
      let upperActual := M.toyCutMainActions hmodel.1.cMolecule U H hH upperMap upperOps
      let lowerReaders := F.toyCutMainActionsReaders
        (M.toyFreePiece_isCMolecule hmodel.1.cMolecule D)
        Finset.univ L hL lowerMap lowerOps M d (data.toyCutOutputReader hdata D true d)
      let upperReaders := M.toyCutMainActionsReaders hmodel.1.cMolecule
        U H hH upperMap upperOps M d (data.toyCutOutputReader hdata D false d)
      let goodCount := ((lowerReaders.1 ++ upperReaders.1).filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length
      let fourCount := ((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length
      let score := (initialLinkUpsilon d / 2) * (goodCount : ℝ) - (d : ℝ) * (fourCount : ℝ)
      0 < initialLinkUpsilon d * (kappa : ℝ) / 40 ∧
        (initialLinkUpsilon d * (kappa : ℝ) / 40) * (rho : ℝ) ≤ score ∧
        (initialLinkUpsilon d * (kappa : ℝ) / 40) * (rho : ℝ) ≤
          (initialLinkUpsilon d / 2) *
            (((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
              (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℝ) -
            (d : ℝ) * (fourCount : ℝ) := by
  dsimp only
  intro lowerFin lowerSteps lowerOps upperFin upperSteps upperOps
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd hlarge
  have finite := data.toyCutModelII_actual_weighted_finite hdata hmodel d epsilon support hgood
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd
  have hkappa : (0 : ℝ) < (kappa : ℝ) := by
    exact_mod_cast hmodel.2.2.2.1
  have hproduct := mul_pos (initialLinkUpsilon_pos d) hkappa
  have hcoefficient : 0 < initialLinkUpsilon d * (kappa : ℝ) / 20 :=
    div_pos hproduct (by norm_num)
  have coefficientHalf : (initialLinkUpsilon d * (kappa : ℝ) / 20) / 2 =
      initialLinkUpsilon d * (kappa : ℝ) / 40 := by ring
  have threshold : 2 * (d : ℝ) / (initialLinkUpsilon d * (kappa : ℝ) / 20) =
      40 * (d : ℝ) / (initialLinkUpsilon d * (kappa : ℝ)) := by
    field_simp
    ring
  have bound := toy_weighted_gain_of_threshold hcoefficient finite
    (threshold.symm ▸ hlarge)
  rw [coefficientHalf] at bound
  refine ⟨bound.1, bound.2, ?_⟩
  have actual := data.toyCutModelII_actual hdata hmodel
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd
  have good := data.toyCutModelII_actual_good_outputs hdata hmodel d epsilon support hgood
    lowerRun lowerPaired lowerEnd upperRun upperPaired upperEnd
  have countsEq := good.2.1.trans actual.2.2.1.symm
  rw [← countsEq]
  exact bound.2

end
end Boltzmann.Molecule.MoleculeData
