module

public import Boltzmann.Molecule.Cutting.ToyCutModelIISource
public import Boltzmann.Molecule.Cutting.ToyCutModelIIWeighted

/-!
# Weighted Model II at the original Definition 7.1 rho

Locked source: Section 11 setup and equation (11.1), printed page 99,
Definition 11.15 and equation (11.8), page 114, and Proposition 11.19,
page 116. The model premise is explicitly instantiated at the original
source's `definition71Rho`. Exact F, empty canonical H0, the positive
model ratio, original-support goodness, and the displayed large-rho
threshold remain explicit premises.

The existing source endpoint is unpacked once. Its same five witnesses,
actual outputs, original-source readers, and terminal statements remain
unchanged; the weighted theorem is applied to those exact supplied runs
and action encodings. No new executor or carrier identification is used.
The numerical threshold is sufficient for the large-rho implication and
is not a numeral stated in the paper. This does not close Proposition
11.24 or derive model or goodness assumptions from exact F.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

attribute [local instance] Classical.propDecidable

/-- The complete original-source Model II endpoint, on its Definition 7.1
rho, with positive literal weighted gain on the same actual outputs. -/
theorem toyCutModelII_exists_weighted (source : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters source)
    (hH0 : initialLinkLabelSet source = ∅)
    {orientation : source.data.incidence.BondOrientationWellFormed}
    {U D : Finset source.data.incidence.Atom} {kappa : ℚ}
    (hmodel : source.data.incidence.ToyModelII orientation U D source.definition71Rho kappa)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.data.incidence))
    (hgood : source.data.incidence.ToyAllThirtyThreeGood source.data.layers d epsilon support)
    (hlarge : 40 * (d : ℝ) / (initialLinkUpsilon d * (kappa : ℝ)) ≤
      (source.definition71Rho : ℝ)) :
    let data := source.data
    let hdata := source.wellFormed
    let M := data.incidence
    let F := M.toyFreePiece D
    let L := data.toyCutOutput hdata D true
    let H := data.toyCutOutput hdata D false
    let lWF := data.toyCutOutput_wellFormed hdata D true
    let hWF := data.toyCutOutput_wellFormed hdata D false
    let fC := M.toyFreePiece_isCMolecule hmodel.1.cMolecule D
    let lMap := data.toyCutInitialFreeStateMap hdata hmodel.1.cMolecule D
    let hMap := data.toyCutModelIIUpperStateMap hdata hmodel.1
    ∃ lower lowerFin upper lowerOps upperOps,
      F.ToyDownRun F.toyReverse.initialUpState lower lowerFin ∧
      lowerFin.remaining = ∅ ∧
      M.ToyThreeCompRun (M.toyThreeCompInitial U) upper (M.toyThreeCompInitial ∅) ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) lower lowerOps ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) upper upperOps ∧
      let lowerActual := F.toyCutMainActions fC Finset.univ L lWF lMap lowerOps
      let upperActual := M.toyCutMainActions hmodel.1.cMolecule U H hWF hMap upperOps
      let lowerReaders := F.toyCutMainActionsReaders fC Finset.univ L lWF lMap lowerOps
        M d (data.toyCutOutputReader hdata D true d)
      let upperReaders := M.toyCutMainActionsReaders hmodel.1.cMolecule U H hWF hMap upperOps
        M d (data.toyCutOutputReader hdata D false d)
      (lowerReaders.1 ++ upperReaders.1).map Sigma.fst =
        lowerActual.outputs ++ upperActual.outputs ∧
      (∀ output ∈ lowerActual.outputs ++ upperActual.outputs,
        output.WellFormed ∧ output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        Nat.card output.incidence.MoleculeComponent = 1 ∧
        output.incidence.emptyEndEdges = ∅ ∧ output.incidence.linkCount = 0) ∧
      ((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length = 1 ∧
      (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
        (((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
          (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℚ) ∧
      (∀ output ∈ lowerReaders.1 ++ upperReaders.1,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      ((lowerReaders.1 ++ upperReaders.1).filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length =
        M.toyUpCount M.PieceIsThirtyThree (upper.map fun e => (e.1.up, e.2)) ∧
      (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤
        (((lowerReaders.1 ++ upperReaders.1).filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) ∧
      IsEmpty lowerActual.remainder.incidence.MoleculeComponent ∧
      IsEmpty upperActual.remainder.incidence.MoleculeComponent ∧
      Nat.card lowerActual.remainder.incidence.MoleculeComponent = 0 ∧
      Nat.card upperActual.remainder.incidence.MoleculeComponent = 0 ∧
      lowerActual.remainder.incidence.emptyEndEdges = ∅ ∧
      upperActual.remainder.incidence.emptyEndEdges = ∅ ∧
      lowerActual.remainder.incidence.linkCount = 0 ∧
      upperActual.remainder.incidence.linkCount = 0 ∧
      0 < initialLinkUpsilon d * (kappa : ℝ) / 40 ∧
      (initialLinkUpsilon d * (kappa : ℝ) / 40) * (source.definition71Rho : ℝ) ≤
        (initialLinkUpsilon d / 2) *
          (((lowerReaders.1 ++ upperReaders.1).filter fun output => decide
            (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
              (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
          (d : ℝ) * (((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
            (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) ∧
      (initialLinkUpsilon d * (kappa : ℝ) / 40) * (source.definition71Rho : ℝ) ≤
        (initialLinkUpsilon d / 2) *
          (((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
            (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℝ) -
          (d : ℝ) * (((lowerActual.outputs ++ upperActual.outputs).filter fun output => decide
            (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  obtain ⟨lower, lowerFin, upper, lowerOps, upperOps,
    lowerRun, lowerDone, upperRun, lowerPaired, upperPaired, spec⟩ :=
    source.toyCutModelII_exists_complete_actual hF hH0 hmodel d epsilon support hgood
  have weighted := source.data.toyCutModelII_actual_weighted source.wellFormed
    hmodel d epsilon support hgood
    lowerRun lowerPaired lowerDone upperRun upperPaired rfl hlarge
  refine ⟨lower, lowerFin, upper, lowerOps, upperOps,
    lowerRun, lowerDone, upperRun, lowerPaired, upperPaired, ?_⟩
  obtain ⟨forget, outputs, four, thirtyThree, good, goodCount, goodGain,
    lowerTerminal, upperTerminal, lowerCard, upperCard, lowerEmpty, upperEmpty,
    lowerLinks, upperLinks⟩ := spec
  exact ⟨forget, outputs, four, thirtyThree, good, goodCount, goodGain,
    lowerTerminal, upperTerminal, lowerCard, upperCard, lowerEmpty, upperEmpty,
    lowerLinks, upperLinks, weighted.1, weighted.2.1, weighted.2.2⟩

end Boltzmann.Molecule.LabeledMolecule
