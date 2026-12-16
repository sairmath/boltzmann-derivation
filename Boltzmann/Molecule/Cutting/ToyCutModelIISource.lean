module

public import Boltzmann.Molecule.Cutting.ToyCutModelIIComplete
public import Boltzmann.Molecule.Cutting.ToyCutMainSource

/-!
# Exact original-source inputs for the same actual Model II branches

Locked source: Section 11 setup, printed page 99, and Proposition 11.19,
printed pages 116--119. The existing complete endpoint supplies the same
lower and saved-upper traces, outputs and original-source readers.
Exact F and empty canonical H0 discharge the existing input no-empty
premise. Empty H0 also gives zero input links; both actual branches retain
zero links. The original ToyModelII and support-wide goodness remain
explicit. No geometric or goodness condition is inferred merely from F.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

attribute [local instance] Classical.propDecidable

/-- Exact source data supplies the complete same-run Model II endpoint,
with no empty edges or links in emitted outputs and either terminal. -/
theorem toyCutModelII_exists_complete_actual (source : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters source)
    (hH0 : initialLinkLabelSet source = ∅)
    {orientation : source.data.incidence.BondOrientationWellFormed}
    {U D : Finset source.data.incidence.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : source.data.incidence.ToyModelII orientation U D rho c)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.data.incidence))
    (hgood : source.data.incidence.ToyAllThirtyThreeGood source.data.layers d epsilon support) :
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
      upperActual.remainder.incidence.linkCount = 0 := by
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
  have hempty := source.toy_emptyEndEdges_eq_empty_of_exactF hF hH0
  have hlinks := source.toy_linkCount_zero_of_empty_initialLinkLabelSet hH0
  obtain ⟨lower, lowerFin, upper, lowerOps, upperOps,
    lowerRun, lowerDone, upperRun, lowerPaired, upperPaired, spec⟩ :=
    data.toyCutModelII_exists_complete_actual hdata hmodel hempty
      d epsilon support hgood
  refine ⟨lower, lowerFin, upper, lowerOps, upperOps,
    lowerRun, lowerDone, upperRun, lowerPaired, upperPaired, ?_⟩
  obtain ⟨forget, outputProps, four, thirtyThree, good, goodCount, goodGain,
    lowerTerminal, upperTerminal, lowerCard, upperCard, lowerEmpty, upperEmpty⟩ := spec
  have lowerLinks := F.toyCutMainActions_linkCount fC Finset.univ L lWF lMap lowerOps
    (data.toyCutOutput_linkCount hdata D true hlinks)
  have upperLinks := M.toyCutMainActions_linkCount hmodel.1.cMolecule U H hWF hMap upperOps
    (data.toyCutOutput_linkCount hdata D false hlinks)
  dsimp only
  refine ⟨forget, ?_, four, thirtyThree, good, goodCount, goodGain,
    lowerTerminal, upperTerminal, lowerCard, upperCard, lowerEmpty, upperEmpty,
    lowerLinks.2, upperLinks.2⟩
  intro output member
  have props := outputProps output member
  refine ⟨props.1, props.2.1, props.2.2.1, props.2.2.2, ?_⟩
  rcases List.mem_append.mp member with hlower | hupper
  · exact lowerLinks.1 output hlower
  · exact upperLinks.1 output hupper

end Boltzmann.Molecule.LabeledMolecule
