module

public import Boltzmann.Molecule.Cutting.ToyCutModelIIActual
public import Boltzmann.Molecule.Cutting.ToyCutModelIIGoodOutputs
public import Boltzmann.Molecule.Cutting.ToyCutThreeCompEncoding
public import Boltzmann.Molecule.Cutting.ToyCutDownEncoding
public import Boltzmann.Molecule.Cutting.ToyCutExecutionC
public import Boltzmann.Molecule.Cutting.ToyCutMainEmptyLinks
public import Boltzmann.Molecule.Cutting.ToyCutWholeComponent
public import Boltzmann.Molecule.Cutting.ToyCutEmptyRemainder

/-!
# The complete Model II operation on the two actual saved branches

Locked source: Proposition 11.19, printed page 116. Cut the whole lower
layer as free once, execute its original DOWN run, then execute the original
3COMPUP run on the saved fixed upper output of that same initial cut.
The lower terminal remainder never becomes the upper input. Every actual
molecule and reader is produced by the existing executor and state maps.

The original model, uniform goodness and no-empty input conditions remain
explicit. Actual component emptiness uses both zero atoms and no empty edges.
This result does not close Proposition 10.4 or the original 11.24 bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- Choose the two legal raw traces once and realize those same traces on
the actual free lower and saved fixed upper molecules. The resulting ordered
list has one Four and at least the original `#comp(X)/10` good ThirtyThree
outputs, and both actual terminal remainders have no complete component. -/
theorem toyCutModelII_exists_complete_actual (data : MoleculeData)
    (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : data.incidence.ToyModelII orientation U D rho c)
    (hempty : data.incidence.emptyEndEdges = ∅)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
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
        output.incidence.emptyEndEdges = ∅) ∧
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
      upperActual.remainder.incidence.emptyEndEdges = ∅ := by
  let M := data.incidence
  let F := M.toyFreePiece D
  let L := data.toyCutOutput hdata D true
  let H := data.toyCutOutput hdata D false
  let lWF := data.toyCutOutput_wellFormed hdata D true
  let hWF := data.toyCutOutput_wellFormed hdata D false
  let fC := M.toyFreePiece_isCMolecule hmodel.1.cMolecule D
  let lMap := data.toyCutInitialFreeStateMap hdata hmodel.1.cMolecule D
  let hMap := data.toyCutModelIIUpperStateMap hdata hmodel.1
  obtain ⟨lower, lowerFin, upper, lowerRun, lowerDone, upperRun, _, _, _, _⟩ :=
    M.toy_proposition1119 hdata.linePathWellFormed hdata.parentAcyclic
      hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts hmodel
  obtain ⟨lowerOps, lowerPaired, _, lowerFold⟩ :=
    RawIncidence.ToyDownRun.toyCut_exists_mainActions F lowerRun
  obtain ⟨upperOps, upperPaired, _, upperFold⟩ := upperRun.toyCut_exists_mainActions
  refine ⟨lower, lowerFin, upper, lowerOps, upperOps,
    lowerRun, lowerDone, upperRun, lowerPaired, upperPaired, ?_⟩
  let lowerActual := F.toyCutMainActions fC Finset.univ L lWF lMap lowerOps
  let upperActual := M.toyCutMainActions hmodel.1.cMolecule U H hWF hMap upperOps
  have lowerShapes := M.toyCutModelII_lower_actual hdata.linePathWellFormed
    hdata.parentAcyclic hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hmodel.1 lowerRun lowerPaired lowerDone L lWF lMap
  have upperShapes := M.toyCutModelII_upper_actual hdata.linePathWellFormed
    hdata.parentAcyclic hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hmodel upperRun upperPaired rfl H hWF hMap
  have lowerC := F.toyCutMainActions_isCMolecule fC Finset.univ L lWF lMap lowerOps
  have upperC := M.toyCutMainActions_isCMolecule hmodel.1.cMolecule U H hWF hMap upperOps
  have lowerEmpty := F.toyCutMainActions_emptyEndEdges fC Finset.univ L lWF lMap lowerOps
    (data.toyCutOutput_emptyEndEdges hdata D true hempty)
  have upperEmpty := M.toyCutMainActions_emptyEndEdges hmodel.1.cMolecule U H hWF hMap upperOps
    (data.toyCutOutput_emptyEndEdges hdata D false hempty)
  have lowerAtoms : lowerActual.remainder.incidence.atomCount = 0 :=
    (F.toyCutMainResult_atomCount _ lowerActual).trans (by
      change (lowerOps.foldl (fun remaining op => remaining \ op.atoms)
        F.toyReverse.initialUpState.remaining).card = 0
      rw [lowerFold, lowerDone, Finset.card_empty])
  have upperAtoms : upperActual.remainder.incidence.atomCount = 0 :=
    (M.toyCutMainResult_atomCount _ upperActual).trans (by
      change (upperOps.foldl (fun remaining op => remaining \ op.atoms)
        (M.toyThreeCompInitial U).up.remaining).card = 0
      rw [upperFold]
      rfl)
  have lowerTerminal := lowerActual.remainder.toy_emptyRemainder_moleculeComponent_isEmpty
    lowerActual.remainderWellFormed lowerAtoms lowerEmpty.2
  have upperTerminal := upperActual.remainder.toy_emptyRemainder_moleculeComponent_isEmpty
    upperActual.remainderWellFormed upperAtoms upperEmpty.2
  have lowerCard := lowerActual.remainder.toy_emptyRemainder_moleculeComponent_card
    lowerActual.remainderWellFormed lowerAtoms lowerEmpty.2
  have upperCard := upperActual.remainder.toy_emptyRemainder_moleculeComponent_card
    upperActual.remainderWellFormed upperAtoms upperEmpty.2
  have lowerForget := congrArg Prod.fst (F.toyCutMainActionsReaders_forget fC Finset.univ
    L lWF lMap lowerOps M d (data.toyCutOutputReader hdata D true d))
  have upperForget := congrArg Prod.fst (M.toyCutMainActionsReaders_forget hmodel.1.cMolecule U
    H hWF hMap upperOps M d (data.toyCutOutputReader hdata D false d))
  have good := data.toyCutModelII_actual_good_outputs hdata hmodel d epsilon support hgood
    lowerRun lowerPaired lowerDone upperRun upperPaired rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, good.1, good.2.1, good.2.2,
    lowerTerminal, upperTerminal, lowerCard, upperCard, lowerEmpty.2, upperEmpty.2⟩
  · rw [List.map_append]
    exact congrArg₂ List.append lowerForget upperForget
  · intro output member
    rcases List.mem_append.mp member with hl | hu
    · have hs := lowerShapes.1 output hl
      exact ⟨hs.1, hs.2.1, output.toy_wholeElementary_moleculeComponent_card hs.1
        (lowerC.1 output hl) (lowerEmpty.1 output hl) hs.2.1, lowerEmpty.1 output hl⟩
    · have hs := upperShapes.1 output hu
      exact ⟨hs.1, hs.2, output.toy_wholeElementary_moleculeComponent_card hs.1
        (upperC.1 output hu) (upperEmpty.1 output hu) hs.2, upperEmpty.1 output hu⟩
  · rw [List.filter_append, List.length_append, lowerShapes.2.1, upperShapes.2.1]
  · rw [List.filter_append, List.length_append, lowerShapes.2.2, Nat.zero_add]
    exact upperShapes.2.2.2

end Boltzmann.Molecule.MoleculeData
