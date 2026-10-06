module

public import Boltzmann.Molecule.Cutting.ToyCutTwoConnActual
public import Boltzmann.Molecule.Cutting.ToyCutTwoConnEncoding
public import Boltzmann.Molecule.Cutting.ToyCutTwoConnGoodOutputs
public import Boltzmann.Molecule.Cutting.ToyCutEmptyRemainder

/-!
# Model III on actual complete output molecules

Locked source: Definition 11.21 and Proposition 11.22, printed pages 119--120.
The numerical theorem follows a supplied complete run and its same encoding.
The existence theorem chooses a run once, then uses that run for the actual
molecules, original-direction readers, pointwise goodness and exact counts.

The source model retains NoTwo. Absence of input empty edges and the uniform
Section 11 goodness hypothesis remain explicit. Actual terminal component
emptiness uses both its proved zero atom count and propagated no-empty edges.
No theorem here proves Proposition 10.4 or the original Proposition 11.24 bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- One complete legal Model III run produces actual elementary molecules,
exactly one Four, and the original half-two-connections and model gains
for its good ThirtyThree outputs on the same original support. -/
theorem toyCutTwoConn_exists_complete_actual (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : data.incidence.ToyModelIII orientation U D rho c) (hrho : 0 < rho)
    (hempty : data.incidence.emptyEndEdges = ∅)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    ∃ steps fin ops,
      data.incidence.ToyTwoConnRun U D data.incidence.toyTwoConnInitial steps fin ∧
      fin.up.remaining = ∅ ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops ∧
      let actual := data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ data hdata
        data.incidence.toyCutInitialStateMap ops
      let decorated := data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ data hdata
        data.incidence.toyCutInitialStateMap ops data.incidence d id
      (decorated.1.map Sigma.fst, decorated.2.1) = (actual.outputs, actual.remainder) ∧
      (∀ output ∈ actual.outputs,
        output.WellFormed ∧
        output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        Nat.card output.incidence.MoleculeComponent = 1 ∧
        output.incidence.emptyEndEdges = ∅) ∧
      (actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length =
        1 ∧
      (actual.outputs.filter fun output => decide
        (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
        data.incidence.toyUpCount data.incidence.PieceIsThirtyThree
          (steps.map fun e => (e.1.up, e.2)) ∧
      (∀ output ∈ decorated.1,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      (decorated.1.filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length =
        data.incidence.toyUpCount data.incidence.PieceIsThirtyThree
          (steps.map fun e => (e.1.up, e.2)) ∧
      ((data.incidence.toyTwoConnections orientation U D).card : ℚ) / 2 ≤
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) ∧
      (c / 2) * (data.incidence.toyX orientation U D).card ≤
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) ∧
      IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 ∧
      actual.remainder.incidence.emptyEndEdges = ∅ := by
  let M := data.incidence
  obtain ⟨steps, fin, run, hfin⟩ := M.toyTwoConn_exists_complete_run hdata.parentAcyclic U D
  obtain ⟨ops, paired, _, hfold⟩ := run.toyCut_exists_mainActions
  refine ⟨steps, fin, ops, run, hfin, paired, ?_⟩
  let actual := M.toyCutMainActions hmodel.1.cMolecule Finset.univ data hdata M.toyCutInitialStateMap ops
  have outputs := data.toyCutTwoConn_actual_outputs hdata hmodel.1 run paired
  have components := data.toyCutTwoConn_actual_components hdata hmodel.1 hempty run paired
  have noEmpty := M.toyCutMainActions_emptyEndEdges hmodel.1.cMolecule Finset.univ
    data hdata M.toyCutInitialStateMap ops hempty
  have hatoms : actual.remainder.incidence.atomCount = 0 :=
    (M.toyCutMainResult_atomCount _ actual).trans (by
      change (ops.foldl (fun remaining op => remaining \ op.atoms)
        M.toyTwoConnInitial.up.remaining).card = 0
      rw [hfold, hfin, Finset.card_empty])
  have terminal := actual.remainder.toy_emptyRemainder_moleculeComponent_isEmpty
    actual.remainderWellFormed hatoms noEmpty.2
  have terminalCount := actual.remainder.toy_emptyRemainder_moleculeComponent_card
    actual.remainderWellFormed hatoms noEmpty.2
  have good := data.toyCutTwoConn_actual_good_outputs hdata hmodel.1.cMolecule
    hmodel.1.cover d epsilon support hgood run paired
  have forget := M.toyCutMainActionsReaders_forget hmodel.1.cMolecule Finset.univ data hdata
    M.toyCutInitialStateMap ops M d id
  have original := RawIncidence.toy_proposition1122 hdata.linePathWellFormed
    hdata.parentAcyclic hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hmodel hrho run hfin
  dsimp only
  refine ⟨forget, ?_, outputs.2.1.trans original.2.1, outputs.2.2, good.1, good.2,
    ?_, ?_, terminal, terminalCount, noEmpty.2⟩
  · intro output member
    exact ⟨(outputs.1 output member).1, (outputs.1 output member).2,
      components output member, noEmpty.1 output member⟩
  · rw [good.2]
    exact original.2.2.1
  · rw [good.2]
    exact original.2.2.2

end Boltzmann.Molecule.MoleculeData
