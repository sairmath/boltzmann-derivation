module

public import Boltzmann.Molecule.Cutting.ToyCutDownActual
public import Boltzmann.Molecule.Cutting.ToyCutDownGoodOutputs
public import Boltzmann.Molecule.Cutting.ToyCutEmptyRemainder

/-!
# Complete actual DOWN execution on the original molecule

Locked source: Definition 11.10 and Proposition 11.12, printed pages
108--110, and the lower-layer postprocessing in Remark 11.25(1), page 123.
The existing termination theorem chooses one DOWN run. Its original atom
witnesses give an action list, whose actual complete outputs, common-source
readers, elementary shapes and counts are all proved for that same run.

The explicit input assumptions retain NoTwo, no bottom fixed ends, no empty
edges and uniform source goodness. No final output certificate is assumed.
This does not assert the cross-bond lower bound of Proposition 11.24 or
perform the surrounding upper/lower layer-selection operation sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- One complete legal DOWN run has actual elementary outputs, the same
original four and good-thirty-three counts, and no complete component in
its actual final remainder. Physical directions and readers remain original. -/
theorem toyCutDown_exists_complete_actual (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments)
    (hnoBottom : data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ)
    (hempty : data.incidence.emptyEndEdges = ∅)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    ∃ steps fin ops,
      data.incidence.ToyDownRun data.incidence.toyReverse.initialUpState steps fin ∧
      fin.remaining = ∅ ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops ∧
      let actual := data.incidence.toyCutMainActions hC Finset.univ data hdata
        data.incidence.toyCutInitialStateMap ops
      let decorated := data.incidence.toyCutMainActionsReaders hC Finset.univ data hdata
        data.incidence.toyCutInitialStateMap ops data.incidence d id
      (decorated.1.map Sigma.fst, decorated.2.1) = (actual.outputs, actual.remainder) ∧
      (∀ output ∈ actual.outputs,
        output.WellFormed ∧
        output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        Nat.card output.incidence.MoleculeComponent = 1 ∧
        output.incidence.emptyEndEdges = ∅) ∧
      (actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length =
        data.incidence.toyReverse.toyUpCount data.incidence.PieceIsFour steps ∧
      (actual.outputs.filter fun output => decide
        (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
        data.incidence.toyReverse.toyUpCount data.incidence.PieceIsThirtyThree steps ∧
      (∀ output ∈ decorated.1,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      (decorated.1.filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length =
        data.incidence.toyReverse.toyUpCount data.incidence.PieceIsThirtyThree steps ∧
      IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 ∧
      actual.remainder.incidence.emptyEndEdges = ∅ := by
  let M := data.incidence
  obtain ⟨steps, fin, run, hfin⟩ := M.toyDown_exists_complete_run hdata.parentAcyclic
  obtain ⟨ops, paired, _, hfold⟩ := RawIncidence.ToyDownRun.toyCut_exists_mainActions M run
  refine ⟨steps, fin, ops, run, hfin, paired, ?_⟩
  let actual := M.toyCutMainActions hC Finset.univ data hdata M.toyCutInitialStateMap ops
  have outputs := data.toyCutDown_actual_outputs hdata hC htop hbottom h104 hnoBottom run paired
  have components := data.toyCutDown_actual_components hdata hC htop hbottom h104 hnoBottom
    hempty run paired
  have noEmpty := M.toyCutMainActions_emptyEndEdges hC Finset.univ
    data hdata M.toyCutInitialStateMap ops hempty
  have hatoms : actual.remainder.incidence.atomCount = 0 :=
    (M.toyCutMainResult_atomCount _ actual).trans (by
      change (ops.foldl (fun remaining op => remaining \ op.atoms)
        M.toyReverse.initialUpState.remaining).card = 0
      rw [hfold, hfin, Finset.card_empty])
  have terminal := actual.remainder.toy_emptyRemainder_moleculeComponent_isEmpty
    actual.remainderWellFormed hatoms noEmpty.2
  have terminalCount := actual.remainder.toy_emptyRemainder_moleculeComponent_card
    actual.remainderWellFormed hatoms noEmpty.2
  have good := data.toyCutDown_actual_good_outputs hdata hC d epsilon support hgood run paired
  have forget := M.toyCutMainActionsReaders_forget hC Finset.univ data hdata
    M.toyCutInitialStateMap ops M d id
  dsimp only
  refine ⟨forget, ?_, outputs.2.1, outputs.2.2, good.1, good.2,
    terminal, terminalCount, noEmpty.2⟩
  intro output member
  exact ⟨(outputs.1 output member).1, (outputs.1 output member).2,
    components output member, noEmpty.1 output member⟩

end Boltzmann.Molecule.MoleculeData
