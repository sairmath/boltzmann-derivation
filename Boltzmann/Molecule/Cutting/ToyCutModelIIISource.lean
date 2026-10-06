module

public import Boltzmann.Molecule.Cutting.ToyCutTwoConnComplete
public import Boltzmann.Molecule.Cutting.ToyCutMainSource

/-!
# Exact original-source inputs for actual Model III

Locked source: Definition 11.21 and Proposition 11.22, printed pages 119--120.
The existing complete actual theorem chooses the original trace and its
encoding once. This wrapper retains those same steps, operations, actual
outputs and original-source readers, adding the exact F and empty H0 source.
These source inputs prove no empty edges and zero initial links; the same
actual executor preserves zero links in every output and final remainder.

The original Model III and uniform goodness hypotheses remain explicit.
This wrapper does not prove Proposition 10.4 or the original 11.24 bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

attribute [local instance] Classical.propDecidable

/-- The same complete actual Model III execution, with its original shape
and good-output counters, comes from exact F and empty canonical H0 and
has zero links throughout. No trace is selected a second time. -/
theorem toyCutModelIII_exists_complete_actual (M : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    {orientation : M.data.incidence.BondOrientationWellFormed}
    {U D : Finset M.data.incidence.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.data.incidence.ToyModelIII orientation U D rho c) (hrho : 0 < rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (hgood : M.data.incidence.ToyAllThirtyThreeGood M.data.layers d epsilon support) :
    ∃ steps fin ops,
      M.data.incidence.ToyTwoConnRun U D M.data.incidence.toyTwoConnInitial steps fin ∧
      fin.up.remaining = ∅ ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops ∧
      let actual := M.data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ M.data M.wellFormed
        M.data.incidence.toyCutInitialStateMap ops
      let decorated := M.data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ M.data M.wellFormed
        M.data.incidence.toyCutInitialStateMap ops M.data.incidence d id
      (decorated.1.map Sigma.fst, decorated.2.1) = (actual.outputs, actual.remainder) ∧
      (∀ output ∈ actual.outputs,
        output.WellFormed ∧
        output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        Nat.card output.incidence.MoleculeComponent = 1 ∧
        output.incidence.emptyEndEdges = ∅ ∧ output.incidence.linkCount = 0) ∧
      (actual.outputs.filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length =
        1 ∧
      (actual.outputs.filter fun output => decide
        (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
        M.data.incidence.toyUpCount M.data.incidence.PieceIsThirtyThree
          (steps.map fun e => (e.1.up, e.2)) ∧
      (∀ output ∈ decorated.1,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      (decorated.1.filter fun output => decide
        (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length =
        M.data.incidence.toyUpCount M.data.incidence.PieceIsThirtyThree
          (steps.map fun e => (e.1.up, e.2)) ∧
      ((M.data.incidence.toyTwoConnections orientation U D).card : ℚ) / 2 ≤
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) ∧
      (c / 2) * (M.data.incidence.toyX orientation U D).card ≤
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) ∧
      IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 ∧
      actual.remainder.incidence.emptyEndEdges = ∅ ∧
      actual.remainder.incidence.linkCount = 0 := by
  obtain ⟨steps, fin, ops, run, hfin, paired, forget, outputs, four, thirtyThree,
      good, goodCount, connectionGain, modelGain, terminal, terminalCount, noEmpty⟩ :=
    M.data.toyCutTwoConn_exists_complete_actual M.wellFormed hmodel hrho
      (M.toy_emptyEndEdges_eq_empty_of_exactF hF hH0) d epsilon support hgood
  have source := M.toyCutMainActions_source_emptyLinks hF hH0 hmodel.1.cMolecule ops
  refine ⟨steps, fin, ops, run, hfin, paired, ?_⟩
  dsimp only
  refine ⟨forget, ?_, four, thirtyThree, good, goodCount, connectionGain, modelGain,
    terminal, terminalCount, noEmpty, source.2.2⟩
  intro output member
  obtain ⟨wellFormed, elementary, component, empty⟩ := outputs output member
  exact ⟨wellFormed, elementary, component, empty, (source.1 output member).2⟩

end Boltzmann.Molecule.LabeledMolecule
