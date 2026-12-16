module

public import Boltzmann.Molecule.Cutting.ToyCutModelIIISource
public import Boltzmann.Molecule.Cutting.ToyCutModelIIIWeighted

/-!
# The complete actual Model III weighted estimate at the original source rho

Locked source: equation (11.1), printed page 99, and Definition 11.20 /
Proposition 11.22, printed pages 119--120. The two-layer model is explicitly
instantiated at this labeled source's Definition 7.1 rho. Exact F, empty H0,
the original Model III structure, and the original uniform goodness remain
separate source inputs. The displayed finite threshold is a sufficient
explicit form of the paper's large-rho comparison.

The existing complete source endpoint is unpacked once. Its same run,
action encoding, actual outputs, original-support readers, counts, and
empty terminal are retained, with both weighted conclusions added for
those identical outputs. No source-to-model implication or unrestricted
Proposition 11.24 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

attribute [local instance] Classical.propDecidable

/-- One complete actual Model III execution retains all original endpoint
conclusions and satisfies (11.1), both with literal good-output counts and
with the actual ThirtyThree shape count, at the source's Definition 7.1 rho. -/
theorem toyCutModelIII_exists_weighted (M : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    {orientation : M.data.incidence.BondOrientationWellFormed}
    {U D : Finset M.data.incidence.Atom} {kappa : ℚ}
    (hmodel : M.data.incidence.ToyModelIII orientation U D M.definition71Rho kappa)
    (hrho : 0 < M.definition71Rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (hgood : M.data.incidence.ToyAllThirtyThreeGood M.data.layers d epsilon support)
    (hlarge : 16 * (d : ℝ) / (initialLinkUpsilon d * (kappa : ℝ)) ≤
      (M.definition71Rho : ℝ)) :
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
      (kappa / 2) * (M.data.incidence.toyX orientation U D).card ≤
        ((decorated.1.filter fun output => decide
          (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) ∧
      IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 ∧
      actual.remainder.incidence.emptyEndEdges = ∅ ∧
      actual.remainder.incidence.linkCount = 0 ∧
      0 < initialLinkUpsilon d * (kappa : ℝ) / 16 ∧
      (initialLinkUpsilon d * (kappa : ℝ) / 16) * (M.definition71Rho : ℝ) ≤
        (initialLinkUpsilon d / 2) *
          ((decorated.1.filter fun output => decide
            (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
              (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
        (d : ℝ) * ((actual.outputs.filter fun output => decide
          (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) ∧
      (initialLinkUpsilon d * (kappa : ℝ) / 16) * (M.definition71Rho : ℝ) ≤
        (initialLinkUpsilon d / 2) *
          ((actual.outputs.filter fun output => decide
            (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℝ) -
        (d : ℝ) * ((actual.outputs.filter fun output => decide
          (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  obtain ⟨steps, fin, ops, run, hfin, paired, forget, outputs, four, thirtyThree,
      good, goodCount, connectionGain, modelGain, terminal, terminalCount, noEmpty, noLinks⟩ :=
    M.toyCutModelIII_exists_complete_actual hF hH0 hmodel hrho d epsilon support hgood
  have weighted := M.data.toyCutModelIII_actual_weighted M.wellFormed
    hmodel hrho d epsilon support hgood run paired hfin hlarge
  refine ⟨steps, fin, ops, run, hfin, paired, ?_⟩
  dsimp only
  exact ⟨forget, outputs, four, thirtyThree, good, goodCount, connectionGain, modelGain,
    terminal, terminalCount, noEmpty, noLinks, weighted.1, weighted.2.1, weighted.2.2⟩

end Boltzmann.Molecule.LabeledMolecule
