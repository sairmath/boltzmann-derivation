module

public import Boltzmann.Molecule.Cutting.ToyCutModelIPlusComplete
public import Boltzmann.Molecule.Cutting.ToyCutModelIPlusWeighted

/-!
# A complete actual ModelIPlus execution weighted at the original source rho

This source wrapper binds the displayed model parameter to the existing
`M.definition71Rho` in its explicit model hypothesis. Exact F, empty H0,
the original layers and support, and all original model conditions remain
inputs. It opens the complete source endpoint once, retains every one of
its conclusions, and applies the weighted endpoint to those same steps,
final state, and actual readers. The sufficient threshold is explicit.
No new source identification, executor, or Proposition 11.24 assertion is
introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

attribute [local instance] Classical.propDecidable

/-- One complete source run with all its original output and terminal
specifications, together with the literal good and shape weighted bounds
at the original source rho. -/
theorem toyCutModelIPlus_exists_weighted (M : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    {orientation : M.data.incidence.BondOrientationWellFormed}
    {U D : Finset M.data.incidence.Atom} {delta : ℚ}
    (hmodel : M.data.incidence.ToyModelIPlus orientation U D M.definition71Rho delta)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (hgood : M.data.incidence.ToyAllThirtyThreeGood M.data.layers d epsilon support)
    (hdelta : (delta : ℝ) ≤ initialLinkUpsilon d /
      (20 * ((d : ℝ) + initialLinkUpsilon d / 2)))
    (hlarge : 4 ≤ M.definition71Rho) :
    ∃ steps fin,
      M.data.incidence.ToyMainRun .modelIPlus U D (M.data.incidence.toyX orientation U D)
        M.data.incidence.toyMainInitial steps fin ∧
      fin.up.remaining = ∅ ∧
      let actual := M.data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ
        M.data M.wellFormed M.data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
      let decorated := M.data.incidence.toyCutMainActionsReaders hmodel.1.cMolecule Finset.univ
        M.data M.wellFormed M.data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
        M.data.incidence d id
      (decorated.1.map Sigma.fst, decorated.2.1) = (actual.outputs, actual.remainder) ∧
      (∀ output ∈ actual.outputs,
        output.WellFormed ∧
        output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        Nat.card output.incidence.MoleculeComponent = 1 ∧
        output.incidence.emptyEndEdges = ∅ ∧ output.incidence.linkCount = 0) ∧
      (actual.outputs.filter fun output =>
        decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length ≤
        M.data.incidence.bondComponentNumber (M.data.incidence.toyX orientation U D) ∧
      (∀ output ∈ decorated.1,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      (((M.data.incidence.toyX orientation U D).card : ℚ) - 1) / 5 -
        M.data.incidence.bondComponentNumber (M.data.incidence.toyX orientation U D) ≤
        ((decorated.1.filter fun output =>
          decide (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
            (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) ∧
      IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 ∧
      actual.remainder.incidence.emptyEndEdges = ∅ ∧
      actual.remainder.incidence.linkCount = 0 ∧
      0 < initialLinkUpsilon d / 40 ∧
      (initialLinkUpsilon d / 40) * (M.definition71Rho : ℝ) ≤
        (initialLinkUpsilon d / 2) *
          ((decorated.1.filter fun output => decide
            (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
              (output.2 '' support) Finset.univ Finset.univ)).length : ℝ) -
        (d : ℝ) * ((actual.outputs.filter fun output => decide
          (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) ∧
      (initialLinkUpsilon d / 40) * (M.definition71Rho : ℝ) ≤
        (initialLinkUpsilon d / 2) *
          ((actual.outputs.filter fun output => decide
            (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℝ) -
        (d : ℝ) * ((actual.outputs.filter fun output => decide
          (output.incidence.PieceIsFour Finset.univ Finset.univ)).length : ℝ) := by
  have hpos : 0 < M.definition71Rho := by omega
  obtain ⟨steps, fin, run, hfin, spec⟩ :=
    M.toyCutModelIPlus_exists_complete_actual hF hH0 hmodel hpos
      d epsilon support hgood
  have weighted := M.data.toyCutModelIPlus_actual_weighted M.wellFormed hmodel hpos
    d epsilon support hgood run hfin hdelta hlarge
  refine ⟨steps, fin, run, hfin, ?_⟩
  dsimp only at spec weighted ⊢
  obtain ⟨forget, outputs, four, good, goodCount, terminal, terminalCount, noEmpty, noLinks⟩ := spec
  exact ⟨forget, outputs, four, good, goodCount, terminal, terminalCount, noEmpty, noLinks, weighted⟩

end Boltzmann.Molecule.LabeledMolecule
