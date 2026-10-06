module

public import Boltzmann.Molecule.Cutting.ToyCutModelIActual
public import Boltzmann.Molecule.Cutting.ToyCutModelIGoodness
public import Boltzmann.Molecule.Cutting.ToyCutMainSource
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders

/-!
# A complete actual Model I execution with one common source reader

Choose one complete legal run using the existing Model I termination theorem.
Replay that same run on complete molecules and decorate it by the literal
composed readers from the original source variables. Exact F and empty H0
supply the no-empty-edge and zero-link facts. The pointwise shape and goodness
theorems then give the original counts on this same actual output list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

attribute [local instance] Classical.propDecidable

/-- Exact source data and the displayed original uniform goodness hypothesis
produce one complete legal Model I run, its actual complete outputs, and their
common-source readers with the original quantitative conclusions. -/
theorem toyCutModelI_exists_complete_actual (M : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    {orientation : M.data.incidence.BondOrientationWellFormed}
    {U D : Finset M.data.incidence.Atom} {rho : ℕ}
    (h : M.data.incidence.ToyModelI orientation U D rho)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (hgood : M.data.incidence.ToyAllThirtyThreeGood M.data.layers d epsilon support) :
    ∃ steps fin,
      M.data.incidence.ToyMainRun .modelI U D (M.data.incidence.toyX orientation U D)
        M.data.incidence.toyMainInitial steps fin ∧
      fin.up.remaining = ∅ ∧
      let actual := M.data.incidence.toyCutMainActions h.1.cMolecule Finset.univ
        M.data M.wellFormed M.data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
      let decorated := M.data.incidence.toyCutMainActionsReaders h.1.cMolecule Finset.univ
        M.data M.wellFormed M.data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
        M.data.incidence d id
      (decorated.1.map Sigma.fst, decorated.2.1) = (actual.outputs, actual.remainder) ∧
      (∀ output ∈ actual.outputs,
        output.WellFormed ∧
        output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        Nat.card output.incidence.MoleculeComponent = 1 ∧
        output.incidence.emptyEndEdges = ∅ ∧ output.incidence.linkCount = 0) ∧
      (actual.outputs.filter fun output =>
        decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length = 1 ∧
      (∀ output ∈ decorated.1,
        output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      ((U.card : ℚ) - 1) / 5 ≤ ((decorated.1.filter fun output =>
        decide (output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ)).length : ℚ) ∧
      IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 ∧
      actual.remainder.incidence.emptyEndEdges = ∅ ∧
      actual.remainder.incidence.linkCount = 0 := by
  obtain ⟨steps, fin, run, hfin⟩ := M.data.incidence.toyModelI_exists_complete_run
    M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts h
  refine ⟨steps, fin, run, hfin, ?_⟩
  dsimp only
  have outputs := M.data.toyCutModelI_actual_outputs M.wellFormed
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts h run hfin
  have components := M.data.toyCutModelI_actual_components M.wellFormed
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts h
    (M.toy_emptyEndEdges_eq_empty_of_exactF hF hH0) run hfin
  have source := M.toyCutMainActions_source_emptyLinks hF hH0 h.1.cMolecule
    (steps.map Prod.snd)
  have terminal := M.toyCutMainActions_source_remainder_empty hF hH0 h.1.cMolecule run hfin
  have good := M.data.toyCutModelI_actual_good_outputs M.wellFormed
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts h
    d epsilon support hgood run hfin
  have forget := M.data.incidence.toyCutMainActionsReaders_forget h.1.cMolecule Finset.univ
    M.data M.wellFormed M.data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    M.data.incidence d id
  refine ⟨forget, ?_, outputs.2.1, good.1, good.2,
    terminal.1, terminal.2, source.2.1, source.2.2⟩
  intro output member
  exact ⟨(outputs.1 output member).1, (outputs.1 output member).2,
    components output member, (source.1 output member).1, (source.1 output member).2⟩

end Boltzmann.Molecule.LabeledMolecule
