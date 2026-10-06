module

public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Boltzmann.Molecule.ActualTerminalEmptyBudget
public import Mathlib.Data.Fintype.BigOperators

/-!
# The same I2 word, actual cut tree and complete EMPTY terminals

Nonempty targets identify the optional starting state with the legacy one.
Only the supplied leaf's legality is used. The global leaf count is the
dependent sum of the two actual branch counts. An EMPTY terminal retains
its real edge and zero-atom geometry; it is never replaced by an atom.
The EMPTY integral consumer remains with the shared analysis worker.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Blueprint

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.Molecule.ActualCutTreeFinalComponentOrder
open scoped BigOperators

noncomputable section

theorem initialState_eq_legacy_of_nonempty {d : ℕ} (data : MoleculeData)
    (hne : (Finset.univ : Finset data.incidence.Atom) ≠ ∅) :
    initialState (d := d) data = RawIncidence.OperationTree.initialState data.incidence
      (Definition73RealAssociatedVariables d data.incidence) := by
  change (⟨CutMolecule.optional (CutComponent.whole data.incidence), Set.univ⟩ :
    RawIncidence.OperationTree.State data.incidence
      (Definition73RealAssociatedVariables d data.incidence)) =
    ⟨[CutComponent.whole data.incidence], Set.univ⟩
  rw [CutMolecule.optional_of_ne _ hne]

variable {source : InitialGainMolecule} {d : ℕ}

theorem outputMolecule_corresponds_of_nonempty (word : Word source d) (leaf : Leaf word)
    (hne : (Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅)
    (hlegal : leaf.2.Legal (initialState (word.target leaf.1))) :
    Corresponds (word.cutTree leaf.1 leaf.2) (outputMolecule word leaf) := by
  have legacyLegal : leaf.2.Legal (RawIncidence.OperationTree.initialState
      (word.target leaf.1).incidence
      (Definition73RealAssociatedVariables d (word.target leaf.1).incidence)) := by
    rw [← initialState_eq_legacy_of_nonempty _ hne]
    exact hlegal
  change Corresponds (word.cutTree leaf.1 leaf.2)
    (leaf.2.run (initialState (word.target leaf.1))).molecule
  rw [initialState_eq_legacy_of_nonempty _ hne]
  exact corresponds_toCutTree (word.trace leaf.1).target_wellFormed leaf.2 hne legacyLegal

theorem card_leaf_eq_sum (word : Word source d) :
    Fintype.card (Leaf word) =
      ∑ first : RawIncidence.OperationTree.Branch word.preSplit,
        Fintype.card (RawIncidence.OperationTree.Branch (word.tree first)) :=
  Fintype.card_sigma

/-- Genuine complete EMPTY terminals of this word have their actual unique
edge and zero atoms. No fictitious legacy singleton component is introduced. -/
theorem terminal_empty_geometry (word : Word source d) (leaf : Leaf word)
    (terminal : TerminalComponent (word.cutTree leaf.1 leaf.2))
    (edge : (terminalData (word.cutTree leaf.1 leaf.2) terminal).incidence.Edge)
    (empty : (terminalData (word.cutTree leaf.1 leaf.2) terminal).incidence.edgeForm edge =
      .emptyEnd)
    : (∀ other : (terminalData (word.cutTree leaf.1 leaf.2) terminal).incidence.Edge,
        other = edge) ∧
      (terminalData (word.cutTree leaf.1 leaf.2) terminal).incidence.atomCount = 0 :=
  ActualTerminalEmptyBudget.terminal_empty_edge_geometry
    (word.cutTree leaf.1 leaf.2) terminal edge empty

end
end Boltzmann.HardSphere.Proposition97Blueprint
