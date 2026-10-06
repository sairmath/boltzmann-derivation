module

public import Boltzmann.Estimates.Prop97ActualLeafRunWord
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses

/-!
# Read complete same-leaf tallies into the actual physical word

The actual completed Run keeps its original chosen prefix and suffix.
This consumer uses the same sole Run-word program and removes only its
genuinely empty optional remainder. The physical context and classifier
cell still come from the same old leaf. No terminal classification or
gain estimate is supplied as an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

/-- The same physical old-leaf classifier followed by these complete
actual Runs, with no new splitting or execution algorithm. -/
def actualLeafTallyWord (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d)
    (tallies : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Tally) :
    Word source d :=
  actualLeafRunWord input word (fun old => (tallies old).toproposition1217Run)

def actualLeafTallyWordOldLeaf (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d)
    (tallies : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Tally)
    (leaf : Leaf (actualLeafTallyWord input word tallies)) : Leaf word :=
  actualLeafRunWordOldLeaf input word (fun old => (tallies old).toproposition1217Run) leaf

/-- Complete actual state and physical readers of this same word.
The optional remainder vanishes by the supplied tally's real completion. -/
theorem actual_leaf_tally_word_execution
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (tallies : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Tally)
    (whole : ∀ old, (tallies old).start = Finset.univ)
    (leaf : Leaf (actualLeafTallyWord input word tallies)) :
    let next := actualLeafTallyWord input word tallies
    let old := actualLeafTallyWordOldLeaf input word tallies leaf
    leaf.2.Legal (initialState (next.target leaf.1)) ∧
      GainPaidOnce (epsilon := epsilon) next leaf ∧
      goodnessContext input next leaf = goodnessContext input word old ∧
      Fintype.card (Leaf next) = Fintype.card (Leaf word) ∧
      leaf.2.run (initialState (next.target leaf.1)) =
        ⟨q1217TallyComponents (tallies old), Set.univ⟩ ∧
      outputMolecule next leaf = q1217TallyComponents (tallies old) := by
  intro next old
  let runs := fun old : Leaf word => (tallies old).toproposition1217Run
  obtain ⟨legal, same⟩ := actual_leaf_run_word_readback input word runs whole leaf
  have complete : (runs old).remaining = ∅ := (tallies old).complete
  have empty : CutMolecule.optional
      (CutComponent.remainderOf (word.target old.1).incidence ∅) = [] :=
    CutMolecule.optional_of_eq _ rfl
  have terminal :
      (⟨q1217TallyComponents (tallies old) ++ CutMolecule.optional
          (CutComponent.remainderOf (word.target old.1).incidence (runs old).remaining),
        Set.univ⟩ : OperationTree.State (word.target old.1).incidence
          (Definition73RealAssociatedVariables d (word.target old.1).incidence)) =
        ⟨q1217TallyComponents (tallies old), Set.univ⟩ := by
    simpa only [empty, List.append_nil] using
      congrArg (fun remaining : Finset (word.target old.1).incidence.Atom =>
        (⟨q1217TallyComponents (tallies old) ++ CutMolecule.optional
            (CutComponent.remainderOf (word.target old.1).incidence remaining), Set.univ⟩ :
          OperationTree.State (word.target old.1).incidence
            (Definition73RealAssociatedVariables d (word.target old.1).incidence))) complete
  have actual : leaf.2.run (initialState (next.target leaf.1)) =
      ⟨q1217TallyComponents (tallies old), Set.univ⟩ := same.trans terminal
  exact ⟨legal, gainPaidOnce_of_legal input next leaf legal,
    actual_leaf_run_word_context input word runs leaf,
    actual_leaf_run_word_card input word runs, actual,
    congrArg OperationTree.State.molecule actual⟩

/-- The final Four and EMPTY debit is read on the exact produced tally.
No part of its regional, root or deletion debt is subtracted here. -/
theorem actual_leaf_tally_word_bad_count
    (input : QualifiedSourceInput source factorFamily d epsilon) (word : Word source d)
    (tallies : ∀ old : Leaf word, (word.target old.1).incidence.proposition1217Tally)
    (whole : ∀ old, (tallies old).start = Finset.univ)
    (leaf : Leaf (actualLeafTallyWord input word tallies)) :
    badCount (actualLeafTallyWord input word tallies) leaf =
      GoodnessContext.badCount
        (q1217TallyComponents (tallies (actualLeafTallyWordOldLeaf input word tallies leaf))) := by
  have same := (actual_leaf_tally_word_execution input word tallies whole leaf).2.2.2.2.2
  simp only [Proposition97Blueprint.badCount, GoodnessContext.badCount, same]
  rfl

end
end Boltzmann.HardSphere.Proposition97Qualified
