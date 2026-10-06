module

public import Boltzmann.Molecule.ActualOperationWord
public import Boltzmann.Estimates.Prop97BlueprintInterface

/-!
# Actual cutting-phase legality, including atom-free sources

The blueprint starts from the optional remainder of the whole source.
Its atoms correspond to the untouched actual tree even when there are no
atoms. The published actual cutting-phase proof therefore produces the
legality of every branch without a nonempty-source assumption.

This supplies the legality field for the actual Prop 9.7 word assembly.
It keeps the complete real carrier and its EMPTY coordinates; it does not
identify the atom-free scheduled tree with the simultaneous cut tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule
open Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.RawIncidence.OperationTree
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open ActualProfileCutTree ActualProfileCutTree.P818

noncomputable section

/-- Every actual cutting-phase branch is legal on its literal blueprint
initial state, with no nonempty-atom or correspondence assumption. -/
theorem actual_cut_staged_initial_legal
    (N : MoleculeData) (wf : N.WellFormed) (d : ℕ)
    (phase : CutStaged d (.leaf N wf)) (branch : CutStaged.Branch phase) :
    (CutStaged.toBranch branch).Legal
      (Proposition97Blueprint.initialState (d := d) N) := by
  change (CutStaged.toBranch branch).Legal
    ⟨CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ), Set.univ⟩
  apply CutStaged.legal_toBranch branch
  exact map_atoms_optional (CutComponent.remainderOf N.incidence Finset.univ)

end
end Boltzmann.HardSphere.Proposition97Qualified
