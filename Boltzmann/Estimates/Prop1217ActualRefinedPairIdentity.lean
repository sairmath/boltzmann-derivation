module

public import Boltzmann.Estimates.Prop1217ActualFiniteRefinement
public import Boltzmann.Molecule.ActualODeletionPrefixReaders

/-!
# Original pair identities after the actual finite refinement

A legal cut partitions one existing component and never merges components.
Since the actual tally starts with elementary components containing at most
two atoms, every final two-atom component is exactly one original tally
pair. The literal free-output and O-deletion-prefix maps then identify its
same original source atoms. No primitive or exceptional-budget assumption
is used to obtain this identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem optional_member {M : RawIncidence} {X Y : M.CutComponent}
    (member : X ∈ CutMolecule.optional Y) : X = Y := by
  unfold CutMolecule.optional at member
  split_ifs at member with empty
  · exact (List.not_mem_nil member).elim
  · exact List.mem_singleton.mp member

private theorem cut_ancestor {M : RawIncidence} {mol : M.CutMolecule} {i : ℕ}
    {A : Finset M.Atom} (legal : mol.LegalCut i A) {X : M.CutComponent}
    (member : X ∈ mol.cutAt i A) : ∃ Y ∈ mol, X.atoms ⊆ Y.atoms := by
  obtain ⟨Y, atY, included⟩ := legal
  rw [mol.cutAt_eq_append atY A] at member
  simp only [List.mem_append] at member
  rcases member with ((before | piece) | remainder) | after
  · exact ⟨X, List.mem_of_mem_take before, Finset.Subset.refl _⟩
  · obtain rfl := optional_member piece
    exact ⟨Y, List.mem_of_getElem? atY, included⟩
  · obtain rfl := optional_member remainder
    exact ⟨Y, List.mem_of_getElem? atY, Finset.sdiff_subset⟩
  · exact ⟨X, List.mem_of_mem_drop after, Finset.Subset.refl _⟩

private theorem branch_ancestor {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (branch : tree.Branch) (s : OperationTree.State M V),
      branch.Legal s → ∀ X ∈ (branch.run s).molecule,
        ∃ Y ∈ s.molecule, X.atoms ⊆ Y.atoms
  | _, .leaf, _, _, X, member => ⟨X, member, Finset.Subset.refl _⟩
  | .cut _ _ _, .cut branch, s, legal, X, member => by
      obtain ⟨Y, memberY, included⟩ := branch_ancestor branch _ legal.2 X member
      obtain ⟨Z, memberZ, inherited⟩ := cut_ancestor legal.1 memberY
      exact ⟨Z, memberZ, included.trans inherited⟩
  | .split _ _ _, .split _ branch, _, legal, X, member =>
      branch_ancestor branch _ legal.2 X member

private theorem elementary_card_le_two {M : RawIncidence} {X : M.CutComponent}
    (elementary : X.IsElementary) : X.atoms.card ≤ 2 := by
  rcases elementary with ⟨n, atoms, _⟩ | ⟨n, atoms, _⟩ | ⟨n, atoms, _⟩ |
    ⟨m, n, different, atoms, _⟩ | ⟨m, n, different, atoms, _⟩
  · rw [atoms]; simp
  · rw [atoms]; simp
  · rw [atoms]; simp
  · rw [atoms, Finset.card_pair different]
  · rw [atoms, Finset.card_pair different]

/-- A final actual two-atom component is exactly a pair already present in
this same tally; legal refinement cannot create a new cross-piece pair. -/
theorem q1217_actual_refined_two_atom_original_step
    {data : MoleculeData} (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {d : ℕ} (T : data.incidence.proposition1217Tally)
    (support : Set (Definition94Variables d data.incidence))
    (history : OperationTree data.incidence (Definition94Variables d data.incidence))
    (branch : history.Branch) (legal : branch.Legal ⟨q1217TallyComponents T, support⟩)
    (X : data.incidence.CutComponent)
    (member : X ∈ (branch.run ⟨q1217TallyComponents T, support⟩).molecule)
    (pair : X.atoms.card = 2) :
    ∃ sa ∈ T.steps, X.atoms = sa.2 := by
  obtain ⟨Y, original, subset⟩ := branch_ancestor branch _ legal X member
  have bound := elementary_card_le_two
    (q1217_actual_tally_component_elementary wf.linePathWellFormed wf.parentAcyclic regular T original)
  have same : X.atoms = Y.atoms := Finset.eq_of_subset_of_card_le subset (by omega)
  obtain ⟨sa, inSteps, rfl⟩ := List.mem_map.mp original
  exact ⟨sa, inSteps, same⟩

/-- Decode the final pair through the SAME actual free-side atom map and
SAME deletion-prefix embedding. This retains the original physical atoms
without reclassifying gain marks after cutting. -/
theorem q1217_actual_refined_pair_original_source
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (selection : Finset N.data.incidence.Atom) {d : ℕ}
    (T : (generalCutOutputData N.data N.wellFormed selection true).incidence.proposition1217Tally)
    (regular : (generalCutOutputData N.data N.wellFormed selection true).incidence.IsRegular)
    (support : Set (Definition94Variables d
      (generalCutOutputData N.data N.wellFormed selection true).incidence))
    (history : OperationTree (generalCutOutputData N.data N.wellFormed selection true).incidence
      (Definition94Variables d (generalCutOutputData N.data N.wellFormed selection true).incidence))
    (branch : history.Branch) (legal : branch.Legal ⟨q1217TallyComponents T, support⟩)
    (X : (generalCutOutputData N.data N.wellFormed selection true).incidence.CutComponent)
    (member : X ∈ (branch.run ⟨q1217TallyComponents T, support⟩).molecule)
    (pair : X.atoms.card = 2) :
    let decode := fun atom => trace.retainedAtomEmbedding
      ((generalCutOutputAtomEquiv N.data N.wellFormed selection true atom).val)
    ∃ sa ∈ T.steps, X.atoms = sa.2 ∧
      X.atoms.image decode = sa.2.image decode ∧ (X.atoms.image decode).card = 2 := by
  intro decode
  have wf := generalCutOutputData_wellFormed N.data N.wellFormed selection true
  obtain ⟨sa, inSteps, same⟩ := q1217_actual_refined_two_atom_original_step wf regular
    T support history branch legal X member pair
  have injective : Function.Injective decode := by
    intro first second equal
    exact (generalCutOutputAtomEquiv N.data N.wellFormed selection true).injective
      (Subtype.ext (trace.retainedAtomEmbedding.injective equal))
  exact ⟨sa, inSteps, same, congrArg (fun atoms => atoms.image decode) same,
    (Finset.card_image_of_injective _ injective).trans pair⟩

end Boltzmann.HardSphere
