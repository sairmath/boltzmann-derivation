module

public import Boltzmann.Estimates.Prop97BlueprintInterface

/-!
# The initial-gain ledger of the same legal Proposition 9.7 leaf

The optional starting molecule includes no atom component when every atom
has been deleted. The inherited original marks still pay through `onEmpty`.
Every legal cut preserves the atom partition and the literal allocated
product, so the same final leaf supplies `Output.paidOnce`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Blueprint

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.Molecule.InitialGainAllocation

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem mem_optional_eq {M : RawIncidence} {C X : M.CutComponent}
    (member : X ∈ CutMolecule.optional C) : X = C := by
  by_cases empty : C.atoms = ∅
  · rw [CutMolecule.optional_of_eq C empty] at member
    simp only [List.not_mem_nil] at member
  · simpa only [CutMolecule.optional_of_ne C empty, List.mem_singleton] using member

private theorem pairwise_optional {M : RawIncidence} (C : M.CutComponent) :
    (CutMolecule.optional C).Pairwise
      (fun first second => Disjoint first.atoms second.atoms) := by
  unfold CutMolecule.optional
  split <;> simp

private theorem pairwise_cutAt {M : RawIncidence} (mol : M.CutMolecule)
    {i : ℕ} {A : Finset M.Atom} (legal : mol.LegalCut i A)
    (apart : mol.Pairwise (fun first second => Disjoint first.atoms second.atoms)) :
    (mol.cutAt i A).Pairwise (fun first second => Disjoint first.atoms second.atoms) := by
  obtain ⟨C, atCut, included⟩ := legal
  have hi : i < mol.length := (List.getElem?_eq_some_iff.mp atCut).1
  have hget : mol[i] = C := (List.getElem?_eq_some_iff.mp atCut).2
  have splitMol : mol = mol.take i ++ [C] ++ mol.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i mol, List.drop_eq_getElem_cons hi, hget]
    simp
  rw [splitMol] at apart
  obtain ⟨beforeAndCut, after, beforeAfter⟩ := List.pairwise_append.mp apart
  obtain ⟨before, _, beforeCut⟩ := List.pairwise_append.mp beforeAndCut
  let replacement := CutMolecule.optional (C.piece A) ++
    CutMolecule.optional (C.remainder A)
  have replacementSubset : ∀ X ∈ replacement, X.atoms ⊆ C.atoms := by
    intro X member
    rcases List.mem_append.mp member with piece | remainder
    · obtain rfl := mem_optional_eq piece
      exact included
    · obtain rfl := mem_optional_eq remainder
      exact Finset.sdiff_subset
  have replacementApart : replacement.Pairwise
      (fun first second => Disjoint first.atoms second.atoms) := by
    apply List.pairwise_append.mpr
    refine ⟨pairwise_optional _, pairwise_optional _, ?_⟩
    intro X piece Y remainder
    obtain rfl := mem_optional_eq piece
    obtain rfl := mem_optional_eq remainder
    apply Finset.disjoint_left.mpr
    intro atom inPiece inRemainder
    exact (Finset.mem_sdiff.mp inRemainder).2 inPiece
  have beforeReplacement : (mol.take i ++ replacement).Pairwise
      (fun first second => Disjoint first.atoms second.atoms) := by
    apply List.pairwise_append.mpr
    refine ⟨before, replacementApart, ?_⟩
    intro X inBefore Y inReplacement
    apply Finset.disjoint_left.mpr
    intro atom inX inY
    exact Finset.disjoint_left.mp (beforeCut X inBefore C (by simp))
      inX (replacementSubset Y inReplacement inY)
  have finalApart : ((mol.take i ++ replacement) ++ mol.drop (i + 1)).Pairwise
      (fun first second => Disjoint first.atoms second.atoms) := by
    apply List.pairwise_append.mpr
    refine ⟨beforeReplacement, after, ?_⟩
    intro X member Y inAfter
    rcases List.mem_append.mp member with inBefore | inReplacement
    · exact beforeAfter X (List.mem_append_left _ inBefore) Y inAfter
    · apply Finset.disjoint_left.mpr
      intro atom inX inY
      exact Finset.disjoint_left.mp
        (beforeAfter C (List.mem_append_right _ (by simp)) Y inAfter)
        (replacementSubset X inReplacement inX) inY
  rw [mol.cutAt_eq_append atCut A]
  simpa only [replacement, List.append_assoc] using finalApart

private theorem pairwise_run {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (branch : OperationTree.Branch tree)
      (state : OperationTree.State M V), branch.Legal state →
      state.molecule.Pairwise (fun first second => Disjoint first.atoms second.atoms) →
      (branch.run state).molecule.Pairwise
        (fun first second => Disjoint first.atoms second.atoms)
  | _, .leaf, _, _, apart => apart
  | OperationTree.cut i A _, .cut branch, state, legal, apart =>
      pairwise_run branch ⟨state.molecule.cutAt i A, state.restriction⟩ legal.2
        (pairwise_cutAt state.molecule legal.1 apart)
  | OperationTree.split _ cases _, .split j branch, state, legal, apart =>
      pairwise_run branch ⟨state.molecule, state.restriction ∩ cases j⟩ legal.2 apart

private theorem atoms_foldl {M : RawIncidence} (mol : M.CutMolecule)
    (start : Finset M.Atom) :
    mol.foldl (fun atoms piece => atoms ∪ piece.atoms) start = start ∪ mol.atomsUnion := by
  induction mol generalizing start with
  | nil => simp [CutMolecule.atomsUnion]
  | cons C rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp only [CutMolecule.atomsUnion, List.foldr_cons]
      exact Finset.union_assoc _ _ _

private def allocatedProduct {data : MoleculeData} (gain : InitialGainSet data)
    (d : ℕ) (epsilon : ℝ) (mol : data.incidence.CutMolecule) : ℝ :=
  (mol.map fun piece => weight d epsilon (onAtoms gain piece.atoms)).prod

private theorem allocatedProduct_append {data : MoleculeData} (gain : InitialGainSet data)
    (d : ℕ) (epsilon : ℝ) (first second : data.incidence.CutMolecule) :
    allocatedProduct gain d epsilon (first ++ second) =
      allocatedProduct gain d epsilon first * allocatedProduct gain d epsilon second := by
  simp only [allocatedProduct, List.map_append, List.prod_append]

private theorem allocatedProduct_singleton {data : MoleculeData}
    (gain : InitialGainSet data) (d : ℕ) (epsilon : ℝ) (C : data.incidence.CutComponent) :
    allocatedProduct gain d epsilon [C] = weight d epsilon (onAtoms gain C.atoms) := by
  simp [allocatedProduct]

private theorem allocatedProduct_optional {data : MoleculeData}
    (gain : InitialGainSet data) (d : ℕ) (epsilon : ℝ) (C : data.incidence.CutComponent) :
    allocatedProduct gain d epsilon (CutMolecule.optional C) =
      weight d epsilon (onAtoms gain C.atoms) := by
  by_cases empty : C.atoms = ∅
  · rw [CutMolecule.optional_of_eq C empty, empty]
    simp [allocatedProduct, onAtoms, AtAtoms, weight]
  · rw [CutMolecule.optional_of_ne C empty]
    exact allocatedProduct_singleton gain d epsilon C

private theorem allocatedProduct_cutAt {data : MoleculeData} (gain : InitialGainSet data)
    (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) (mol : data.incidence.CutMolecule)
    {i : ℕ} {A : Finset data.incidence.Atom} (legal : mol.LegalCut i A) :
    allocatedProduct gain d epsilon (mol.cutAt i A) = allocatedProduct gain d epsilon mol := by
  obtain ⟨C, atCut, included⟩ := legal
  have hi : i < mol.length := (List.getElem?_eq_some_iff.mp atCut).1
  have hget : mol[i] = C := (List.getElem?_eq_some_iff.mp atCut).2
  have splitMol : mol = mol.take i ++ [C] ++ mol.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i mol, List.drop_eq_getElem_cons hi, hget]
    simp
  have paidCut := weight_cut gain wf d epsilon included
  rw [mol.cutAt_eq_append atCut A]
  conv_rhs => rw [splitMol]
  simp only [allocatedProduct_append, allocatedProduct_optional, allocatedProduct_singleton,
    CutComponent.piece_atoms, CutComponent.remainder_atoms, paidCut, mul_assoc]

private theorem allocatedProduct_run {data : MoleculeData} {V : Type}
    (gain : InitialGainSet data) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    ∀ {tree : OperationTree data.incidence V} (branch : OperationTree.Branch tree)
      (state : OperationTree.State data.incidence V), branch.Legal state →
      allocatedProduct gain d epsilon (branch.run state).molecule =
        allocatedProduct gain d epsilon state.molecule
  | _, .leaf, _, _ => rfl
  | OperationTree.cut i A _, .cut branch, state, legal => by
      rw [OperationTree.Branch.run,
        allocatedProduct_run gain wf d epsilon branch _ legal.2,
        allocatedProduct_cutAt gain wf d epsilon state.molecule legal.1]
  | OperationTree.split _ cases _, .split j branch, state, legal =>
      allocatedProduct_run gain wf d epsilon branch
        ⟨state.molecule, state.restriction ∩ cases j⟩ legal.2

/-- The same optional-start legal leaf produces its complete gain ledger.
No classification, integral bound or epsilon threshold is required. -/
theorem gainPaidOnce_of_legal {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (input : SourceInput source d epsilon) (word : Word source d) (leaf : Leaf word)
    (legal : leaf.2.Legal (initialState (word.target leaf.1))) :
    GainPaidOnce input word leaf := by
  let target := word.target leaf.1
  let gain : InitialGainSet target := inheritedGain word leaf
  have wf : target.WellFormed := (word.trace leaf.1).target_wellFormed
  have atoms : (outputMolecule word leaf).atomsUnion = Finset.univ := by
    change (leaf.2.run (initialState target)).molecule.atomsUnion = Finset.univ
    rw [OperationTree.Branch.atomsUnion_run leaf.2 _ legal]
    change (CutMolecule.optional (CutComponent.remainderOf target.incidence Finset.univ)).atomsUnion = _
    rw [CutMolecule.atomsUnion_optional]
    rfl
  have initialProduct : allocatedProduct gain d epsilon (initialState (d := d) target).molecule =
      weight d epsilon (onAtoms gain Finset.univ) := by
    change allocatedProduct gain d epsilon
      (CutMolecule.optional (CutComponent.remainderOf target.incidence Finset.univ)) = _
    rw [allocatedProduct_optional]
    rfl
  have finalProduct : allocatedProduct gain d epsilon (outputMolecule word leaf) =
      weight d epsilon (onAtoms gain Finset.univ) :=
    (allocatedProduct_run gain wf d epsilon leaf.2 (initialState target) legal).trans initialProduct
  unfold GainPaidOnce
  refine ⟨?_, ?_, ?_⟩
  · exact pairwise_run leaf.2 (initialState target) legal (pairwise_optional _)
  · rw [atoms_foldl, atoms, Finset.empty_union]
  · calc
      source.gain.factor d epsilon = gain.factor d epsilon :=
        (q1218_actual_initialGain_factor (word.trace leaf.1) source.gain d epsilon).symm
      _ = weight d epsilon (onEmpty gain) * weight d epsilon (onAtoms gain Finset.univ) :=
        factor_eq_empty_mul_atoms gain wf d epsilon
      _ = weight d epsilon (onEmpty gain) * allocatedProduct gain d epsilon (outputMolecule word leaf) := by
        rw [finalProduct]
      _ = _ := rfl

end
end Boltzmann.HardSphere.Proposition97Blueprint
