module

public import Boltzmann.Molecule.Cutting.OperationSequence

/-!
# Small-component shape exclusion along the actual legal branch

The same UP tally supplies components with at most two atoms and no 33B
or 44. A legal cut cannot create a new two-atom component: such a child
must retain the entire old component. This invariant therefore survives
the actual CF cuts and splits. Its elementary terminal output has exactly
the permitted Two, Three, Four and 33A alternatives.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {M : RawIncidence}

private theorem piece_all_atoms (C : M.CutComponent) : C.piece C.atoms = C := by
  cases C
  rfl

private theorem remainder_empty (C : M.CutComponent) : C.remainder ∅ = C := by
  cases C
  simp [CutComponent.remainder]

private theorem thirtyThree_card (C : M.CutComponent) (shape : C.IsThirtyThree) :
    C.atoms.card = 2 := by
  obtain ⟨first, second, different, atoms, _bond, _firstDegree, _secondDegree⟩ := shape
  rw [atoms, Finset.card_pair different]

private theorem fortyFour_card (C : M.CutComponent) (shape : C.IsFortyFour) :
    C.atoms.card = 2 := by
  obtain ⟨first, second, different, atoms, _bond, _firstDegree, _secondDegree⟩ := shape
  rw [atoms, Finset.card_pair different]

private theorem no_exception_of_card_lt_two (C : M.CutComponent)
    (small : C.atoms.card < 2) : ¬ C.IsThirtyThreeB ∧ ¬ C.IsFortyFour := by
  constructor
  · intro bad
    have count := thirtyThree_card C bad.1
    omega
  · intro bad
    have count := fortyFour_card C bad
    omega

private theorem piece_preserves_small (C : M.CutComponent) (A : Finset M.Atom)
    (inside : A ⊆ C.atoms)
    (original : C.atoms.card ≤ 2 ∧ ¬ C.IsThirtyThreeB ∧ ¬ C.IsFortyFour) :
    (C.piece A).atoms.card ≤ 2 ∧ ¬ (C.piece A).IsThirtyThreeB ∧
      ¬ (C.piece A).IsFortyFour := by
  have count : A.card ≤ 2 := (Finset.card_le_card inside).trans original.1
  by_cases two : A.card = 2
  · have same : A = C.atoms := Finset.eq_of_subset_of_card_le inside (by omega)
    rw [same, piece_all_atoms]
    exact original
  · exact ⟨count, no_exception_of_card_lt_two (C.piece A) (by
      change A.card < 2
      omega)⟩

private theorem remainder_preserves_small (C : M.CutComponent) (A : Finset M.Atom)
    (inside : A ⊆ C.atoms)
    (original : C.atoms.card ≤ 2 ∧ ¬ C.IsThirtyThreeB ∧ ¬ C.IsFortyFour) :
    (C.remainder A).atoms.card ≤ 2 ∧ ¬ (C.remainder A).IsThirtyThreeB ∧
      ¬ (C.remainder A).IsFortyFour := by
  have count : (C.atoms \ A).card ≤ 2 :=
    (Finset.card_le_card Finset.sdiff_subset).trans original.1
  by_cases two : (C.atoms \ A).card = 2
  · have same : C.atoms \ A = C.atoms :=
      Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
    have empty : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro atom member
      have retained : atom ∈ C.atoms \ A := same.symm ▸ inside member
      exact (Finset.mem_sdiff.mp retained).2 member
    rw [empty, remainder_empty]
    exact original
  · exact ⟨count, no_exception_of_card_lt_two (C.remainder A) (by
      change (C.atoms \ A).card < 2
      omega)⟩

private theorem eq_of_mem_optional {C Y : M.CutComponent}
    (member : Y ∈ CutMolecule.optional C) : Y = C := by
  by_cases empty : C.atoms = ∅
  · simp only [CutMolecule.optional, ite_eq_left empty, List.not_mem_nil] at member
  · simpa only [CutMolecule.optional, ite_eq_right empty, List.mem_singleton] using member

private theorem cut_preserves_small (mol : M.CutMolecule) (i : ℕ) (A : Finset M.Atom)
    (legal : mol.LegalCut i A)
    (initial : ∀ X ∈ mol, X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour) :
    ∀ X ∈ mol.cutAt i A,
      X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour := by
  obtain ⟨C, atC, inside⟩ := legal
  have original := initial C (List.mem_of_getElem? atC)
  intro X member
  rw [CutMolecule.cutAt_eq_append mol atC A] at member
  simp only [List.mem_append] at member
  rcases member with ((before | piece) | remainder) | after
  · exact initial X (List.mem_of_mem_take before)
  · obtain rfl := eq_of_mem_optional piece
    exact piece_preserves_small C A inside original
  · obtain rfl := eq_of_mem_optional remainder
    exact remainder_preserves_small C A inside original
  · exact initial X (List.mem_of_mem_drop after)

/-- The actual raw legal branch preserves the original small-component
inventory. Its initial hypotheses are supplied by the same UP execution;
no Sound, phase, finished or final-shape certificate is an input. -/
theorem q1217_actual_legal_small_piece_preservation {V : Type} :
    ∀ {tree : OperationTree M V} (branch : tree.Branch)
      (state : OperationTree.State M V),
      branch.Legal state →
      (∀ X ∈ state.molecule,
        X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour) →
      ∀ X ∈ (branch.run state).molecule,
        X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour
  | _, .leaf, _, _, initial => initial
  | .cut i A _, .cut branch, state, legal, initial =>
      q1217_actual_legal_small_piece_preservation branch
        ⟨state.molecule.cutAt i A, state.restriction⟩ legal.2
        (cut_preserves_small state.molecule i A legal.1 initial)
  | .split _ cases _, .split j branch, state, legal, initial =>
      q1217_actual_legal_small_piece_preservation branch
        ⟨state.molecule, state.restriction ∩ cases j⟩ legal.2 initial

/-- Combining that actual legal invariant with the CF producer's genuine
elementary terminal output leaves only the four allowed shapes. -/
theorem q1217_actual_legal_small_piece_allowed_shapes
    {V : Type} {tree : OperationTree M V} (branch : tree.Branch)
    (state : OperationTree.State M V) (legal : branch.Legal state)
    (initial : ∀ X ∈ state.molecule,
      X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour)
    (elementary : ∀ X ∈ (branch.run state).molecule, X.IsElementary) :
    ∀ X ∈ (branch.run state).molecule,
      X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA := by
  have preserved := q1217_actual_legal_small_piece_preservation branch state legal initial
  intro X member
  rcases elementary X member with two | three | four | pair | exceptional
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact Or.inr (Or.inr (Or.inl four))
  · apply Or.inr ∘ Or.inr ∘ Or.inr
    by_contra notA
    exact (preserved X member).2.1 ⟨pair, notA⟩
  · exact ((preserved X member).2.2 exceptional).elim

end
end Boltzmann.HardSphere
