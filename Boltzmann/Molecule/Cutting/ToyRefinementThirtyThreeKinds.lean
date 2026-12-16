module

public import Boltzmann.Molecule.Cutting.ToyRefinementDegree

/-!
# The two thirty-three subtypes inside the actual freed macro

The A-subtype performs one further cut before testing its remaining atom.
That extra deletion is transported as the original removed set enlarged by
that actual atom. The B-subtype is then transported by the existing exact
complement definition. All carrier maps are the existing free-piece maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A singleton is pulled back by its actual inverse atom identity. -/
theorem toyRefinementAtoms_singleton (M : RawIncidence) (A : Finset M.Atom)
    (n : (M.toyFreePiece A).Atom) :
    M.toyRefinementAtoms A {(M.toyFreeAtomEquiv A n).1} = {n} := by
  ext a
  simp only [M.mem_toyRefinementAtoms, Finset.mem_singleton]
  exact (M.toyFreeAtom_injective A).eq_iff

/-- The literal atom pullback commutes with deleting that same atom. -/
theorem toyRefinementAtoms_erase (M : RawIncidence) (A R : Finset M.Atom)
    (n : (M.toyFreePiece A).Atom) :
    M.toyRefinementAtoms A (R.erase (M.toyFreeAtomEquiv A n).1) =
      (M.toyRefinementAtoms A R).erase n := by
  ext a
  simp only [M.mem_toyRefinementAtoms, Finset.mem_erase]
  exact and_congr (not_congr (M.toyFreeAtom_injective A).eq_iff) Iff.rfl

/-- The further singleton test in the A-subtype is performed after the
same actual atom is erased, both inside the macro and in the original state. -/
theorem toyRefinementPiece_nested_twoAt_erase (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A B C : Finset M.Atom} (hAS : A ⊆ S) (hBA : B ⊆ A) (hCsub : C ⊆ A \ B)
    (m n : (M.toyRefinementPiece S A).Atom)
    (hm : (M.toyFreeAtomEquiv A m).1 ∈ C) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C)
    (hmn : m ≠ n) :
    (M.toyRefinementPiece S A).PieceIsTwoAt
      ((M.toyRefinementAtoms A (A \ B)).erase m) {n} n ↔
      M.PieceIsTwoAt ((S \ B).erase (M.toyFreeAtomEquiv A m).1)
        {(M.toyFreeAtomEquiv A n).1} (M.toyFreeAtomEquiv A n).1 := by
  have hBA' : B ∪ {(M.toyFreeAtomEquiv A m).1} ⊆ A :=
    Finset.union_subset hBA (Finset.singleton_subset_iff.mpr (hCsub hm |> Finset.mem_sdiff.mp |>.1))
  have hnC : {(M.toyFreeAtomEquiv A n).1} ⊆ A \ (B ∪ {(M.toyFreeAtomEquiv A m).1}) := by
    apply Finset.singleton_subset_iff.mpr
    have hnp := Finset.mem_sdiff.mp (hCsub hn)
    refine Finset.mem_sdiff.mpr ⟨hnp.1, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with hB | heq
    · exact hnp.2 hB
    · exact hmn ((M.toyFreeAtom_injective A (Finset.mem_singleton.mp heq)).symm)
  have hremaining (R : Finset M.Atom) :
      R \ (B ∪ {(M.toyFreeAtomEquiv A m).1}) = (R \ B).erase (M.toyFreeAtomEquiv A m).1 := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have h := M.toyRefinementPiece_nested_twoAt hpath hC hAS hBA' hnC n
    (Finset.mem_singleton_self _)
  rw [hremaining A, M.toyRefinementAtoms_erase, M.toyRefinementAtoms_singleton, hremaining S] at h
  exact h

/-- Pair witnesses are transported through the actual injective atom map,
with their distinctness and exact two-atom set equality preserved. Only
properties of distinct pairs need to be transported. -/
theorem toyRefinement_pair_witness_iff (M : RawIncidence)
    {A C : Finset M.Atom} (hCA : C ⊆ A)
    (P : (M.toyFreePiece A).Atom → (M.toyFreePiece A).Atom → Prop)
    (Q : M.Atom → M.Atom → Prop)
    (hP : ∀ m n, m ≠ n → (M.toyFreeAtomEquiv A m).1 ∈ C →
      (M.toyFreeAtomEquiv A n).1 ∈ C →
      (P m n ↔ Q (M.toyFreeAtomEquiv A m).1 (M.toyFreeAtomEquiv A n).1)) :
    (∃ m n, m ≠ n ∧ M.toyRefinementAtoms A C = {m, n} ∧ P m n) ↔
      ∃ m n, m ≠ n ∧ C = {m, n} ∧ Q m n := by
  constructor
  · rintro ⟨m, n, hmn, hc, hp⟩
    have hc' : C = {(M.toyFreeAtomEquiv A m).1, (M.toyFreeAtomEquiv A n).1} := by
      simpa only [Finset.image_insert, Finset.image_singleton] using
        (M.toyRefinementAtoms_eq_iff hCA {m, n}).mp hc
    refine ⟨_, _, fun h => hmn (M.toyFreeAtom_injective A h), hc',
      (hP m n hmn ?_ ?_).mp hp⟩ <;> simp [hc']
  · rintro ⟨m, n, hmn, hc, hp⟩
    have hmC : m ∈ C := by simp [hc]
    have hnC : n ∈ C := by simp [hc]
    let a := (M.toyFreeAtomEquiv A).symm ⟨m, hCA hmC⟩
    let b := (M.toyFreeAtomEquiv A).symm ⟨n, hCA hnC⟩
    have ha : (M.toyFreeAtomEquiv A a).1 = m :=
      congrArg Subtype.val ((M.toyFreeAtomEquiv A).apply_symm_apply _)
    have hb : (M.toyFreeAtomEquiv A b).1 = n :=
      congrArg Subtype.val ((M.toyFreeAtomEquiv A).apply_symm_apply _)
    have hab : a ≠ b := by
      intro heq
      exact hmn (ha.symm.trans ((congrArg (fun x => (M.toyFreeAtomEquiv A x).1) heq).trans hb))
    refine ⟨a, b, hab, (M.toyRefinementAtoms_eq_iff hCA {a, b}).mpr ?_,
      (hP a b hab (ha.symm ▸ hmC) (hb.symm ▸ hnC)).mpr ?_⟩
    · simpa only [Finset.image_insert, Finset.image_singleton, ha, hb] using hc
    · simpa only [ha, hb] using hp

/-- The literal A classification is invariant under the actual ordered
nested restriction, including its extra deletion and singleton test. -/
theorem toyRefinementPiece_nested_thirtyThreeA (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A B C : Finset M.Atom} (hAS : A ⊆ S) (hBA : B ⊆ A) (hCsub : C ⊆ A \ B) :
    (M.toyRefinementPiece S A).PieceIsThirtyThreeA
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
      M.PieceIsThirtyThreeA (S \ B) C := by
  unfold PieceIsThirtyThreeA
  rw [M.toyRefinementPiece_nested_thirtyThree hpath hC hAS hBA hCsub]
  apply and_congr_right
  intro _
  apply M.toyRefinement_pair_witness_iff (hCsub.trans Finset.sdiff_subset)
  intro m n hmn hm hn
  exact M.toyRefinementPiece_nested_twoAt_erase hpath hC hAS hBA hCsub m n hm hn hmn

/-- The literal B classification is transported using its existing
complement of A definition, after both positive shapes are transported. -/
theorem toyRefinementPiece_nested_thirtyThreeB (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A B C : Finset M.Atom} (hAS : A ⊆ S) (hBA : B ⊆ A) (hCsub : C ⊆ A \ B) :
    (M.toyRefinementPiece S A).PieceIsThirtyThreeB
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
      M.PieceIsThirtyThreeB (S \ B) C := by
  simp only [PieceIsThirtyThreeB,
    M.toyRefinementPiece_nested_thirtyThree hpath hC hAS hBA hCsub,
    M.toyRefinementPiece_nested_thirtyThreeA hpath hC hAS hBA hCsub]

end Boltzmann.Molecule.RawIncidence
