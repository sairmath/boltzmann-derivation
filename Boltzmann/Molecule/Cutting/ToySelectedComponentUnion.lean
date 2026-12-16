module

public import Boltzmann.Molecule.Cutting.ToySelectedState

/-!
# Exact atom sets of accumulated original components

The existing selected component carrier respects empty families, insertion,
and union. Each equality follows from membership of an original atom's
actual component class. No cardinality identifies any atom set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Selecting no original component selects no original atom. -/
theorem toySelectedComponentAtoms_empty (M : RawIncidence) (S : Finset M.Atom) :
    M.toySelectedComponentAtoms S ∅ = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro atom ha
  have haS := M.toySelectedComponentAtoms_subset S ∅ ha
  exact Finset.notMem_empty _
    ((M.mem_toySelectedComponentAtoms S ∅ ⟨atom, haS⟩).mp ha)

/-- Union of original component families gives the literal union of their
selected original atoms, including atoms in a component selected twice. -/
theorem toySelectedComponentAtoms_union (M : RawIncidence) (S : Finset M.Atom)
    (J K : Finset (M.BondComponent S)) :
    M.toySelectedComponentAtoms S (J ∪ K) =
      M.toySelectedComponentAtoms S J ∪ M.toySelectedComponentAtoms S K := by
  classical
  ext atom
  by_cases ha : atom ∈ S
  · simp only [M.mem_toySelectedComponentAtoms S (J ∪ K) ⟨atom, ha⟩,
      Finset.mem_union, M.mem_toySelectedComponentAtoms S J ⟨atom, ha⟩,
      M.mem_toySelectedComponentAtoms S K ⟨atom, ha⟩]
  · have hnot (L : Finset (M.BondComponent S)) :
        atom ∉ M.toySelectedComponentAtoms S L :=
      fun h => ha (M.toySelectedComponentAtoms_subset S L h)
    simp only [Finset.mem_union, hnot, false_or]

/-- Inserting the given actual component adds exactly its original atom
carrier. The singleton identity is the existing component naming theorem. -/
theorem toySelectedComponentAtoms_insert (M : RawIncidence) (S : Finset M.Atom)
    (component : M.BondComponent S) (J : Finset (M.BondComponent S)) :
    M.toySelectedComponentAtoms S (insert component J) =
      M.toyBondComponentAtoms S component ∪ M.toySelectedComponentAtoms S J := by
  classical
  rw [← Finset.singleton_union, M.toySelectedComponentAtoms_union,
    ← M.toyBondComponentAtoms_eq_selected]

end Boltzmann.Molecule.RawIncidence
