module

public import Boltzmann.Estimates.Prop1217ActualComponentAllAtomShapes

/-!
# Classify every actual component of an allowed native leaf

A component containing an atom of a singleton leaf retains that sole
atom. In a paired leaf, its actual bond forces retention of both atoms.
Consequently every complete component is atom-empty or has the allowed
whole shape. No component is discarded or assumed to contain atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Restriction to complete components of an atom-empty source remains
atom-empty; the actual empty-edge component carrier is unchanged. -/
theorem q1217_actual_component_atoms_empty
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (empty : (Finset.univ : Finset source.incidence.Atom) = ∅) :
    (Finset.univ : Finset target.incidence.Atom) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a _
  have impossible : (R.atomEquiv.symm a).val ∈ (∅ : Finset source.incidence.Atom) := empty ▸ Finset.mem_univ _
  exact Finset.notMem_empty _ impossible

/-- A nonempty restriction of an allowed leaf retains all its source atoms.
This exposes the existing connectivity argument for actual good-pair readers. -/
theorem q1217_actual_component_allowed_all_atoms
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (shapes : source.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      source.incidence.PieceIsThree Finset.univ Finset.univ ∨
      source.incidence.PieceIsFour Finset.univ Finset.univ ∨
      source.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (nonempty : Nonempty target.incidence.Atom) :
    ∀ x : source.incidence.Atom, x ∈ source.atomsInMoleculeComponents components := by
  obtain ⟨a⟩ := nonempty
  let old := (R.atomEquiv.symm a).val
  have oldRetained : old ∈ source.atomsInMoleculeComponents components := (R.atomEquiv.symm a).property
  have singleRetained (n : source.incidence.Atom) (one : (Finset.univ : Finset source.incidence.Atom) = {n}) :
      ∀ x : source.incidence.Atom, x ∈ source.atomsInMoleculeComponents components := by
    intro x
    have xEq : x = n := Finset.mem_singleton.mp (one ▸ Finset.mem_univ x)
    have oldEq : old = n := Finset.mem_singleton.mp (one ▸ Finset.mem_univ old)
    rw [xEq, ← oldEq]
    exact oldRetained
  have allAtoms : ∀ x : source.incidence.Atom, x ∈ source.atomsInMoleculeComponents components := by
    rcases shapes with two | three | four | pair
    · obtain ⟨n, one, _⟩ := two
      exact singleRetained n one
    · obtain ⟨n, one, _⟩ := three
      exact singleRetained n one
    · obtain ⟨n, one, _⟩ := four
      exact singleRetained n one
    · obtain ⟨m, n, _, whole, bond, _, _⟩ := pair.1
      obtain ⟨p, q, pOwner, qOwner, _, _, pSees, qSees⟩ := bond
      have membership : old = m ∨ old = n := by
        have member : old ∈ ({m, n} : Finset source.incidence.Atom) := whole ▸ Finset.mem_univ old
        simpa only [Finset.mem_insert, Finset.mem_singleton] using member
      have both : m ∈ source.atomsInMoleculeComponents components ∧ n ∈ source.atomsInMoleculeComponents components := by
        rcases membership with isM | isN
        · have mRetained : m ∈ source.atomsInMoleculeComponents components := isM ▸ oldRetained
          exact ⟨mRetained, q1217_actual_component_sees_retained source components p n
            (pOwner.symm ▸ mRetained) pSees⟩
        · have nRetained : n ∈ source.atomsInMoleculeComponents components := isN ▸ oldRetained
          exact ⟨q1217_actual_component_sees_retained source components q m
            (qOwner.symm ▸ nRetained) qSees, nRetained⟩
      intro x
      have membership : x = m ∨ x = n := by
        have member : x ∈ ({m, n} : Finset source.incidence.Atom) := whole ▸ Finset.mem_univ x
        simpa only [Finset.mem_insert, Finset.mem_singleton] using member
      rcases membership with rfl | rfl
      · exact both.1
      · exact both.2
  exact allAtoms

/-- Every literal complete component of an allowed whole leaf is
atom-empty or has an allowed whole shape, without assuming connectivity. -/
theorem q1217_actual_component_allowed_shape
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (regular : source.incidence.IsRegular)
    (shapes : source.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      source.incidence.PieceIsThree Finset.univ Finset.univ ∨
      source.incidence.PieceIsFour Finset.univ Finset.univ ∨
      source.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    (Finset.univ : Finset target.incidence.Atom) = ∅ ∨
      target.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      target.incidence.PieceIsThree Finset.univ Finset.univ ∨
      target.incidence.PieceIsFour Finset.univ Finset.univ ∨
      target.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  by_cases empty : (Finset.univ : Finset target.incidence.Atom) = ∅
  · exact Or.inl empty
  obtain ⟨a, _⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have allAtoms := q1217_actual_component_allowed_all_atoms R shapes ⟨a⟩
  have singles := q1217_actual_component_all_atom_singleton_shapes R regular allAtoms
  apply Or.inr
  rcases shapes with two | three | four | pair
  · exact Or.inl (singles.1 two)
  · exact Or.inr (Or.inl (singles.2.1 three))
  · exact Or.inr (Or.inr (Or.inl (singles.2.2 four)))
  · exact Or.inr (Or.inr (Or.inr (q1217_actual_component_thirtyThreeA R regular allAtoms pair)))

end Boltzmann.HardSphere
