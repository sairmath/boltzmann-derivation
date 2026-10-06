module

public import Boltzmann.Estimates.Prop1213ClosedSubsetOwners

/-!
# Select whole literal atom components

Selecting components by a predicate gives a bond-closed atom subset.
Its component inclusion is injective and lands in exactly the selected
predicate. This supplies the rooted/rootless zero-fiber split without
assuming a count or losing the component's crossing-line witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Select actual atoms by a predicate on their literal induced component. -/
noncomputable def q1213ComponentAtoms (M : RawIncidence) (S : Finset M.Atom)
    (P : M.BondComponent S → Prop) : Finset M.Atom := by
  classical
  exact S.filter fun atom => ∃ member : atom ∈ S, P (M.atomBondComponent S ⟨atom, member⟩)

theorem q1213_mem_component_atoms (M : RawIncidence) (S : Finset M.Atom)
    (P : M.BondComponent S → Prop) (atom : M.Atom) :
    atom ∈ q1213ComponentAtoms M S P ↔
      ∃ member : atom ∈ S, P (M.atomBondComponent S ⟨atom, member⟩) := by
  classical
  simp only [q1213ComponentAtoms, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.choose, h⟩⟩

theorem q1213_component_atoms_subset (M : RawIncidence) (S : Finset M.Atom)
    (P : M.BondComponent S → Prop) : q1213ComponentAtoms M S P ⊆ S := by
  intro atom member
  exact ((q1213_mem_component_atoms M S P atom).mp member).choose

theorem q1213_component_atoms_closed (M : RawIncidence) (S : Finset M.Atom)
    (P : M.BondComponent S → Prop) : M.tr129BondClosedIn S (q1213ComponentAtoms M S P) := by
  intro first member second inS adjacent
  obtain ⟨firstIn, property⟩ := (q1213_mem_component_atoms M S P first).mp member
  apply (q1213_mem_component_atoms M S P second).mpr
  refine ⟨inS, ?_⟩
  have same : M.atomBondComponent S ⟨first, firstIn⟩ = M.atomBondComponent S ⟨second, inS⟩ :=
    Quotient.sound (Relation.EqvGen.rel _ _ adjacent)
  rwa [← same]

/-- The same atoms partition according to the component predicate. -/
theorem q1213_component_atoms_union_complement (M : RawIncidence) (S : Finset M.Atom)
    (P : M.BondComponent S → Prop) :
    q1213ComponentAtoms M S P ∪ q1213ComponentAtoms M S (fun c => ¬ P c) = S := by
  classical
  ext atom
  rw [Finset.mem_union, q1213_mem_component_atoms, q1213_mem_component_atoms]
  constructor
  · exact fun h => h.elim (fun h => h.choose) (fun h => h.choose)
  · intro member
    by_cases property : P (M.atomBondComponent S ⟨atom, member⟩)
    · exact Or.inl ⟨member, property⟩
    · exact Or.inr ⟨member, property⟩

/-- Every selected component includes into an original component satisfying P. -/
theorem q1213_component_atoms_owner_property (M : RawIncidence) (S : Finset M.Atom)
    (P : M.BondComponent S → Prop) (component : M.BondComponent (q1213ComponentAtoms M S P)) :
    P (M.forestUnionInclComponent (q1213_component_atoms_subset M S P) component) := by
  obtain ⟨member, property⟩ := (q1213_mem_component_atoms M S P (Quotient.out component).val).mp
    (Quotient.out component).property
  exact property

/-- Selected components inject into the predicate carrier. -/
theorem q1213_component_atoms_count_le (M : RawIncidence) (S : Finset M.Atom)
    (P : M.BondComponent S → Prop) :
    M.bondComponentNumber (q1213ComponentAtoms M S P) ≤ Nat.card {component // P component} := by
  let incl := M.forestUnionInclComponent (q1213_component_atoms_subset M S P)
  have injective := M.b1213InclComponent_injective (q1213_component_atoms_subset M S P)
    (q1213_component_atoms_closed M S P)
  rw [M.b1213BondComponentNumber_eq]
  exact Nat.card_le_card_of_injective
    (fun component => (⟨incl component, q1213_component_atoms_owner_property M S P component⟩ :
      {component // P component}))
    (fun first second equal => injective (congrArg Subtype.val equal))

/-- A crossing-line witness of the containing component is a witness in
the SAME selected component, since its complete atom set is unchanged. -/
theorem q1213_component_atoms_meetsLine (M : RawIncidence) (S : Finset M.Atom)
    (P : M.BondComponent S → Prop) (component : M.BondComponent (q1213ComponentAtoms M S P))
    (line : M.Line)
    (meets : M.tr129ComponentMeetsLine S
      (M.forestUnionInclComponent (q1213_component_atoms_subset M S P) component) line) :
    M.LineIntersectsAtomSet (M.componentOfClass (q1213ComponentAtoms M S P) component) line := by
  obtain ⟨atom, owner, onLine⟩ := meets
  refine ⟨atom.val, ?_, onLine⟩
  rw [← M.b1213ComponentOfClass_incl (q1213_component_atoms_subset M S P)
    (q1213_component_atoms_closed M S P)]
  exact (M.mem_componentOfClass S _ atom.val).mpr ⟨atom.property, owner⟩

end Boltzmann.HardSphere
