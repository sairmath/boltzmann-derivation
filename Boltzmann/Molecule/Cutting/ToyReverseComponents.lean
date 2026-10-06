module

public import Boltzmann.Molecule.Cutting.ToyDownTransport
public import Boltzmann.Molecule.Cutting.ToyComponentCarriers

/-!
# Original component identities under the DOWN control reversal

Reversing directions preserves the undirected adjacency relation pointwise.
The induced quotient equivalence fixes every underlying atom. Consequently
it preserves each component's atom carrier and its pointwise degree-four
condition. This does not reverse the actual cutting output molecules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Direction reversal preserves each original connectivity relation. -/
theorem toyReverse_sameBondComponentWithin (M : RawIncidence) (A : Finset M.Atom)
    (a b : M.AtomIn A) :
    M.toyReverse.SameBondComponentWithin A a b ↔ M.SameBondComponentWithin A a b := by
  rw [← M.toyReverse.bondSimpleGraph_reachable_iff,
    ← M.bondSimpleGraph_reachable_iff, M.toyReverse_bondSimpleGraph]

/-- The component map is induced by the identity on original atoms and
the proved connectivity equivalence, never by cardinality equality. -/
def toyReverse_bondComponentEquiv (M : RawIncidence) (A : Finset M.Atom) :
    M.toyReverse.BondComponent A ≃ M.BondComponent A :=
  Quotient.congr (Equiv.refl _) fun a b => M.toyReverse_sameBondComponentWithin A a b

/-- The component equivalence fixes the original atom naming. -/
theorem toyReverse_bondComponentEquiv_atom (M : RawIncidence) (A : Finset M.Atom)
    (a : M.AtomIn A) :
    M.toyReverse_bondComponentEquiv A (M.toyReverse.atomBondComponent A a) =
      M.atomBondComponent A a := rfl

/-- Corresponding reversed and original components contain exactly the
same original atoms. -/
theorem toyReverse_bondComponentAtoms (M : RawIncidence) (A : Finset M.Atom)
    (c : M.toyReverse.BondComponent A) :
    M.toyReverse.toyBondComponentAtoms A c =
      M.toyBondComponentAtoms A (M.toyReverse_bondComponentEquiv A c) := by
  ext a
  by_cases ha : a ∈ A
  · rw [M.toyReverse.toy_mem_bondComponentAtoms A c ⟨a, ha⟩,
      M.toy_mem_bondComponentAtoms A _ ⟨a, ha⟩]
    constructor
    · intro h
      exact congrArg (M.toyReverse_bondComponentEquiv A) h
    · intro h
      exact (M.toyReverse_bondComponentEquiv A).injective h
  · exact iff_of_false (fun h => ha (M.toyReverse.toyBondComponentAtoms_subset A c h))
      (fun h => ha (M.toyBondComponentAtoms_subset A _ h))

/-- The full-component filter has equal cardinality under the explicit
atom-preserving component equivalence. Fullness is checked at each atom. -/
theorem toyReverse_full_bondComponent_count (M : RawIncidence) (hC : M.IsCMolecule)
    (A : Finset M.Atom) :
    (Finset.univ.filter (fun c : M.toyReverse.BondComponent A =>
      ∀ a ∈ M.toyReverse.toyBondComponentAtoms A c,
        M.toyReverse.degreeIn Finset.univ a = 4)).card =
      (Finset.univ.filter (fun c : M.BondComponent A =>
        ∀ a ∈ M.toyBondComponentAtoms A c, M.degreeIn Finset.univ a = 4)).card := by
  apply Finset.card_equiv (M.toyReverse_bondComponentEquiv A)
  intro c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    M.toyReverse_bondComponentAtoms, M.toyReverse_degreeIn hC]

end
end Boltzmann.Molecule.RawIncidence
