module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialCarriers

/-!
# Section 11: exact component carriers under closed restriction

The inclusion preserves the actual atoms connected to each retained atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A neighbor-closed carrier contains every atom connected to one of its atoms. -/
theorem toy_sameBondComponent_closed_membership (M : RawIncidence)
    {S T : Finset M.Atom}
    (hclosed : ∀ a ∈ T, ∀ b ∈ S, M.BondAdjacent a b → b ∈ T)
    {a b : M.AtomIn S} (hab : M.SameBondComponentWithin S a b) :
    a.1 ∈ T ↔ b.1 ∈ T := by
  induction hab with
  | rel a b hab =>
      exact ⟨fun ha => hclosed a.1 ha b.1 b.2 hab,
        fun hb => hclosed b.1 hb a.1 a.2 (M.bondAdjacent_symm hab)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Restricting to whole components preserves the exact component atom carrier. -/
theorem toyBondComponentAtoms_restrict_closed (M : RawIncidence)
    {S T : Finset M.Atom} (hTS : T ⊆ S)
    (hclosed : ∀ a ∈ T, ∀ b ∈ S, M.BondAdjacent a b → b ∈ T)
    (n : M.AtomIn T) :
    M.toyBondComponentAtoms T (M.atomBondComponent T n) =
      M.toyBondComponentAtoms S (M.atomBondComponent S ⟨n.1, hTS n.2⟩) := by
  ext a
  constructor
  · intro ha
    have haT := M.toyBondComponentAtoms_subset _ _ ha
    have heq := (M.toy_mem_bondComponentAtoms T _ ⟨a, haT⟩).mp ha
    exact (M.toy_mem_bondComponentAtoms S _ ⟨a, hTS haT⟩).mpr
      ((M.bondComponentMk_eq_iff S _ _).mpr
        (toy_sameBondComponent_mono hTS ((M.bondComponentMk_eq_iff T _ _).mp heq)))
  · intro ha
    have haS := M.toyBondComponentAtoms_subset _ _ ha
    have heq := (M.toy_mem_bondComponentAtoms S _ ⟨a, haS⟩).mp ha
    have hpath := (M.bondComponentMk_eq_iff S _ _).mp heq
    have haT := (M.toy_sameBondComponent_closed_membership hclosed hpath).mpr n.2
    exact (M.toy_mem_bondComponentAtoms T _ ⟨a, haT⟩).mpr
      ((M.bondComponentMk_eq_iff T _ _).mpr
        (M.toy_sameBondComponent_restrict_closed hclosed hpath haT n.2))

end Boltzmann.Molecule.RawIncidence
