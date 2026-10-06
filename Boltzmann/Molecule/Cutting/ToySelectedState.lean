module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialCarriers

/-!
# Cutting-state transport to a union of whole components

Removing other whole components preserves the selected atoms' port forms.
The proof examines each port and its actual cut-neighbor witness; no
pointwise assertion is recovered from a total degree equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A single component carrier agrees with selecting its singleton family
of existing component identities. -/
theorem toyBondComponentAtoms_eq_selected (M : RawIncidence) (R : Finset M.Atom)
    (c : M.BondComponent R) :
    M.toyBondComponentAtoms R c = M.toySelectedComponentAtoms R {c} := by
  ext n
  by_cases hn : n ∈ R
  · rw [M.toy_mem_bondComponentAtoms R c ⟨n, hn⟩,
      M.mem_toySelectedComponentAtoms R {c} ⟨n, hn⟩, Finset.mem_singleton]
  · have hleft : n ∉ M.toyBondComponentAtoms R c := fun h => hn (M.toyBondComponentAtoms_subset R c h)
    have hright : n ∉ M.toySelectedComponentAtoms R {c} := fun h => hn (M.toySelectedComponentAtoms_subset R {c} h)
    simp only [hleft, hright]

/-- A non-fixed port at a retained atom cannot become fixed when only
other whole components are removed. -/
theorem toy_selected_port_not_fixed (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (R : Finset M.Atom) (C : Finset (M.BondComponent R))
    {p : M.Port} (hp : M.portAtom p ∈ M.toySelectedComponentAtoms R C)
    (hold : M.portForm R p ≠ .nonemptyEnd .fixed) :
    M.portForm (M.toySelectedComponentAtoms R C) p ≠ .nonemptyEnd .fixed := by
  let T := M.toySelectedComponentAtoms R C
  have hTR : T ⊆ R := M.toySelectedComponentAtoms_subset R C
  have heq : R \ (R \ T) = T := by
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro ha
      exact ⟨hTR ha, fun h => h.2 ha⟩
  intro hnew
  have hq : M.portAtom p ∈ R \ (R \ T) := heq.symm ▸ hp
  have hfixed : p ∈ M.newlyFixedPortsAt R (R \ (R \ T)) (M.portAtom p) :=
    (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, hold, heq.symm ▸ hnew⟩
  obtain ⟨a, ha, hadj, _⟩ := M.toy_newlyFixed_cut_neighbor hpath hC hq hfixed
  exact (Finset.mem_sdiff.mp ha).2
    (M.toySelectedComponentAtoms_closed R C hp (Finset.mem_sdiff.mp ha).1
      (M.bondAdjacent_symm hadj))

/-- Every port at a retained atom has exactly the same form after other
whole components are removed. -/
theorem toy_selected_portForm (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (R : Finset M.Atom) (C : Finset (M.BondComponent R))
    {p : M.Port} (hp : M.portAtom p ∈ M.toySelectedComponentAtoms R C) :
    M.portForm (M.toySelectedComponentAtoms R C) p = M.portForm R p := by
  by_cases hold : M.portForm R p = .nonemptyEnd .fixed
  · exact (M.portForm_fixed_mono hpath (M.isRegular_of_isCMolecule hC)
      (M.toySelectedComponentAtoms_subset R C) hp hold).trans hold.symm
  · have hnew := M.toy_selected_port_not_fixed hpath hC R C hp hold
    have hT : M.SegmentIntact (M.toySelectedComponentAtoms R C) (M.portEdge p) := by
      by_contra h
      exact hnew (M.portForm_of_broken_cAtom h (hC _))
    rw [M.portForm_of_intact hT,
      M.portForm_of_intact (hT.mono (M.toySelectedComponentAtoms_subset R C))]

/-- No-top-fixed-end structure transports to the actual selected carrier. -/
theorem toy_selected_noTop (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {R : Finset M.Atom} (hnoTop : M.NoCTopFixedEndIn R R)
    (C : Finset (M.BondComponent R)) :
    M.NoCTopFixedEndIn (M.toySelectedComponentAtoms R C) (M.toySelectedComponentAtoms R C) := by
  intro p hp hkind hside
  exact M.toy_selected_port_not_fixed hpath hC R C hp
    (hnoTop p (M.toySelectedComponentAtoms_subset R C hp) hkind hside)

/-- No-bottom-fixed-end structure has the same exact whole-component transport. -/
theorem toy_selected_noBottom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {R : Finset M.Atom} (hnoBottom : M.NoCBottomFixedEndIn R R)
    (C : Finset (M.BondComponent R)) :
    M.NoCBottomFixedEndIn (M.toySelectedComponentAtoms R C) (M.toySelectedComponentAtoms R C) := by
  intro p hp hkind hside
  exact M.toy_selected_port_not_fixed hpath hC R C hp
    (hnoBottom p (M.toySelectedComponentAtoms_subset R C hp) hkind hside)

end Boltzmann.Molecule.RawIncidence
