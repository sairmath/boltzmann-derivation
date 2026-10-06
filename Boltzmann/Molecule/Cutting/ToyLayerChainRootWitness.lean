module

public import Boltzmann.Molecule.Cutting.ToyLayerChainNumerics

/-!
# Explicit original through-root witnesses in the chain diagnostic

Each of the two lines at the isolated lower atom belongs to the literal
counted crossing carrier and continues through the upper boundary. Every
atom on either line is the same original isolated lower atom. Thus neither
has an upper atom. These are pointwise incidence proofs, independent of the
paired-bond cardinality argument and of any physical realization claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

/-- The original isolated root lines have only their original lower atom. -/
theorem atom_on_isolated_root_iff (n : ℕ) (j : Fin 2) (atom : (raw n).Atom) :
    (raw n).AtomOnLine atom ⟨⟨n + 1 + j.val, by dsimp [raw]; omega⟩⟩ ↔
      atom.val.val = 2 * n := by
  constructor
  · rintro ⟨p, hpa, hline⟩
    have hindex := congrArg (fun a : (raw n).Atom => a.val.val) hpa
    have howner := congrArg (fun line : (raw n).Line => line.val.val) hline
    have hp := p.val.isLt
    have hj := j.isLt
    change p.val.val < 4 * (2 * n + 1) at hp
    change p.val.val / 4 = atom.val.val at hindex
    change ((raw n).lineOfEdge ((raw n).portEdge p)).val.val = n + 1 + j.val at howner
    by_contra hne
    have hregular : p.val.val / 4 < 2 * n := by omega
    have hedge : ((raw n).portEdge p).val.val < 5 * n + 1 := by
      dsimp only [raw]
      split_ifs <;> dsimp <;> omega
    have hsmall : ∀ edge : (raw n).Edge, edge.val.val < 5 * n + 1 →
        ((raw n).lineOfEdge edge).val.val ≤ n := by
      intro edge he
      dsimp only [raw]
      split_ifs <;> dsimp <;> omega
    have hbound := hsmall ((raw n).portEdge p) hedge
    rw [howner] at hbound
    omega
  · intro ha
    have heq : atom = ⟨⟨2 * n, by dsimp [raw]; omega⟩⟩ :=
      Identity.equivFin.injective (Fin.ext ha)
    rw [heq]
    exact bad_on_bad n j.isLt

/-- Neither original isolated root line has an atom in the selected upper
carrier. The conclusion follows atom by atom from its incidence fiber. -/
theorem isolated_root_has_no_upper_atom (n : ℕ) (j : Fin 2) :
    ¬ ∃ atom : (raw n).AtomIn ((layers n).toyUpperAtoms bounds.bottom bounds.top),
      (raw n).AtomOnLine atom.1 ⟨⟨n + 1 + j.val, by dsimp [raw]; omega⟩⟩ := by
  rintro ⟨atom, hline⟩
  have ha := (atom_on_isolated_root_iff n j atom.1).mp hline
  have hu := (mem_upper n atom.1).mp atom.2
  omega

/-- A pointwise witness for each of the two original counted lines missing
an upper atom; both remain genuine root crossings above the selection. -/
theorem isolated_root_counted_without_upper_atom (n : ℕ) (hn : 0 < n) (j : Fin 2) :
    let line : (raw n).Line := ⟨⟨n + 1 + j.val, by dsimp [raw]; omega⟩⟩
    line ∈ (layers n).toyConnectedCrossings (orientation n)
      ((layers n).toyConnectionAtoms bounds.bottom bounds.top)
      ((layers n).linesCrossingAt bounds.bottom) ∧
    line ∈ (layers n).linesCrossingAt bounds.top ∧
    ¬ ∃ atom : (raw n).AtomIn ((layers n).toyUpperAtoms bounds.bottom bounds.top),
      (raw n).AtomOnLine atom.1 line := by
  dsimp only
  refine ⟨?_, ?_, isolated_root_has_no_upper_atom n j⟩
  · rw [connected_crossings n hn]
    exact Finset.mem_univ _
  · apply (cross_top_iff n _).mpr
    exact Or.inr (by dsimp; omega)

end
end Boltzmann.Molecule.ToyLayerChainFixture
