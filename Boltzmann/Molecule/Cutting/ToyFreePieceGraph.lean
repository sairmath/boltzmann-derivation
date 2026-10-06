module

public import Boltzmann.Molecule.Cutting.ToyFreePiecePath

/-!
# The free piece has the actual induced source bond graph

The graph isomorphism is the original-atom identity map and its explicit
inverse. It transports the tree assertion only after exact adjacency has
been proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The whole realized atom carrier, identified with its original subset. -/
noncomputable def toyFreePiece_graphAtomEquiv (M : RawIncidence) (A : Finset M.Atom) :
    (M.toyFreePiece A).AtomIn Finset.univ ≃ M.AtomIn A where
  toFun n := M.toyFreeAtomEquiv A n.1
  invFun n := ⟨(M.toyFreeAtomEquiv A).symm n, Finset.mem_univ _⟩
  left_inv n := by
    apply Subtype.ext
    exact (M.toyFreeAtomEquiv A).symm_apply_apply n.1
  right_inv n := (M.toyFreeAtomEquiv A).apply_symm_apply n

/-- Actual adjacency and identity transport for the induced bond graph. -/
noncomputable def toyFreePiece_bondGraphIso (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) (A : Finset M.Atom) :
    (M.toyFreePiece A).bondSimpleGraph Finset.univ ≃g M.bondSimpleGraph A where
  toEquiv := M.toyFreePiece_graphAtomEquiv A
  map_rel_iff' := by
    intro n m
    rw [M.bondSimpleGraph_adj, (M.toyFreePiece A).bondSimpleGraph_adj]
    rw [(M.toyFreePiece_graphAtomEquiv A).injective.ne_iff]
    change (n ≠ m ∧ (M.Parent _ _ ∨ M.Parent _ _)) ↔
      n ≠ m ∧ ((M.toyFreePiece A).Parent n.1 m.1 ∨ (M.toyFreePiece A).Parent m.1 n.1)
    rw [M.toyFreePiece_parent hpath hC A, M.toyFreePiece_parent hpath hC A]
    rfl

theorem toyFreePiece_isTree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom} (htree : (M.bondSimpleGraph A).IsTree) :
    ((M.toyFreePiece A).bondSimpleGraph Finset.univ).IsTree :=
  (M.toyFreePiece_bondGraphIso hpath hC A).isTree_iff.mpr htree

/-- Definition 11.1's no-reverse-parent condition makes the original lower
carrier no-bottom, exactly the condition needed to truncate every line. -/
theorem ToyTwoLayerStructure.lower_noBottom {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho) : M.ToyNoBottom D := by
  intro d hd n hdn
  have hn : n ∈ U ∪ D := hmodel.cover.symm ▸ Finset.mem_univ n
  rcases Finset.mem_union.mp hn with hnU | hnD
  · exact False.elim (hmodel.noReverseParent d hd n hnU hdn)
  · exact hnD

end Boltzmann.Molecule.RawIncidence
