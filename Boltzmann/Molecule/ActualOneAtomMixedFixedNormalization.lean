module

public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates
public import Boltzmann.Molecule.ActualOneAtomMixedOFixedSource

/-!
# Exact original normalization for a mixed two-fixed one-atom carrier


Locked Definition8.11(1) and Proposition9.1(1), printed71 and75--76.
For the literal original fixed pair TOP0/BOTTOM1, the bottom shape gives
four edges and the two distinct fixed labels give precisely two stars.
The integer exponent in (7.6) is therefore zero. No edge is reflagged,
no fixed-end symmetry or independent measure identity is assumed, and
the actual epsilon factor is one even at zero epsilon in every dimension.

The counting fact is kind-independent. Its intended O application uses
the separate genuine mixed-fixed source identity; it does not assert an
elementary mixed C case, erase isolated empty components elsewhere, or
claim unrestricted Delta/physical-operator correspondence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneAtomMixedFixedNormalization

open Classical

noncomputable section

/-- Original mixed fixed labels, not a relabeled all-bottom carrier,
give the literal factor one for the one-atom associated integral. -/
theorem associatedEpsilonFactor_eq_one
    {M : RawIncidence} {d : ℕ} (atom : M.Atom)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations atom).bottomEdgeAtSlot 0 ∨
      edge = (presentations atom).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations atom).topEdgeAtSlot 0 ∨
      edge = (presentations atom).bottomEdgeAtSlot 1)
    (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d M epsilon = 1 := by
  let p := presentations atom
  have bottomMem (slot : Fin 2) : M.IsBottomEnd (p.bottomEdgeAtSlot slot) := by
    apply (bottom_shape _).mpr
    fin_cases slot
    · exact Or.inl rfl
    · exact Or.inr rfl
  let bottomEquiv : Fin 2 ≃ M.BottomEnd := Equiv.ofBijective
    (fun slot => ⟨p.bottomEdgeAtSlot slot, bottomMem slot⟩)
    ⟨by
      intro a b equal
      exact p.bottomEdgeAtSlot_injective hpath (congrArg Subtype.val equal), by
      intro edge
      rcases (bottom_shape edge.1).mp edge.2 with first | second
      · exact ⟨0, Subtype.ext first.symm⟩
      · exact ⟨1, Subtype.ext second.symm⟩⟩
  have bottoms : Nat.card M.BottomEnd = 2 := by
    rw [← Nat.card_congr bottomEquiv, Nat.card_fin]
  have atoms : Nat.card M.Atom = 1 := by
    simpa only [Nat.card_eq_fintype_card] using (Identity.card (kind := .atom)).trans one
  have edges : Fintype.card M.Edge = 4 := by
    rw [← Nat.card_eq_fintype_card,
      ← Nat.card_congr (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
        hpath presentations), Nat.card_sum, Nat.card_prod, Nat.card_fin, bottoms, atoms]
  have different : p.topEdgeAtSlot 0 ≠ p.bottomEdgeAtSlot 1 :=
    ActualOneAtomMixedOFixedSource.top_zero_ne_bottom_one hpath p fixed_shape
  have fixedSet : M.fixedEndEdges = {p.topEdgeAtSlot 0, p.bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [Finset.mem_insert, Finset.mem_singleton] using fixed_shape edge
  have fixedCount : M.fixedEndEdges.card = 2 := by
    rw [fixedSet, Finset.card_pair different]
  have partition : M.starEdges.card + M.fixedEndEdges.card = Fintype.card M.Edge := by
    rw [← Finset.card_union_of_disjoint (disjoint_starEdges_fixedEndEdges M),
      starEdges_union_fixedEndEdges, RawIncidence.edgeFinset, Finset.card_univ]
  have stars : M.starEdges.card = 2 := by omega
  have atomNumber : M.atomNumber = 1 := M.atomNumber_eq_atomCount.trans one
  simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
    stars, atomNumber]
  norm_num

end

end Boltzmann.Molecule.ActualOneAtomMixedFixedNormalization
