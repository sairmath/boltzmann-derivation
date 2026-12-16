module

public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates

/-!
# Exact normalization with the original fixed ends equal to all top ends

Locked arXiv:2408.07818v3, Proposition9.1(1),
printed75--77 and the two-top-fixed inner atom in (9.26), printed78.

The literal fixed/top shape identifies fixed edges with actual top ends.
The existing original line/top-end bijection and edge decomposition imply
that the number of integrated stars is exactly twice the atom count.
Thus the INTEGER exponent in the original (7.6) prefactor is zero. This
does not identify a backward measure with a forward measure, reverse time,
assume a collision event, or add positivity/singleton/fullness hypotheses.
All dimensions and real epsilon values are retained, including zero.
The argument is valid for arbitrary atom count under the stated shape;
it does not erase empty ends (the shape itself excludes empty fixed ends).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoFixedTopNormalization

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- Literal fixed/top shape proves the actual original normalization is
one, without assuming this scalar or changing the retained source. -/
theorem associatedEpsilonFactor_eq_one
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (fixed_iff_top : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ M.IsTopEnd edge)
    (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d M epsilon = 1 := by
  let fixedEquiv : Definition73FixedEdge M ≃ M.TopEnd :=
    { toFun := fun edge => ⟨edge.1, (fixed_iff_top edge.1).mp edge.2⟩
      invFun := fun edge => ⟨edge.1, (fixed_iff_top edge.1).mpr edge.2⟩
      left_inv := fun edge => by cases edge; rfl
      right_inv := fun edge => by cases edge; rfl }
  have fixedCount : M.fixedEndEdges.card = M.lineCount := by
    calc
      _ = Fintype.card (Definition73FixedEdge M) :=
        by simpa only [← Nat.card_eq_fintype_card] using
          (fintypeCard_definition73FixedEdge M).symm
      _ = Fintype.card M.TopEnd := Fintype.card_congr fixedEquiv
      _ = Fintype.card M.Line :=
        (Fintype.card_congr hpath.lineEnds.lineEquivTopEnd).symm
      _ = M.lineCount := by
        simpa only [← Nat.card_eq_fintype_card] using
          (Identity.card (kind := .line) (count := M.lineCount))
  have partition : M.starEdges.card + M.fixedEndEdges.card = M.edgeCount := by
    rw [← Finset.card_union_of_disjoint (disjoint_starEdges_fixedEndEdges M),
      starEdges_union_fixedEndEdges, M.card_edgeFinset]
  have edgeCount := RawIncidence.edgeCount_eq_lineCount_add_two_mul_atomCount
    hpath presentations
  have stars : M.starEdges.card = 2 * M.atomNumber := by
    rw [M.atomNumber_eq_atomCount]
    omega
  simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
    stars, Nat.cast_mul, Nat.cast_ofNat, sub_self, mul_zero, zpow_zero]

end

end Boltzmann.Molecule.ActualTwoFixedTopNormalization
