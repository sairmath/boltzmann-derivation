module

public import Boltzmann.HardSphere.Equation571InitialForestUniqueness

/-!
# Quantitative counting of literal initial-forest summands

Source: the full-support forest after equation (5.71), printed page 54,
its use in (5.87), printed page 57, and Proposition 7.2, proof part 4,
printed page 63 of the locked arXiv:2408.07818v3 paper. The complete
Proposition-7.2 context on printed pages 62--64 is retained: this module
counts only the literal initial forest on a FIXED set H0, not the choice
of H0, layer molecules, root labels, matchings, or the complete molecule.

The carrier is the existing Equation571InitialForestSummand, with actual
unordered pairs and its original multigraph forest and full-support clauses.
The canonical multigraph forest map supplies a parent function: component
roots point to themselves and every other vertex points to its chosen
distance-decreasing neighbor. Surjectivity of the ACTUAL forest map proves
that the non-fixed parent arrows recover every literal pair. No simple-graph
replacement, assumed encoding injectivity, or counting premise is used.

The resulting bound is |H0|^|H0|. It includes H0 empty, using 0^0 = 1,
without asserting that every nonempty H0 admits a full-support forest.
This is the initial-link factor of Proposition 7.2, not Proposition 7.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation571InitialForestSummand

open Boltzmann.Combinatorics

noncomputable section

/-- The existing distance-decreasing forest orientation, encoded on the
literal vertex carrier. Roots are precisely the fixed points. -/
def parentCode {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0) :
    Equation571InitialVertex H0 → Equation571InitialVertex H0 := fun vertex =>
  let G := equation571InitialPairGraph forest.pairs
  if hroot : vertex = G.vertexComponentRepresentative vertex then vertex
  else (G.edgeDescent vertex hroot).neighbor

private theorem parentCode_ne_of_nonrepresentative
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (vertex : Equation571InitialVertex H0)
    (hroot : vertex ≠
      (equation571InitialPairGraph forest.pairs).vertexComponentRepresentative vertex) :
    forest.parentCode vertex ≠ vertex := by
  simp only [parentCode, dite_eq_right hroot]
  exact ((equation571InitialPairGraph forest.pairs).edgeDescent vertex hroot).adjacent.ne.symm

/-- The complete literal pair set is recovered from the non-fixed parent
arrows. Surjectivity of the original forest map accounts for EVERY edge. -/
theorem mem_pairs_iff_parentCode
    {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0)
    (pair : Sym2 (Equation571InitialVertex H0)) :
    pair ∈ forest.pairs ↔
      ∃ vertex, forest.parentCode vertex ≠ vertex ∧
        Sym2.mk vertex (forest.parentCode vertex) = pair := by
  let G := equation571InitialPairGraph forest.pairs
  constructor
  · intro belongs
    obtain ⟨vertex, mapping⟩ := forest.forest.2
      (Sum.inl (⟨pair, belongs⟩ : forest.Edge))
    by_cases hroot : vertex =
        (equation571InitialPairGraph forest.pairs).vertexComponentRepresentative vertex
    · rw [G.rootedForestMap_of_representative vertex hroot] at mapping
      cases mapping
    · rw [G.rootedForestMap_of_nonrepresentative vertex hroot] at mapping
      have edgeEqual := Sum.inl.inj mapping
      refine ⟨vertex, forest.parentCode_ne_of_nonrepresentative vertex hroot, ?_⟩
      have connects := (G.edgeDescent vertex hroot).connects
      change (G.edgeDescent vertex hroot).edge.1 =
        Sym2.mk vertex (G.edgeDescent vertex hroot).neighbor at connects
      have pairEqual : (G.edgeDescent vertex hroot).edge.1 = pair :=
        congrArg Subtype.val edgeEqual
      simpa only [parentCode, dite_eq_right hroot] using connects.symm.trans pairEqual
  · rintro ⟨vertex, nonfixed, naming⟩
    by_cases hroot : vertex =
        (equation571InitialPairGraph forest.pairs).vertexComponentRepresentative vertex
    · exact (nonfixed (by simp only [parentCode, dite_eq_left hroot])).elim
    · have connects := (G.edgeDescent vertex hroot).connects
      change (G.edgeDescent vertex hroot).edge.1 =
        Sym2.mk vertex (G.edgeDescent vertex hroot).neighbor at connects
      have pairEqual : (G.edgeDescent vertex hroot).edge.1 = pair :=
        connects.trans (by simpa only [parentCode, dite_eq_right hroot] using naming)
      rw [← pairEqual]
      exact (G.edgeDescent vertex hroot).edge.2

/-- Equality of the actual parent functions implies equality of the original
full-support forest summands, without an additional encoding certificate. -/
theorem parentCode_injective {H0 : Finset ℕ} :
    Function.Injective (parentCode (H0 := H0)) := by
  intro first second equal
  apply pairs_injective
  ext pair
  rw [first.mem_pairs_iff_parentCode, second.mem_pairs_iff_parentCode, equal]

/-- The quantitative initial-link factor in Proposition 7.2, part 4:
forests on the fixed literal set H0 number at most |H0|^|H0|.
The empty carrier is included; no positivity or existence premise is added. -/
theorem card_le_card_pow_card (H0 : Finset ℕ) :
    Nat.card (Equation571InitialForestSummand H0) ≤ H0.card ^ H0.card := by
  have bound := Nat.card_le_card_of_injective
    (parentCode (H0 := H0)) parentCode_injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun,
    Equation571InitialVertex, Fintype.card_coe] using bound

end

end Boltzmann.HardSphere.Equation571InitialForestSummand
