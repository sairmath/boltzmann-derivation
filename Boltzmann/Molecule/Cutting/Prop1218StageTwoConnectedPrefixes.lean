module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSelectionGraph

/-!
# Induction through connected finite prefixes

A nonempty connected finite carrier can be grown from one of its vertices.
Every extension adjoins an outside vertex along an edge from the current
carrier, in either orientation. Connectivity always uses paths restricted
to the displayed carrier.

The final theorem is a finite-set induction principle for an arbitrary
proposition. It constructs no molecule execution or cutting trace. Its
intended application computes a whole-state endpoint potential through
virtual singleton deletions without replacing the original execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteMarkedSelection

variable {α : Type*} [DecidableEq α] {r : α → α → Prop}

attribute [local instance] Classical.propDecidable

/-- A nonempty proper prefix of a connected carrier has an edge to an
outside vertex of that same carrier. No symmetry of the relation is
assumed; the edge retains either of its original orientations. -/
theorem p1218_connected_prefix_crossing {A B : Finset α}
    (connected : Connected r A) (subset : B ⊆ A)
    (nonempty : B.Nonempty) (proper : B ≠ A) :
    ∃ b ∈ B, ∃ m ∈ A \ B, r b m ∨ r m b := by
  classical
  obtain ⟨b, hb⟩ := nonempty
  have notSubset : ¬ A ⊆ B := fun reverse =>
    proper (Finset.Subset.antisymm subset reverse)
  obtain ⟨m, hmA, hmB⟩ := Finset.not_subset.mp notSubset
  let inside : Finset {x // x ∈ A} := Finset.univ.filter fun x => x.1 ∈ B
  have member : (⟨b, subset hb⟩ : {x // x ∈ A}) ∈ inside :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have absent : (⟨m, hmA⟩ : {x // x ∈ A}) ∉ inside := by
    intro inPrefix
    exact hmB (Finset.mem_filter.mp inPrefix).2
  obtain ⟨x, hx, y, hy, edge⟩ :=
    exists_boundary (r := fun x y : {z // z ∈ A} => r x.1 y.1)
      connected member absent
  have hyB : y.1 ∉ B := by
    intro inPrefix
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, inPrefix⟩)
  exact ⟨x.1, (Finset.mem_filter.mp hx).2, y.1,
    Finset.mem_sdiff.mpr ⟨y.2, hyB⟩, edge⟩

/-- Adjoining a vertex along an edge preserves connectivity inside the
enlarged carrier. The new vertex need not be outside for this statement. -/
theorem p1218_connected_insert_of_edge {B : Finset α} {b m : α}
    (connected : Connected r B) (member : b ∈ B)
    (edge : r b m ∨ r m b) : Connected r (insert m B) := by
  classical
  have singleton : Connected r ({m} : Finset α) := by
    intro x y
    have equal : x = y := Subtype.ext
      ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
    rw [equal]
    exact Relation.EqvGen.refl _
  have joined := connected_union_of_edge connected singleton member
    (Finset.mem_singleton_self m) edge
  convert joined using 1
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, or_comm]

/-- An arbitrary property holds on a nonempty connected finite carrier if
it holds on its singleton seeds and is preserved by each connected prefix
extension along a crossing edge. The proof decreases the number of
vertices outside the prefix; it assumes no ordering or execution data. -/
theorem p1218_connected_finset_induction {A : Finset α}
    (connected : Connected r A) (nonempty : A.Nonempty)
    (P : Finset α → Prop) (single : ∀ a ∈ A, P {a})
    (extend : ∀ (B : Finset α), B ⊆ A → B.Nonempty → Connected r B →
      ∀ b ∈ B, ∀ m ∈ A \ B, (r b m ∨ r m b) → P B → P (insert m B)) :
    P A := by
  classical
  have finish : ∀ (k : ℕ) (B : Finset α), (A \ B).card = k →
      B ⊆ A → B.Nonempty → Connected r B → P B → P A := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro B size subset nonemptyB connectedB value
        by_cases equal : B = A
        · simpa only [equal] using value
        · obtain ⟨b, hb, m, hm, edge⟩ :=
            p1218_connected_prefix_crossing connected subset nonemptyB equal
          have hmA : m ∈ A := (Finset.mem_sdiff.mp hm).1
          have hmB : m ∉ B := (Finset.mem_sdiff.mp hm).2
          have nextSubset : insert m B ⊆ A :=
            Finset.insert_subset_iff.mpr ⟨hmA, subset⟩
          have nextNonempty : (insert m B).Nonempty :=
            ⟨m, Finset.mem_insert_self m B⟩
          have nextConnected : Connected r (insert m B) :=
            p1218_connected_insert_of_edge connectedB hb edge
          have smaller : (A \ insert m B).card < k := by
            have oldCard := Finset.card_sdiff_add_card_eq_card subset
            have nextCard := Finset.card_sdiff_add_card_eq_card nextSubset
            have inserted := Finset.card_insert_of_notMem hmB
            omega
          exact ih (A \ insert m B).card smaller (insert m B) rfl
            nextSubset nextNonempty nextConnected
            (extend B subset nonemptyB connectedB b hb m hm edge value)
  obtain ⟨a, ha⟩ := nonempty
  have singletonSubset : ({a} : Finset α) ⊆ A := Finset.singleton_subset_iff.mpr ha
  have singletonConnected : Connected r ({a} : Finset α) := by
    intro x y
    have equal : x = y := Subtype.ext
      ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
    rw [equal]
    exact Relation.EqvGen.refl _
  exact finish (A \ {a}).card {a} rfl singletonSubset
    ⟨a, Finset.mem_singleton_self a⟩ singletonConnected (single a ha)

end Boltzmann.Molecule.FiniteMarkedSelection
