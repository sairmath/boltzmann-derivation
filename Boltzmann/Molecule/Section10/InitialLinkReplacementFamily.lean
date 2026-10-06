module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The position-independent family in Proposition 10.1

Source: Proposition 10.1 and Remark 10.2, printed pages 95--96 of the
locked arXiv:2408.07818v3 paper. Candidates are literal finite sets of
unordered distinct pairs on the exact supported vertex carrier. Every
vertex has one or two incident pairs. This full candidate family is
independent of positions and includes the empty carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

attribute [local instance] Classical.decEq

variable {V : Type*} [Fintype V]

/-- The literal neighbors of a vertex in an unordered pair set. -/
def initialLinkNeighbors (pairs : Finset (Sym2 V)) (vertex : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun neighbor => Sym2.mk vertex neighbor ∈ pairs)

@[simp] theorem mem_initialLinkNeighbors
    (pairs : Finset (Sym2 V)) (vertex neighbor : V) :
    neighbor ∈ initialLinkNeighbors pairs vertex ↔
      Sym2.mk vertex neighbor ∈ pairs := by
  classical
  simp [initialLinkNeighbors]

/-- All pair sets admitted in equation (10.1), with no positions among the
data. Pair identities are extensional; diagonal pairs are excluded. -/
structure InitialLinkReplacement (V : Type*) [Fintype V] where
  pairs : Finset (Sym2 V)
  loopFree : ∀ pair ∈ pairs, ¬ pair.IsDiag
  degree : ∀ vertex, (initialLinkNeighbors pairs vertex).card = 1 ∨
    (initialLinkNeighbors pairs vertex).card = 2

namespace InitialLinkReplacement

theorem pairs_injective : Function.Injective (pairs (V := V)) := by
  intro first second equal
  cases first
  cases second
  cases equal
  rfl

instance finite : Finite (InitialLinkReplacement V) :=
  Finite.of_injective _ pairs_injective

instance fintype : Fintype (InitialLinkReplacement V) := Fintype.ofFinite _

private theorem exists_neighbor_slots (candidate : InitialLinkReplacement V)
    (vertex : V) : ∃ slots : V × V,
      initialLinkNeighbors candidate.pairs vertex = {slots.1, slots.2} := by
  classical
  rcases candidate.degree vertex with one | two
  · obtain ⟨neighbor, equal⟩ := Finset.card_eq_one.mp one
    exact ⟨(neighbor, neighbor), by simpa using equal⟩
  · obtain ⟨first, second, _distinct, equal⟩ := Finset.card_eq_two.mp two
    exact ⟨(first, second), equal⟩

/-- A two-slot code for each actual neighbor set; a singleton repeats its
unique neighbor. The code is derived, not assumed injective. -/
def neighborCode (candidate : InitialLinkReplacement V) : V → V × V :=
  fun vertex => Classical.choose (candidate.exists_neighbor_slots vertex)

theorem neighbors_eq_code (candidate : InitialLinkReplacement V) (vertex : V) :
    initialLinkNeighbors candidate.pairs vertex =
      {(candidate.neighborCode vertex).1, (candidate.neighborCode vertex).2} :=
  Classical.choose_spec (candidate.exists_neighbor_slots vertex)

theorem neighborCode_injective : Function.Injective (neighborCode (V := V)) := by
  intro first second equal
  apply pairs_injective
  ext pair
  induction pair using Sym2.inductionOn with
  | _ left right =>
      rw [← mem_initialLinkNeighbors first.pairs left right,
        ← mem_initialLinkNeighbors second.pairs left right,
        first.neighbors_eq_code, second.neighbors_eq_code, equal]

/-- An explicit count before factorial absorption. Empty support gives the
correct value `0 ^ 0 = 1`. -/
theorem card_le_pow :
    Fintype.card (InitialLinkReplacement V) ≤
      Fintype.card V ^ (2 * Fintype.card V) := by
  have bound := Fintype.card_le_of_injective _ (neighborCode_injective (V := V))
  simpa only [Fintype.card_fun, Fintype.card_prod, ← pow_two, ← pow_mul] using bound

/-- Remark 10.2 holds with the universal constant `C = 3` for the entire
printed candidate family, not only its path-forest subfamily. -/
theorem card_le_factorial :
    Fintype.card (InitialLinkReplacement V) ≤ (3 * Fintype.card V).factorial := by
  let n := Fintype.card V
  have powerBound : n ^ (2 * n) ≤ (n + 1) ^ (2 * n) :=
    Nat.pow_le_pow_left (Nat.le_succ n) _
  have factorialBound := @Nat.factorial_mul_pow_le_factorial n (2 * n)
  have multiplier : 1 ≤ n.factorial := Nat.factorial_pos n
  calc
    Fintype.card (InitialLinkReplacement V) ≤ n ^ (2 * n) := card_le_pow
    _ ≤ (n + 1) ^ (2 * n) := powerBound
    _ ≤ n.factorial * (n + 1) ^ (2 * n) := by
      simpa only [one_mul] using Nat.mul_le_mul_right ((n + 1) ^ (2 * n)) multiplier
    _ ≤ (3 * n).factorial := by
      simpa only [show n + 2 * n = 3 * n by omega] using factorialBound

/-- Each vertex is incident to a genuine non-loop pair, so a nonempty
candidate carrier must contain at least two vertices. -/
theorem exists_other (candidate : InitialLinkReplacement V) (vertex : V) :
    ∃ other : V, other ≠ vertex ∧ Sym2.mk vertex other ∈ candidate.pairs := by
  have positive : 0 < (initialLinkNeighbors candidate.pairs vertex).card := by
    rcases candidate.degree vertex with one | two <;> omega
  obtain ⟨other, belongs⟩ := Finset.card_pos.mp positive
  have edge := (mem_initialLinkNeighbors candidate.pairs vertex other).mp belongs
  refine ⟨other, ?_, edge⟩
  intro equal
  subst other
  exact candidate.loopFree _ edge (Sym2.mk_isDiag_iff.mpr rfl)

theorem no_singleton (candidate : InitialLinkReplacement V) : Fintype.card V ≠ 1 := by
  intro one
  obtain ⟨vertex, unique⟩ := Fintype.card_eq_one_iff.mp one
  obtain ⟨other, distinct, _edge⟩ := candidate.exists_other vertex
  exact distinct (unique other)

/-- The empty supported carrier has its empty replacement, with no hidden
positive-cardinality assumption. -/
def empty [IsEmpty V] : InitialLinkReplacement V where
  pairs := ∅
  loopFree := by simp
  degree vertex := isEmptyElim vertex

/-- Neighbor degree is precisely the number of literal incident unordered
pairs. Thus the candidate predicate has the paper's incidence meaning. -/
theorem incidentPairs_card (candidate : InitialLinkReplacement V) (vertex : V) :
    (candidate.pairs.filter (fun pair => vertex ∈ pair)).card =
      (initialLinkNeighbors candidate.pairs vertex).card := by
  classical
  have image : (initialLinkNeighbors candidate.pairs vertex).image (Sym2.mk vertex) =
      candidate.pairs.filter (fun pair => vertex ∈ pair) := by
    ext pair
    constructor
    · rintro belongs
      obtain ⟨neighbor, incident, rfl⟩ := Finset.mem_image.mp belongs
      exact Finset.mem_filter.mpr
        ⟨(mem_initialLinkNeighbors _ _ _).mp incident, Sym2.mem_mk_left _ _⟩
    · rintro belongs
      obtain ⟨edge, incident⟩ := Finset.mem_filter.mp belongs
      obtain ⟨neighbor, rfl⟩ := Sym2.mem_iff_exists.mp incident
      exact Finset.mem_image.mpr
        ⟨neighbor, (mem_initialLinkNeighbors _ _ _).mpr edge, rfl⟩
  rw [← image, Finset.card_image_of_injective]
  exact (Sym2.mkEmbedding vertex).injective

theorem incidentPairs_degree (candidate : InitialLinkReplacement V) (vertex : V) :
    (candidate.pairs.filter (fun pair => vertex ∈ pair)).card = 1 ∨
      (candidate.pairs.filter (fun pair => vertex ∈ pair)).card = 2 := by
  rw [candidate.incidentPairs_card]
  exact candidate.degree vertex

/-- Erasing exact-support witnesses into any ambient carrier changes no
literal pair identity and preserves all incident-pair degrees. -/
theorem mapped_incidentPairs_card {W : Type*} (candidate : InitialLinkReplacement V)
    (embedding : V ↪ W) (vertex : V) :
    ((candidate.pairs.image (Sym2.map embedding)).filter
      (fun pair => embedding vertex ∈ pair)).card =
        (candidate.pairs.filter (fun pair => vertex ∈ pair)).card := by
  classical
  have image : (candidate.pairs.image (Sym2.map embedding)).filter
      (fun pair => embedding vertex ∈ pair) =
      (candidate.pairs.filter (fun pair => vertex ∈ pair)).image (Sym2.map embedding) := by
    ext pair
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨source, belongs, rfl⟩, incident⟩
      obtain ⟨sourceVertex, sourceIncident, equal⟩ := Sym2.mem_map.mp incident
      exact ⟨source, ⟨belongs, embedding.injective equal ▸ sourceIncident⟩, rfl⟩
    · rintro ⟨source, ⟨belongs, incident⟩, rfl⟩
      exact ⟨⟨source, belongs, rfl⟩, Sym2.mem_map.mpr ⟨vertex, incident, rfl⟩⟩
  rw [image, Finset.card_image_of_injective]
  exact Sym2.map.injective embedding.injective

/-- No unsupported ambient vertex is introduced by the replacement. -/
theorem mem_mapped_pair_support {W : Type*} (candidate : InitialLinkReplacement V)
    (embedding : V ↪ W) {pair : Sym2 W}
    (belongs : pair ∈ candidate.pairs.image (Sym2.map embedding))
    {vertex : W} (incident : vertex ∈ pair) : vertex ∈ Set.range embedding := by
  classical
  obtain ⟨source, _belongs, rfl⟩ := Finset.mem_image.mp belongs
  obtain ⟨sourceVertex, _incident, equal⟩ := Sym2.mem_map.mp incident
  exact ⟨sourceVertex, equal⟩

end InitialLinkReplacement

end

end Boltzmann.Molecule.Section10
