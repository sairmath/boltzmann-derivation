module

public import Boltzmann.Molecule.Section10.InitialLinkReplacementFamily
public import Boltzmann.Combinatorics.FiniteMultigraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Literal finite paths for the initial-link replacement

Source: the consecutive enumeration in the proof of Proposition 10.1,
printed page 96. The new links are actual adjacent unordered pairs. This
construction is independent of the old edge identities; it does not claim
that a branching original tree is isomorphic to the new path.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

attribute [local instance] Classical.decEq

/-- Adjacent unordered pairs in the literal order `Fin n`. -/
def initialLinkPathPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.filter (fun i : Fin n => i.val + 1 < n)).attach.image
    (fun i => Sym2.mk i.1 ⟨i.1.val + 1, by
      have belongs := i.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at belongs
      exact belongs⟩)

@[simp] theorem mem_initialLinkPathPairs {n : ℕ} (first second : Fin n) :
    Sym2.mk first second ∈ initialLinkPathPairs n ↔
      first.val + 1 = second.val ∨ second.val + 1 = first.val := by
  classical
  simp only [initialLinkPathPairs, Finset.mem_image]
  constructor
  · rintro ⟨edge, _belongs, equal⟩
    rcases Sym2.eq_iff.mp equal with same | swap
    · have left := congrArg Fin.val same.1
      have right := congrArg Fin.val same.2
      exact Or.inl (by simpa only [← left] using right)
    · have left := congrArg Fin.val swap.1
      have right := congrArg Fin.val swap.2
      exact Or.inr (by simpa only [← left] using right)
  · rintro (forward | backward)
    · let edge : {i : Fin n // i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n)} :=
        ⟨first, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      refine ⟨edge, Finset.mem_attach _ _, ?_⟩
      exact congrArg (Sym2.mk first) (Fin.ext forward)
    · let edge : {i : Fin n // i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n)} :=
        ⟨second, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      refine ⟨edge, Finset.mem_attach _ _, ?_⟩
      exact (congrArg (Sym2.mk second) (Fin.ext backward)).trans Sym2.eq_swap

theorem initialLinkPathPairs_loopFree (n : ℕ) :
    ∀ pair ∈ initialLinkPathPairs n, ¬ pair.IsDiag := by
  intro pair
  induction pair using Sym2.inductionOn with
  | _ first second =>
      rw [mem_initialLinkPathPairs, Sym2.mk_isDiag_iff]
      intro adjacent same
      subst second
      omega

theorem initialLinkPathPairs_degree {n : ℕ} (large : 2 ≤ n) (vertex : Fin n) :
    (initialLinkNeighbors (initialLinkPathPairs n) vertex).card = 1 ∨
      (initialLinkNeighbors (initialLinkPathPairs n) vertex).card = 2 := by
  classical
  by_cases first : vertex.val = 0
  · left
    have neighbors : initialLinkNeighbors (initialLinkPathPairs n) vertex =
        {⟨1, large⟩} := by
      ext neighbor
      simp only [mem_initialLinkNeighbors, mem_initialLinkPathPairs,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [neighbors, Finset.card_singleton]
  · by_cases last : vertex.val + 1 = n
    · left
      have previousBound : vertex.val - 1 < n := by omega
      have neighbors : initialLinkNeighbors (initialLinkPathPairs n) vertex =
          {⟨vertex.val - 1, previousBound⟩} := by
        ext neighbor
        simp only [mem_initialLinkNeighbors, mem_initialLinkPathPairs,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [neighbors, Finset.card_singleton]
    · right
      have previousBound : vertex.val - 1 < n := by omega
      have nextBound : vertex.val + 1 < n := by omega
      have distinct : (⟨vertex.val - 1, previousBound⟩ : Fin n) ≠
          ⟨vertex.val + 1, nextBound⟩ := by
        simp only [ne_eq, Fin.ext_iff]
        omega
      have neighbors : initialLinkNeighbors (initialLinkPathPairs n) vertex =
          {⟨vertex.val - 1, previousBound⟩, ⟨vertex.val + 1, nextBound⟩} := by
        ext neighbor
        simp only [mem_initialLinkNeighbors, mem_initialLinkPathPairs,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [neighbors, Finset.card_pair distinct]

/-- The adjacent links on any ordered supported carrier of size at least
two form a member of the complete, position-independent candidate family. -/
def initialLinkPathReplacement {n : ℕ} (large : 2 ≤ n) :
    InitialLinkReplacement (Fin n) where
  pairs := initialLinkPathPairs n
  loopFree := initialLinkPathPairs_loopFree n
  degree := initialLinkPathPairs_degree large

/-- The new path keeps literal unordered pair identities as edges. -/
def initialLinkPathGraph (n : ℕ) :
    Boltzmann.Combinatorics.FiniteUndirectedMultigraph (Fin n)
      {pair : Sym2 (Fin n) // pair ∈ initialLinkPathPairs n} where
  endpoints edge := edge.1

private theorem exists_initialLinkPathEdgeStart {n : ℕ}
    (edge : {pair : Sym2 (Fin n) // pair ∈ initialLinkPathPairs n}) :
    ∃ start : {i : Fin n // i.val + 1 < n},
      edge.1 = Sym2.mk start.1 ⟨start.1.val + 1, start.2⟩ := by
  obtain ⟨source, _belongs, equal⟩ := Finset.mem_image.mp edge.2
  have bound : source.1.val + 1 < n := (Finset.mem_filter.mp source.2).2
  exact ⟨⟨source.1, bound⟩, equal.symm⟩

private def initialLinkPathEdgeStart {n : ℕ}
    (edge : {pair : Sym2 (Fin n) // pair ∈ initialLinkPathPairs n}) :
    {i : Fin n // i.val + 1 < n} :=
  Classical.choose (exists_initialLinkPathEdgeStart edge)

private theorem initialLinkPathEdgeStart_spec {n : ℕ}
    (edge : {pair : Sym2 (Fin n) // pair ∈ initialLinkPathPairs n}) :
    edge.1 = Sym2.mk (initialLinkPathEdgeStart edge).1
      ⟨(initialLinkPathEdgeStart edge).1.val + 1, (initialLinkPathEdgeStart edge).2⟩ :=
  Classical.choose_spec (exists_initialLinkPathEdgeStart edge)

/-- Consecutive links are a forest with literal identities, witnessed by
the strictly decreasing natural vertex rank. -/
theorem initialLinkPathGraph_isForest (n : ℕ) :
    (initialLinkPathGraph n).IsForest := by
  apply Boltzmann.Combinatorics.FiniteUndirectedMultigraph.isForest_of_rankedCertificate
  refine {
    rank := Fin.val
    edgeParent := fun edge => (initialLinkPathEdgeStart edge).1
    edgeChild := fun edge =>
      ⟨(initialLinkPathEdgeStart edge).1.val + 1, (initialLinkPathEdgeStart edge).2⟩
    connects := initialLinkPathEdgeStart_spec
    rank_decreases := fun _ => Nat.lt_succ_self _
    edgeChild_injective := ?_ }
  intro first second equal
  have starts : (initialLinkPathEdgeStart first).1 =
      (initialLinkPathEdgeStart second).1 := by
    apply Fin.ext
    have values := congrArg Fin.val equal
    exact Nat.add_right_cancel values
  apply Subtype.ext
  rw [initialLinkPathEdgeStart_spec first, initialLinkPathEdgeStart_spec second]
  congr 1

theorem initialLinkPathGraph_simpleGraph (n : ℕ) :
    (initialLinkPathGraph n).simpleGraph = SimpleGraph.pathGraph n := by
  ext first second
  rw [Boltzmann.Combinatorics.FiniteUndirectedMultigraph.simpleGraph_adj,
    SimpleGraph.pathGraph_adj]
  constructor
  · rintro ⟨_distinct, ⟨edge, equal⟩⟩
    change edge.1 = Sym2.mk first second at equal
    apply (mem_initialLinkPathPairs first second).mp
    exact equal ▸ edge.2
  · intro adjacent
    refine ⟨?_, ⟨⟨Sym2.mk first second,
      (mem_initialLinkPathPairs first second).mpr adjacent⟩, rfl⟩⟩
    intro equal
    subst second
    omega

/-- Every two supported vertices lie in the same new path component.
This is a vertex/component fact and does not identify old and new edges. -/
theorem initialLinkPathGraph_sameComponent (n : ℕ) (first second : Fin n) :
    (initialLinkPathGraph n).SameComponent first second := by
  apply ((initialLinkPathGraph n).simpleGraph_reachable_iff first second).mp
  rw [initialLinkPathGraph_simpleGraph]
  exact SimpleGraph.pathGraph_preconnected n first second

end

end Boltzmann.Molecule.Section10
