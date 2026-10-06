module

public import Boltzmann.Combinatorics.RankedForestAddresses
public import Boltzmann.Combinatorics.SlotTreeFinitePathDomain

/-!
# The exact finite path domains of actual ranked-forest addresses

Source application: Proposition 7.2, proof part 2. Removing any initial
segment of a reverse address reaches another ORIGINAL vertex. Therefore
the forward paths over each root contain every prefix, and the finite
slot-tree reconstruction has exactly that domain. No closure or tree
realization is an extra assumption on the actual forest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate

open Classical
variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
variable {G : FiniteUndirectedMultigraph Vertex Edge}
noncomputable section

/-- Every suffix of a reverse address is realized by an original ancestor. -/
theorem address_suffix_realized (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (removed retained : List (Fin k)) (vertex : Vertex)
    (path : (certificate.address slots vertex).2 = removed ++ retained) :
    ∃ ancestor : Vertex,
      certificate.address slots ancestor = ((certificate.address slots vertex).1, retained) := by
  induction removed generalizing vertex with
  | nil =>
    refine ⟨vertex, ?_⟩
    apply Prod.ext
    · rfl
    · exact path
  | cons slot rest ih =>
    by_cases incoming : ∃ edge : Edge, certificate.edgeChild edge = vertex
    · obtain ⟨edge, rfl⟩ := incoming
      rw [certificate.address_child slots] at path
      have tail := (List.cons.inj path).2
      obtain ⟨ancestor, named⟩ := ih (certificate.edgeParent edge) tail
      refine ⟨ancestor, ?_⟩
      rw [certificate.address_child slots]
      exact named
    · rw [certificate.address_root slots vertex incoming] at path
      cases path

/-- All original forward paths with the displayed root, on the actual
finite vertex carrier. Root names are retained at this intermediate step. -/
def pathDomain (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (root : Vertex) : Finset (List (Fin k)) :=
  (Finset.univ.filter (fun vertex => (certificate.address slots vertex).1 = root)).image
    (fun vertex => (certificate.address slots vertex).2.reverse)

@[simp] theorem mem_pathDomain (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (root : Vertex) (path : List (Fin k)) :
    path ∈ certificate.pathDomain slots root ↔
      ∃ vertex : Vertex, (certificate.address slots vertex).1 = root ∧
        (certificate.address slots vertex).2.reverse = path := by
  simp only [pathDomain, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Prefix closure is proved from the actual parent recursion, not assumed. -/
theorem pathDomain_hasPrefixes (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (root : Vertex) : SlotTree.HasPrefixes (certificate.pathDomain slots root) := by
  intro before after member
  obtain ⟨vertex, vertexRoot, vertexPath⟩ := (certificate.mem_pathDomain slots root _).mp member
  have reversed : (certificate.address slots vertex).2 = after.reverse ++ before.reverse := by
    have equal := congrArg List.reverse vertexPath
    simpa only [List.reverse_reverse, List.reverse_append] using equal
  obtain ⟨ancestor, named⟩ := certificate.address_suffix_realized slots
    after.reverse before.reverse vertex reversed
  apply (certificate.mem_pathDomain slots root before).mpr
  refine ⟨ancestor, ?_, ?_⟩
  · rw [named]
    exact vertexRoot
  · rw [named, List.reverse_reverse]

/-- The path domain is in bijective correspondence with the original
vertices over this root; no two original vertices have the same path. -/
theorem pathDomain_card (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (root : Vertex) :
    (certificate.pathDomain slots root).card =
      (Finset.univ.filter (fun vertex => (certificate.address slots vertex).1 = root)).card := by
  apply Finset.card_image_of_injOn
  intro first firstMember second secondMember same
  apply certificate.address_injective slots
  apply Prod.ext
  · exact (Finset.mem_filter.mp firstMember).2.trans (Finset.mem_filter.mp secondMember).2.symm
  · exact List.reverse_injective same

/-- Actual finite paths construct the entire fixed-slot tree over this root. -/
def slotTree (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (root : Vertex) : SlotTree k :=
  SlotTree.ofPaths (certificate.pathDomain slots root)

/-- The constructed tree contains exactly the original forward paths. -/
theorem slotTree_paths (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k)
    (root : Vertex) :
    (certificate.slotTree slots root).paths = certificate.pathDomain slots root :=
  SlotTree.paths_ofPaths _ (certificate.pathDomain_hasPrefixes slots root)

/-- Every original vertex is counted once across all root trees. Roots
without a vertex fiber contribute an empty tree; isolated vertices contribute
their one genuine node. -/
theorem sum_slotTree_numNodes (certificate : G.RankedForestCertificate) {k : ℕ}
    (slots : ∀ parent : Vertex, {edge : Edge // certificate.edgeParent edge = parent} ↪ Fin k) :
    (∑ root : Vertex, (certificate.slotTree slots root).numNodes) = Fintype.card Vertex := by
  simp_rw [slotTree, SlotTree.numNodes_ofPaths _ (certificate.pathDomain_hasPrefixes slots _),
    certificate.pathDomain_card slots]
  simpa only [Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise
      (f := fun vertex => (certificate.address slots vertex).1)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph.RankedForestCertificate
