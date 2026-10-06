module

public import Boltzmann.HardSphere.Equation571InitialGainForest
public import Boltzmann.Combinatorics.FiniteMultigraphForestReflection

/-!
# The existing link forest inside a corrected initial forest

Restricting the vertex carrier to the non-isolated labels retains every
original edge exactly once. The result is the old no-isolated forest used
by the first-piece attachment. No new graph, support, or forest hypothesis
is imposed on the corrected source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation571InitialGainForest

open Boltzmann.Combinatorics

noncomputable section

/-- The actual labels incident to an initial link. -/
def linkSupport {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0) : Finset ℕ :=
  H0 \ forest.gainSet

private theorem incident_mem_linkSupport {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) (edge : forest.Edge)
    (label : ℕ) (incident : label ∈ Sym2.map Subtype.val edge.1) :
    label ∈ forest.linkSupport := by
  classical
  obtain ⟨vertex, _, naming⟩ := Sym2.mem_map.mp incident
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · exact naming ▸ vertex.2
  · intro gain
    exact ((mem_gainSet_iff forest label).mp gain).2 ⟨edge, incident⟩

private def restrictedPair {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0)
    (edge : forest.Edge) : Sym2 (Equation571InitialVertex forest.linkSupport) :=
  (Sym2.map Subtype.val edge.1).attachWith (incident_mem_linkSupport forest edge)

private theorem restrictedPair_map {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) (edge : forest.Edge) :
    Sym2.map Subtype.val (restrictedPair forest edge) = Sym2.map Subtype.val edge.1 :=
  Sym2.attachWith_map_subtypeVal _

private theorem restrictedPair_injective {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) : Function.Injective (restrictedPair forest) := by
  intro first second equal
  have names := congrArg (Sym2.map Subtype.val) equal
  rw [restrictedPair_map, restrictedPair_map] at names
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective names)

private def linkPairs {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0) :
    Finset (Sym2 (Equation571InitialVertex forest.linkSupport)) := by
  classical
  exact Finset.univ.image (restrictedPair forest)

private def restrictedEdgeEquiv {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0) :
    forest.Edge ≃ {pair // pair ∈ linkPairs forest} := by
  classical
  apply Equiv.ofBijective
    (fun edge => ⟨restrictedPair forest edge,
      Finset.mem_image.mpr ⟨edge, Finset.mem_univ _, rfl⟩⟩)
  constructor
  · intro first second equal
    exact restrictedPair_injective forest (congrArg Subtype.val equal)
  · intro pair
    obtain ⟨edge, _, equal⟩ := Finset.mem_image.mp pair.2
    exact ⟨edge, Subtype.ext equal⟩

private def supportEmbedding {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0) :
    Equation571InitialVertex forest.linkSupport ↪ Equation571InitialVertex H0 where
  toFun vertex := ⟨vertex.1, (Finset.mem_sdiff.mp vertex.2).1⟩
  inj' := by
    intro first second equal
    exact Subtype.ext (congrArg
      (fun vertex : Equation571InitialVertex H0 => vertex.1) equal)

private theorem linkPairs_forest {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) :
    (equation571InitialPairGraph (linkPairs forest)).IsForest := by
  classical
  apply FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv_reverse
    (equation571InitialPairGraph (linkPairs forest))
    (equation571InitialPairGraph forest.pairs)
    (supportEmbedding forest) (restrictedEdgeEquiv forest).symm
    _ forest.forest
  intro edge
  apply Sym2.map.injective Subtype.val_injective
  have names : Sym2.map Subtype.val ((restrictedEdgeEquiv forest).symm edge).1 =
      Sym2.map Subtype.val edge.1 :=
    (restrictedPair_map forest ((restrictedEdgeEquiv forest).symm edge)).symm.trans
      (congrArg (fun pair => Sym2.map Subtype.val pair.1)
        ((restrictedEdgeEquiv forest).apply_symm_apply edge))
  change Sym2.map Subtype.val ((restrictedEdgeEquiv forest).symm edge).1 =
    Sym2.map Subtype.val (Sym2.map (supportEmbedding forest) edge.1)
  rw [Sym2.map_map]
  exact names

private theorem linkPairs_fullSupport {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0)
    (vertex : Equation571InitialVertex forest.linkSupport) :
    ∃ pair ∈ linkPairs forest, vertex ∈ pair := by
  classical
  have original : ∃ edge : forest.Edge, vertex.1 ∈ Sym2.map Subtype.val edge.1 := by
    by_contra absent
    have member := Finset.mem_sdiff.mp vertex.2
    exact member.2 ((mem_gainSet_iff forest vertex.1).mpr ⟨member.1, absent⟩)
  obtain ⟨edge, incident⟩ := original
  refine ⟨restrictedPair forest edge,
    Finset.mem_image.mpr ⟨edge, Finset.mem_univ _, rfl⟩, ?_⟩
  have restrictedIncident : vertex.1 ∈ Sym2.map Subtype.val (restrictedPair forest edge) :=
    (restrictedPair_map forest edge).symm ▸ incident
  obtain ⟨restricted, member, naming⟩ := Sym2.mem_map.mp restrictedIncident
  have equal : restricted = vertex := Subtype.ext naming
  exact equal ▸ member

/-- The old no-isolated initial forest on exactly the genuine link support. -/
def linkForest {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0) :
    Equation571InitialForestSummand forest.linkSupport where
  pairs := linkPairs forest
  forest := linkPairs_forest forest
  fullSupport := linkPairs_fullSupport forest

/-- Restriction removes only isolated vertices, never an original edge. -/
def linkEdgeEquiv {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0) :
    forest.Edge ≃ forest.linkForest.Edge :=
  restrictedEdgeEquiv forest

/-- The same unordered natural-label endpoints after support restriction.
This is the reader used to retain every original edge factor. -/
theorem linkEdgeEquiv_labelPair {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) (edge : forest.Edge) :
    Sym2.map Subtype.val (forest.linkEdgeEquiv edge).1 =
      Sym2.map Subtype.val edge.1 :=
  restrictedPair_map forest edge

end
end Boltzmann.HardSphere.Equation571InitialGainForest
