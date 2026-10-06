module

public import Boltzmann.Molecule.Cutting.ToyLayerConnections
public import Boltzmann.Combinatorics.FiniteMultigraphForestReflection

/-!
# A cyclic actual component cannot be contained in an induced forest

Forest restriction uses an actual injection of vertices and edge identities.
The edge equivalence used in reflection is onto the literal image of that
injection, constructed with its original preimages. No equivalence is inferred
from cardinality. A component's forest is obtained directly from these maps,
without inferring individual component properties from a total rank sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Deleting any collection of actual edges preserves the target's ranked
forest certificate on every retained edge. -/
theorem toy_edgeSubgraph_isForest (G : FiniteUndirectedMultigraph Vertex Edge)
    (edges : Finset Edge) (hforest : G.IsForest) : (G.edgeSubgraph edges).IsForest := by
  let certificate := G.rankedForestCertificateOfForest hforest
  apply (G.edgeSubgraph edges).isForest_of_rankedCertificate
  exact {
    rank := certificate.rank
    edgeParent := fun edge => certificate.edgeParent edge.1
    edgeChild := fun edge => certificate.edgeChild edge.1
    connects := fun edge => certificate.connects edge.1
    rank_decreases := fun edge => certificate.rank_decreases edge.1
    edgeChild_injective := fun _ _ h => Subtype.ext (certificate.edgeChild_injective h) }

/-- An actual injective vertex map and injective edge map into a forest
reflect the forest property whenever their endpoint pairs commute. -/
theorem toy_isForest_of_embeddings
    {TargetVertex TargetEdge : Type*} [Fintype TargetVertex] [Fintype TargetEdge]
    (source : FiniteUndirectedMultigraph Vertex Edge)
    (target : FiniteUndirectedMultigraph TargetVertex TargetEdge)
    (vertices : Vertex ↪ TargetVertex) (edges : Edge ↪ TargetEdge)
    (hmap : ∀ edge, target.endpoints (edges edge) = Sym2.map vertices (source.endpoints edge))
    (hforest : target.IsForest) : source.IsForest := by
  classical
  let kept := Finset.univ.image edges
  let map : Edge → ↥kept := fun edge => ⟨edges edge,
    Finset.mem_image.mpr ⟨edge, Finset.mem_univ _, rfl⟩⟩
  have hmapBij : Function.Bijective map := by
    constructor
    · intro a b heq
      exact edges.injective (congrArg Subtype.val heq)
    · rintro ⟨edge, he⟩
      obtain ⟨old, _, hold⟩ := Finset.mem_image.mp he
      exact ⟨old, Subtype.ext hold⟩
  let edgeEquiv := Equiv.ofBijective map hmapBij
  apply isForest_of_vertexEmbedding_edgeEquiv_reverse source (target.edgeSubgraph kept)
    vertices edgeEquiv
  · intro edge
    exact hmap edge
  · exact target.toy_edgeSubgraph_isForest kept hforest

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

noncomputable section

/-- Restricting an actual induced bond forest to a subset of its atoms
preserves the forest, with every original bond identity retained. -/
theorem toy_inducedBondMultigraph_forest_of_subset (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {A D : Finset M.Atom} (hAD : A ⊆ D)
    (hforest : (M.inducedBondMultigraph orientation D).IsForest) :
    (M.inducedBondMultigraph orientation A).IsForest := by
  let vertices : M.AtomIn A ↪ M.AtomIn D :=
    ⟨fun a => ⟨a.1, hAD a.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : M.AtomIn D => a.1) h)⟩
  let edges : M.BondIn orientation A ↪ M.BondIn orientation D :=
    ⟨fun edge => ⟨edge.1, (M.mem_bondsWithin orientation D edge.1).mpr
      ⟨hAD ((M.mem_bondsWithin orientation A edge.1).mp edge.2).1,
        hAD ((M.mem_bondsWithin orientation A edge.1).mp edge.2).2⟩⟩,
      fun _ _ h => Subtype.ext (congrArg (fun e : M.BondIn orientation D => e.1) h)⟩
  exact FiniteUndirectedMultigraph.toy_isForest_of_embeddings
    (M.inducedBondMultigraph orientation A) (M.inducedBondMultigraph orientation D)
    vertices edges (fun _ => rfl) hforest

/-- If every vertex of an actual induced component lies in a forest carrier,
its entire component subgraph is a forest. The component's vertex and bond
maps preserve original identities and literal endpoint pairs. -/
theorem toy_component_forest_of_atoms_in_forest (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A D : Finset M.Atom)
    (hforest : (M.inducedBondMultigraph orientation D).IsForest)
    (component : (M.inducedBondMultigraph orientation A).Component)
    (hinside : ∀ a : M.AtomIn A,
      (M.inducedBondMultigraph orientation A).componentOf a = component → a.1 ∈ D) :
    ((M.inducedBondMultigraph orientation A).componentSubgraph component).IsForest := by
  let G := M.inducedBondMultigraph orientation A
  let vertices : G.ComponentVertex component ↪ M.AtomIn D :=
    ⟨fun a => ⟨a.1.1, hinside a.1 a.2⟩,
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : M.AtomIn D => a.1) h))⟩
  have parentComponent (edge : G.ComponentEdge component) : G.componentOf
      ⟨orientation.parentAtom edge.1.1, ((M.mem_bondsWithin orientation A edge.1.1).mp edge.1.2).1⟩ =
        component :=
    edge.2 _ (Sym2.mem_mk_left _ _)
  have childComponent (edge : G.ComponentEdge component) : G.componentOf
      ⟨orientation.childAtom edge.1.1, ((M.mem_bondsWithin orientation A edge.1.1).mp edge.1.2).2⟩ =
        component :=
    edge.2 _ (Sym2.mem_mk_right _ _)
  let edges : G.ComponentEdge component ↪ M.BondIn orientation D :=
    ⟨fun edge => ⟨edge.1.1, (M.mem_bondsWithin orientation D edge.1.1).mpr
      ⟨hinside _ (parentComponent edge), hinside _ (childComponent edge)⟩⟩,
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun e : M.BondIn orientation D => e.1) h))⟩
  apply FiniteUndirectedMultigraph.toy_isForest_of_embeddings
    (G.componentSubgraph component) (M.inducedBondMultigraph orientation D) vertices edges
  · intro edge
    change Sym2.mk _ _ = Sym2.map vertices
      (Sym2.map (G.toComponentVertex component) (Sym2.mk _ _))
    rw [Sym2.map_mk, Sym2.map_mk,
      G.toComponentVertex_of_mem (parentComponent edge),
      G.toComponentVertex_of_mem (childComponent edge)]
    rfl
  · exact hforest

/-- A component with positive circuit rank has an actual atom outside any
induced forest carrier. In particular this applies to the selected lower
layer, without a component or count certificate as an extra premise. -/
theorem toy_component_cycle_has_atom_outside (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A D : Finset M.Atom)
    (hforest : (M.inducedBondMultigraph orientation D).IsForest)
    (component : (M.inducedBondMultigraph orientation A).Component)
    (hcycle : 0 < ((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank) :
    ∃ a : M.AtomIn A, (M.inducedBondMultigraph orientation A).componentOf a = component ∧
      a.1 ∉ D := by
  classical
  by_contra hn
  have hinside : ∀ a : M.AtomIn A,
      (M.inducedBondMultigraph orientation A).componentOf a = component → a.1 ∈ D := by
    intro a ha
    by_contra hnot
    exact hn ⟨a, ha, hnot⟩
  have hcomp := M.toy_component_forest_of_atoms_in_forest orientation A D hforest component hinside
  have hz := (((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank_eq_zero_iff_isForest).mpr hcomp
  omega

end
end Boltzmann.Molecule.RawIncidence
