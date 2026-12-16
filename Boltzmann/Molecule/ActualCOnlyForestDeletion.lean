module

public import Boltzmann.Molecule.ExactDefinition320
public import Boltzmann.Molecule.Section15FeedbackVertexForest
public import Boltzmann.Molecule.Cutting.Section15Select2RankEmbedding

/-!
# C-only feedback deletion in an actual layer cluster

Locked arXiv:2408.07818v3, Proposition 9.8, printed 93, proof part 3.
For each exact Definition-3.20 layer cluster, choose one C-atom endpoint
of every literal C-skeleton bond omitted by the existing spanning forest.
The chosen original atoms number at most the cluster's actual recollision
number. Deleting them from the actual C-skeleton leaves a forest, with
loops and parallel bond identities retained throughout the proof.

Only C-atoms of the specified original cluster are chosen. In particular
no O-atom is chosen; empty-edge carriers are not changed. The proof uses
the already established spanning-forest construction and graph-embedding
rank comparison, not a new feedback/counting algorithm.

This is the per-cluster C-skeleton step, not a claim that the surviving
original molecule is a forest. Reflection of an original bond cycle to
one of these surviving C-skeletons, using Definition 3.20's auxiliary
cluster-graph condition, is a separate remaining implication.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCOnlyForestDeletion

open Boltzmann.Combinatorics

noncomputable section

/-- Actual per-cluster feedback deletion chooses only original C-atoms,
costs at most the exact cluster recollision number, and leaves the literal
C-skeleton vertex-deletion graph a forest. No original-cycle reflection
or auxiliary cluster-graph forest is assumed or claimed here. -/
theorem exists_C_only_cluster_forest_deletion
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    ∃ removed : Finset data.incidence.Atom,
      (∀ atom ∈ removed,
        ∃ vertex : data.ExactLayerClusterCAtom h layer cluster,
          vertex.1.1.1 = atom) ∧
      (removed.card : ℤ) ≤
        data.exactLayerClusterRecollisionNumber h layer cluster ∧
      (∀ atom, data.incidence.atomKind atom = .O → atom ∉ removed) ∧
      ((data.exactLayerClusterBondMultigraph h layer cluster).vertexDeletion
        (Finset.univ.filter
          (fun vertex : data.ExactLayerClusterCAtom h layer cluster =>
            vertex.1.1.1 ∈ removed))).IsForest := by
  classical
  let G := data.exactLayerClusterBondMultigraph h layer cluster
  let raw : data.ExactLayerClusterCAtom h layer cluster → data.incidence.Atom :=
    fun vertex => vertex.1.1.1
  let removed := G.section15FeedbackEdges.image (fun edge => raw (G.edgeVertex edge))
  let deleted := Finset.univ.filter
    (fun vertex : data.ExactLayerClusterCAtom h layer cluster => raw vertex ∈ removed)
  have selected : ∀ atom ∈ removed,
      ∃ vertex : data.ExactLayerClusterCAtom h layer cluster, raw vertex = atom := by
    intro atom member
    obtain ⟨edge, _, same⟩ := Finset.mem_image.mp member
    exact ⟨G.edgeVertex edge, same⟩
  have count : (removed.card : ℤ) ≤ G.circuitRank := by
    have cardinal := Finset.card_image_le
      (s := G.section15FeedbackEdges) (f := fun edge => raw (G.edgeVertex edge))
    have cardinalInt : (removed.card : ℤ) ≤
        (G.section15FeedbackEdges.card : ℤ) := by
      exact_mod_cast cardinal
    exact cardinalInt.trans_eq G.section15FeedbackEdges_card
  have noO : ∀ atom, data.incidence.atomKind atom = .O → atom ∉ removed := by
    intro atom isO member
    obtain ⟨vertex, same⟩ := selected atom member
    have isC : data.incidence.atomKind atom = .C := by
      rw [← same]
      exact vertex.1.1.2
    have impossible := isO.symm.trans isC
    cases impossible
  have retained : ∀ edge : G.KeptEdge deleted,
      edge.1 ∈ G.section15SpanningForestEdges := by
    intro edge
    by_contra omitted
    have feedback : edge.1 ∈ G.section15FeedbackEdges := by
      simpa only [FiniteUndirectedMultigraph.section15FeedbackEdges,
        Finset.mem_sdiff, Finset.mem_univ, true_and] using omitted
    have chosen : raw (G.edgeVertex edge.1) ∈ removed :=
      Finset.mem_image.mpr ⟨edge.1, feedback, rfl⟩
    have deletedEndpoint : G.edgeVertex edge.1 ∈ deleted :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, chosen⟩
    exact (edge.2 _ (G.edgeVertex_mem edge.1)) deletedEndpoint
  let remaining := G.vertexDeletion deleted
  let forest := G.edgeSubgraph G.section15SpanningForestEdges
  let vertices : FiniteUndirectedMultigraph.KeptVertex deleted ↪
      data.ExactLayerClusterCAtom h layer cluster := {
    toFun := Subtype.val
    inj' := Subtype.val_injective }
  let edges : G.KeptEdge deleted ↪ ↥G.section15SpanningForestEdges := {
    toFun := fun edge => ⟨edge.1, retained edge⟩
    inj' := fun _ _ same => Subtype.ext
      (congrArg (fun edge : ↥G.section15SpanningForestEdges => edge.1) same) }
  have endpoints : ∀ edge, forest.endpoints (edges edge) =
      Sym2.map vertices (remaining.endpoints edge) := by
    intro edge
    change G.endpoints edge.1 =
      Sym2.map (fun vertex : FiniteUndirectedMultigraph.KeptVertex deleted => vertex.1)
        (Sym2.map (G.toKeptVertex edge) (G.endpoints edge.1))
    obtain ⟨first, second, pair⟩ := G.exists_endpoint_pair edge.1
    have firstKept : first ∉ deleted :=
      edge.2 first (by rw [pair]; exact Sym2.mem_mk_left _ _)
    have secondKept : second ∉ deleted :=
      edge.2 second (by rw [pair]; exact Sym2.mem_mk_right _ _)
    rw [pair, Sym2.map_mk, G.toKeptVertex_of_notMem edge firstKept,
      G.toKeptVertex_of_notMem edge secondKept, Sym2.map_mk]
  have rank := remaining.section15_circuitRank_le_of_embeddings
    forest vertices edges endpoints
  have forestRank : forest.circuitRank = 0 :=
    forest.circuitRank_eq_zero_iff_isForest.mpr G.section15SpanningForestEdges_isForest
  rw [forestRank] at rank
  have remainingForest : remaining.IsForest :=
    remaining.circuitRank_eq_zero_iff_isForest.mp
      (le_antisymm rank remaining.circuitRank_nonneg)
  exact ⟨removed, selected, count, noO, remainingForest⟩

end

end Boltzmann.Molecule.ActualCOnlyForestDeletion
