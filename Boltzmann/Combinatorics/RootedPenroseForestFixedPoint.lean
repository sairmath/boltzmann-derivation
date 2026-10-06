module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseRegime
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Regular rooted forests are actual Penrose fixed points

An input forest whose every component contains a root and has fewer than
`Lambda` vertices is unchanged by the original selection. This supplies
the missing selection certificate for arbitrary regular retained molecules.
Literal edge identities are preserved throughout.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Combinatorics
noncomputable section

/-- A literal multigraph forest cannot contain parallel edge identities. -/
theorem FiniteUndirectedMultigraph.endpoints_injective_of_isForest
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (forest : graph.IsForest) :
    Function.Injective graph.endpoints := by
  let certificate := graph.rankedForestCertificateOfForest forest
  intro first second equal
  have pairs := (certificate.connects first).symm.trans
    (equal.trans (certificate.connects second))
  rcases Sym2.eq_iff.mp pairs with same | swapped
  · exact certificate.edgeChild_injective same.2
  · have firstRank := certificate.rank_decreases first
    have secondRank := certificate.rank_decreases second
    rw [swapped.1, swapped.2] at firstRank
    omega

namespace RootedTruncatedPenroseData
variable {Cluster Edge Root : Type*}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root]

omit [DecidableEq Edge] in
/-- The original selection fixes every regular forest all of whose
components contain a root. This constructs membership in its actual range. -/
theorem selection_eq_of_rooted_forest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (forest : (data.graphAt G).IsForest)
    (rooted : ∀ cluster : Cluster, ∃ root : Root,
      data.SameComponentAt G (data.rootCluster root) cluster)
    (small : data.AllRootComponentsSmall Lambda G) :
    data.selection Lambda G = G := by
  classical
  have noOversized : ∀ root : Root, ¬ data.IsOversizedLeader Lambda G root := by
    intro root oversized
    exact Nat.not_le_of_lt (small root) oversized.2
  have sameComponents (first second : Cluster) :
      data.SameComponentAt (data.selection Lambda G) first second ↔
        data.SameComponentAt G first second := by
    constructor
    · exact data.sameComponentAt_mono (data.selection_subset Lambda G)
    · intro same
      obtain ⟨root, firstMember⟩ := rooted first
      have secondMember := Relation.EqvGen.trans _ _ _ firstMember same
      have unchanged := data.rootComponent_selection_eq_of_no_oversized
        Lambda G noOversized root
      have firstSelected : data.SameComponentAt (data.selection Lambda G)
          (data.rootCluster root) first := by
        rw [← data.mem_rootComponentVertices_iff, unchanged]
        exact (data.mem_rootComponentVertices_iff G root first).mpr firstMember
      have secondSelected : data.SameComponentAt (data.selection Lambda G)
          (data.rootCluster root) second := by
        rw [← data.mem_rootComponentVertices_iff, unchanged]
        exact (data.mem_rootComponentVertices_iff G root second).mpr secondMember
      exact Relation.EqvGen.trans _ _ _ firstSelected.symm secondSelected
  let componentEquiv : (data.graphAt (data.selection Lambda G)).Component ≃
      (data.graphAt G).Component := Quotient.congrRight sameComponents
  have componentCard := Fintype.card_congr componentEquiv
  have inputRank := (data.graphAt G).circuitRank_eq_zero_iff_isForest.mpr forest
  have selectedRank := (data.graphAt (data.selection Lambda G)).circuitRank_eq_zero_iff_isForest.mpr
    (data.selection_isForest Lambda G)
  simp only [FiniteUndirectedMultigraph.circuitRank, Fintype.card_coe] at inputRank selectedRank
  apply Finset.eq_of_subset_of_card_le (data.selection_subset Lambda G)
  omega

end RootedTruncatedPenroseData
end
end Boltzmann.Combinatorics
