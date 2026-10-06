module

public import Boltzmann.Combinatorics.RootedPenroseForestFixedPoint

/-!
# Regular forest fixed points with isolated rootless vertices

The complementary C-components are vertices with no incident O edge.
They need no root. It suffices that every edge belongs to a rooted
component; the original selection then preserves every literal edge.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData
noncomputable section
variable {Cluster Edge Root : Type*}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [LinearOrder Edge] [LinearOrder Root]

/-- Isolated rootless C-components do not affect the fixed-point theorem.
All actual O edges lie in small rooted components. -/
theorem selection_eq_of_rooted_edge_forest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (forest : (data.graphAt G).IsForest)
    (rooted : ∀ edge : {edge : Edge // edge ∈ G}, ∀ cluster ∈ data.clusterGraph.endpoints edge.1,
      ∃ root : Root, data.SameComponentAt G (data.rootCluster root) cluster)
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
      induction same with
      | rel first second adjacent =>
          obtain ⟨edge, connects⟩ := adjacent
          have firstEndpoint : first ∈ data.clusterGraph.endpoints edge.1 := by
            change (data.graphAt G).endpoints edge = Sym2.mk first second at connects
            change first ∈ (data.graphAt G).endpoints edge
            rw [connects]
            exact Sym2.mem_mk_left _ _
          obtain ⟨root, firstMember⟩ := rooted edge first firstEndpoint
          have secondMember := Relation.EqvGen.trans _ _ _ firstMember
            (Relation.EqvGen.rel _ _ ⟨edge, connects⟩)
          have unchanged := data.rootComponent_selection_eq_of_no_oversized Lambda G noOversized root
          have selected (cluster : Cluster)
              (member : data.SameComponentAt G (data.rootCluster root) cluster) :
              data.SameComponentAt (data.selection Lambda G) (data.rootCluster root) cluster := by
            rw [← data.mem_rootComponentVertices_iff, unchanged]
            exact (data.mem_rootComponentVertices_iff G root cluster).mpr member
          exact Relation.EqvGen.trans _ _ _ (selected first firstMember).symm (selected second secondMember)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ihFirst ihSecond => exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond
  let componentEquiv : (data.graphAt (data.selection Lambda G)).Component ≃
      (data.graphAt G).Component := Quotient.congrRight sameComponents
  have componentCard := Fintype.card_congr componentEquiv
  have inputRank := (data.graphAt G).circuitRank_eq_zero_iff_isForest.mpr forest
  have selectedRank := (data.graphAt (data.selection Lambda G)).circuitRank_eq_zero_iff_isForest.mpr
    (data.selection_isForest Lambda G)
  simp only [FiniteUndirectedMultigraph.circuitRank, Fintype.card_coe] at inputRank selectedRank
  apply Finset.eq_of_subset_of_card_le (data.selection_subset Lambda G)
  omega

end
end Boltzmann.Combinatorics.RootedTruncatedPenroseData
