module

public import Boltzmann.Combinatorics.RootedPenroseInducedParents
public import Boltzmann.Combinatorics.RootedTruncatedPenroseBridge

/-!
# Actual regular Penrose selection under complete-component restriction

Locked source: the COMPLETE proof of Proposition 5.10, printed pages
42--47, especially the actual selection range, equation (5.20), and
the Case-1 algorithm on page 46. Restriction retains original root
and possible-edge identities, their inherited orders and SAME capacity.

Regular selection commutes with restriction to a complete-component
region of its INPUT graph. For an actual selected forest F, the proved
interval-fiber theorem first derives selection(F) = F. Restricting that
very input F therefore constructs an actual local range witness, without
assuming a local forest or selecting an arbitrary producing graph G.

No Case-2 commutation is asserted: an earlier oversized component removed
by restriction can change the global stopping rule. The local forbidden
and AL-prime membership correspondence and the arbitrary-root physical
molecule adapter remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

universe u v w

variable {Cluster : Type u} {Edge : Type v} {Root : Type w}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
  [LinearOrder Edge] [LinearOrder Root]

noncomputable section

omit [DecidableEq Edge] in
/-- In regular Case 1, reached vertices are exactly the leader's complete
component; the globally stopped Case-2 branch is genuinely excluded. -/
theorem selectedByRoot_iff_of_allRootComponentsSmall
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge} (small : data.AllRootComponentsSmall Lambda F)
    (root : Root) (cluster : Cluster) :
    data.SelectedByRoot Lambda F root cluster ↔
      data.IsComponentLeader F root ∧ cluster ∈ data.rootComponentVertices F root := by
  constructor
  · rintro (⟨active, member⟩ | ⟨oversized, _⟩)
    · exact ⟨active.1, member⟩
    · exact False.elim (Nat.not_le_of_lt (small root) oversized.1.2)
  · rintro ⟨leader, member⟩
    exact Or.inl ⟨data.isActiveFullLeader_of_no_oversized leader
      (fun candidate oversized => Nat.not_le_of_lt (small candidate) oversized.2), member⟩

/-- Regular reachedness uses the same original root and cluster after restriction. -/
theorem selectedByRoot_inducedOn_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) {Lambda : ℕ} (F : Finset Edge)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept)
    (small : data.AllRootComponentsSmall Lambda F)
    (root : {root : Root // data.rootCluster root ∈ kept})
    (cluster : {cluster : Cluster // cluster ∈ kept}) :
    (data.inducedOn kept).SelectedByRoot Lambda (data.inducedEdges kept F) root cluster ↔
      data.SelectedByRoot Lambda F root.1 cluster.1 := by
  rw [(data.inducedOn kept).selectedByRoot_iff_of_allRootComponentsSmall
      (data.allRootComponentsSmall_inducedOn kept F closed small),
    data.selectedByRoot_iff_of_allRootComponentsSmall small,
    data.isComponentLeader_inducedOn_iff kept F closed,
    (data.inducedOn kept).mem_rootComponentVertices_iff,
    data.mem_rootComponentVertices_iff,
    data.sameComponentAt_inducedOn_iff kept F closed]
  rfl

/-- The ACTUAL Case-1 algorithm commutes with restriction of the input
graph to complete components, preserving every original edge identity. -/
theorem selection_inducedOn_eq_of_allRootComponentsSmall
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) {Lambda : ℕ} (F : Finset Edge)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept)
    (small : data.AllRootComponentsSmall Lambda F) :
    (data.inducedOn kept).selection Lambda (data.inducedEdges kept F) =
      data.inducedEdges kept (data.selection Lambda F) := by
  ext edge
  rw [data.mem_inducedEdges_iff]
  constructor
  · intro member
    obtain ⟨inF, root, cluster, notRoot, reached, parent⟩ :=
      ((data.inducedOn kept).mem_selection_iff _ _ edge).mp member
    refine (data.mem_selection_iff Lambda F edge.1).mpr
      ⟨(data.mem_inducedEdges_iff kept F edge).mp inF, root.1, cluster.1, ?_, ?_, ?_⟩
    · intro equal
      exact notRoot (Subtype.ext equal)
    · exact (data.selectedByRoot_inducedOn_iff kept F closed small root cluster).mp reached
    · exact (data.isChosenParentEdge_inducedOn_iff kept F closed root cluster edge).mp parent
  · intro member
    obtain ⟨inF, root, cluster, notRoot, reached, parent⟩ :=
      (data.mem_selection_iff Lambda F edge.1).mp member
    obtain ⟨predecessor, connects, _⟩ := parent.1.2
    have clusterKept : cluster ∈ kept := edge.2 cluster (by
      change data.clusterGraph.endpoints edge.1 = Sym2.mk predecessor cluster at connects
      rw [connects]
      exact Sym2.mem_mk_right _ _)
    have component := (data.selectedByRoot_iff_of_allRootComponentsSmall small root cluster).mp
      reached |>.2
    have rootKept := closed clusterKept
      ((data.mem_rootComponentVertices_iff F root cluster).mp component).symm
    let localRoot : {root : Root // data.rootCluster root ∈ kept} := ⟨root, rootKept⟩
    let localCluster : {cluster : Cluster // cluster ∈ kept} := ⟨cluster, clusterKept⟩
    refine ((data.inducedOn kept).mem_selection_iff Lambda _ edge).mpr
      ⟨(data.mem_inducedEdges_iff kept F edge).mpr inF, localRoot, localCluster, ?_, ?_, ?_⟩
    · intro equal
      exact notRoot (congrArg Subtype.val equal)
    · exact (data.selectedByRoot_inducedOn_iff kept F closed small localRoot localCluster).mpr reached
    · exact (data.isChosenParentEdge_inducedOn_iff kept F closed
        localRoot localCluster edge).mpr parent

/-- Every actual range forest is a fixed point, derived from the EXISTING
interval-fiber theorem and the proved forbidden-set disjointness. -/
theorem selection_selectionForest_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge) (two_le_Lambda : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E) : data.selection Lambda F.1 = F.1 := by
  let certificate : RootedTruncatedPenroseCertificate data Lambda := ⟨two_le_Lambda⟩
  exact (data.equation520_selectionForestRegime Lambda E two_le_Lambda F.1
    (Finset.mem_powerset.mpr (certificate.selected_subset F)) F).mpr
      ⟨Finset.Subset.refl _, (data.disjoint_forbiddenSet E
        (data.selectionForestRegime Lambda E two_le_Lambda F)).symm⟩

/-- A genuine local selection-range inhabitant, constructed using the
restricted original F as its OWN input witness, not postulated. -/
def inducedSelectionForest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (Lambda : ℕ) (E : Finset Edge) (two_le_Lambda : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F.1 first second → second ∈ kept)
    (small : data.AllRootComponentsSmall Lambda F.1) :
    (data.inducedOn kept).SelectionForest Lambda (data.inducedEdges kept E) := by
  let certificate : RootedTruncatedPenroseCertificate data Lambda := ⟨two_le_Lambda⟩
  refine ⟨data.inducedEdges kept F.1, Finset.mem_image.mpr
    ⟨data.inducedEdges kept F.1, Finset.mem_powerset.mpr ?_, ?_⟩⟩
  · intro edge member
    exact (data.mem_inducedEdges_iff kept E edge).mpr
      (certificate.selected_subset F ((data.mem_inducedEdges_iff kept F.1 edge).mp member))
  · rw [data.selection_inducedOn_eq_of_allRootComponentsSmall kept F.1 closed small,
      data.selection_selectionForest_eq Lambda E two_le_Lambda F]

/-- The constructed local forest has EXACTLY the restricted original edge set. -/
@[simp] theorem inducedSelectionForest_val
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (Lambda : ℕ) (E : Finset Edge) (two_le_Lambda : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F.1 first second → second ∈ kept)
    (small : data.AllRootComponentsSmall Lambda F.1) :
    (data.inducedSelectionForest kept Lambda E two_le_Lambda F closed small).1 =
      data.inducedEdges kept F.1 := rfl

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
