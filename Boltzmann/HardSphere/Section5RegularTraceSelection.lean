module

public import Boltzmann.HardSphere.Section5FullForestSourceTrace
public import Boltzmann.HardSphere.RootedPenroseRetainedIntrinsic
public import Boltzmann.Combinatorics.RootedPenroseForestEdgeFixedPoint

/-!
# The trace of a regular molecule uses an actual selected forest

The input clauses refer only to the target molecule: intrinsic forest,
strict component size, and an external root in every component carrying
an O atom. Rootless C-components are allowed and stay in the complement.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- Every component incident to an O edge has a physical root label in `[s]`. -/
def Definition57OComponentsContainExternalRoot (s : ℕ) (M : LabeledMolecule) : Prop :=
  ∀ (atom : M.data.incidence.OAtom) (cluster : Definition57ExactCluster M),
    cluster ∈ M.data.incidence.deletedClusterEndpoints M.wellFormed.atomsHaveTwoBottomPorts atom →
      ∃ line : M.data.incidence.Line,
        definition57ExactComponentOfLine M line = definition57ExactComponentOfCluster M cluster ∧
          M.labels line ∈ Finset.Icc 1 s

namespace Definition510CreationTrace
variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G} {target : LabeledMolecule}

/-- Target strict component caps give the original static root-component caps. -/
theorem allRootComponentsSmall_of_target
    (trace : Definition510CreationTrace base G schedule target) (s_le_N : s ≤ N)
    (Lambda : ℕ)
    (small : ∀ component, definition57ExactComponentClusterNumber target component < Lambda) :
    (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda G := by
  let data := definition510RootedTruncatedPenroseData base s_le_N
  intro root
  let component := (trace.targetComponentEquivRootedGraphComponent s_le_N).symm
    ((data.graphAt G).componentOf (data.rootCluster root))
  have count := trace.targetComponentClusterNumber_eq_rootedGraphComponentCard s_le_N component
  change definition57ExactComponentClusterNumber target component =
    ((data.graphAt G).componentVertices
      (trace.targetComponentEquivRootedGraphComponent s_le_N component)).card at count
  dsimp only [component] at count
  rw [Equiv.apply_symm_apply] at count
  rw [data.componentVertices_eq_rootComponentVertices_of_root_mem G _ root
    ((data.graphAt G).mem_componentVertices_iff _ _ |>.mpr rfl)] at count
  exact count ▸ small component

/-- The target's own root and forest clauses force the exact original
overlap set to be fixed by the paper's Penrose selection. -/
theorem selection_eq_of_regular_target
    (trace : Definition510CreationTrace base G schedule target) (s_le_N : s ≤ N)
    (Lambda : ℕ) (forest : Definition57ExactClusterGraphIsForest target)
    (rooted : Definition57OComponentsContainExternalRoot s target)
    (small : ∀ component, definition57ExactComponentClusterNumber target component < Lambda) :
    (definition510RootedTruncatedPenroseData base s_le_N).selection Lambda G = G := by
  let data := definition510RootedTruncatedPenroseData base s_le_N
  apply data.selection_eq_of_rooted_edge_forest Lambda G
    ((trace.deletedClusterGraph_isForest_iff_rootedGraphAt s_le_N).mp forest)
    ?_ (trace.allRootComponentsSmall_of_target s_le_N Lambda small)
  intro edge vertex member
  let atom := trace.canonicalTargetOAtomEquivSet.symm edge
  have staticMember : vertex ∈ (definition510PossibleOverlapGraphAt base G).endpoints
      (trace.canonicalTargetOAtomEquivSet atom) := by
    rw [Equiv.apply_symm_apply]
    exact member
  rw [trace.canonicalTargetOAtomEquivSet_endpoints_map] at staticMember
  obtain ⟨cluster, endpoint, read⟩ := Sym2.mem_map.mp staticMember
  have kept : definition57ExactComponentOfCluster target cluster ∈ trace.targetRetainedComponents s_le_N :=
    (trace.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc s_le_N _).mpr
      (rooted atom cluster endpoint)
  have clusterKept := (trace.mem_targetRetainedDeletedClusters_iff s_le_N cluster).mpr kept
  have baseKept := (trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion
    s_le_N cluster).mp clusterKept
  rw [read] at baseKept
  obtain ⟨root, rootMember⟩ := (data.mem_rootedComponentUnion_iff G vertex).mp baseKept
  exact ⟨root, (data.mem_rootComponentVertices_iff G root vertex).mp rootMember⟩

end Definition510CreationTrace
end
end Boltzmann.HardSphere
