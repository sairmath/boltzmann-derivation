module

public import Boltzmann.Molecule.Section14ClusterNativeCEmbedding
public import Boltzmann.Molecule.Section14ExactClusterSourceEmbedding
public import Boltzmann.Molecule.ActualSkeletonRawRankBound
public import Boltzmann.Molecule.Section14TreeParticleCount

/-!
# Original exact cluster rank survives in the actual Choice 2 free output

Compose the literal exact-cluster C-vertex inclusion with the produced
native C-vertex embedding. Choose a native bond for each original edge;
physical NoTwo and vertex injectivity prove the edge map injective.
The existing multigraph rank embedding theorem and C-skeleton/raw rank
comparison give the required original-to-native recollision lower bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents Boltzmann.Combinatorics
noncomputable section

private theorem rank_le_from_edges
    {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    (source : FiniteUndirectedMultigraph V E) (target : FiniteUndirectedMultigraph V' E')
    (vertices : V ↪ V') (simple : Function.Injective source.endpoints)
    (realizes : ∀ e, ∃ f, target.endpoints f = Sym2.map vertices (source.endpoints e)) :
    source.circuitRank ≤ target.circuitRank := by
  let edgeMap : E → E' := fun e => Classical.choose (realizes e)
  have law (e : E) : target.endpoints (edgeMap e) = Sym2.map vertices (source.endpoints e) :=
    Classical.choose_spec (realizes e)
  let edges : E ↪ E' := {
    toFun := edgeMap
    inj' := by
      intro a b same
      apply simple
      apply Sym2.map.injective vertices.injective
      exact (law a).symm.trans ((congrArg target.endpoints same).trans (law b)) }
  exact source.section15_circuitRank_le_of_embeddings target vertices edges law

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The original exact cluster rank is bounded by the recollision number
of its literal current fixed-then-free output. No native cycle or rank
preservation conclusion is supplied as an assumption. -/
theorem native_exact_cluster_rho_le
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (anchor : M.data.LayerCAtom M.data.layers.bounds.top) :
    let cluster := M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts anchor.val
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
    M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top
        (M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top anchor) ≤
      free.incidence.recollisionNumber wfFree.bondOrientation Finset.univ := by
  intro cluster data wf S A fixed wfFixed atomsF B free wfFree
  let exactCluster := M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top anchor
  let source := M.data.exactLayerClusterBondMultigraph M.wellFormed M.data.layers.bounds.top exactCluster
  let target := free.incidence.cSkeletonBondMultigraph wfFree.linePathWellFormed
  obtain ⟨originalVertices, simple, edges⟩ := exact_cluster_source_graph M member presentations noTwo anchor
  obtain ⟨nativeVertices, _, nativeAdjacent⟩ := native_c_vertex_embedding M member hasAtom cluster
  let vertices := originalVertices.trans nativeVertices
  have embedded : source.circuitRank ≤ target.circuitRank := by
    apply rank_le_from_edges source target vertices simple
    intro edge
    obtain ⟨a, b, endpoints, adjacent⟩ := edges edge
    obtain ⟨native, nativeEnds⟩ := nativeAdjacent (originalVertices a) (originalVertices b) adjacent
    refine ⟨native, ?_⟩
    rw [endpoints, Sym2.map_mk]
    exact nativeEnds
  exact embedded.trans ((ActualSkeletonRawRankBound.circuitRank_skeleton_le_atomBond free.incidence
    wfFree.linePathWellFormed wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts).trans_eq
      (section14_whole_bond_rank_eq_recollisionNumber free.incidence wfFree.bondOrientation))

end
end Boltzmann.Molecule.Section14ClusterPieces
