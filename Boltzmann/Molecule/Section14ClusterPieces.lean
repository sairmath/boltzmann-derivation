module

public import Boltzmann.Molecule.Section14ClusterJoinOrder

/-!
# The actual Choice 2 atom pieces, with one joining O-atom each

Use the original exact-T rooted cluster order. Assign a C-atom to its
literal deleted cluster, and an O-atom to the later of its two endpoint
clusters. These pieces partition the original atoms. The first cluster
has no assigned O-atom and every other cluster has exactly its unique
joining O-atom. Empty clusters remain in the indexing set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence Boltzmann.Combinatorics HardSphere
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)

/-- The already proved actual rooted Choice 2 order. -/
def rank : M.data.incidence.DeletedCluster → ℕ :=
  Classical.choose (Section14ClusterJoinOrder.section14_exactT_rooted_cluster_order M member)

private theorem rank_spec :
    rank M member (definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)) = 0 ∧
      (∀ cluster, rank M member cluster < Fintype.card M.data.incidence.DeletedCluster) ∧
      Function.Injective (rank M member) ∧
      (∀ cluster, cluster ≠ definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1) →
        ∃! joined : M.data.incidence.OAtom × M.data.incidence.DeletedCluster,
          (M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts).Connects
            joined.1 cluster joined.2 ∧ rank M member joined.2 < rank M member cluster) :=
  Classical.choose_spec (Section14ClusterJoinOrder.section14_exactT_rooted_cluster_order M member)

/-- Choice 2 starts at the literal root cluster, whose rank is zero. -/
theorem rank_root :
    rank M member (definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)) = 0 :=
  (rank_spec M member).1

private def first (atom : M.data.incidence.OAtom) : M.data.incidence.DeletedCluster :=
  M.data.incidence.deletedClusterOfBottomPort
    (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1).first

private def second (atom : M.data.incidence.OAtom) : M.data.incidence.DeletedCluster :=
  M.data.incidence.deletedClusterOfBottomPort
    (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1).second

include member in
private theorem endpoints_distinct (atom : M.data.incidence.OAtom) : first M atom ≠ second M atom := by
  intro equal
  let G := M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts
  have alternate : (G.edgeSubgraph (Finset.univ.erase atom)).SameComponent (first M atom) (second M atom) := by
    rw [equal]; exact Relation.EqvGen.refl _
  have positive := G.toy_circuitRank_pos_of_erase_connected atom _ _ rfl alternate
  have forest : G.IsForest :=
    (definition57320ClusterGraphForest_iff
      (show Definition57IsSingleLayerAt p.ell M from ⟨member.1, member.2.1⟩)).mpr
      member.2.2.2.2.2.2.1
  have zero := G.circuitRank_eq_zero_iff_isForest.mpr forest
  omega

/-- The O-atom is cut together with the later of the two clusters it joins. -/
def oOwner (atom : M.data.incidence.OAtom) : M.data.incidence.DeletedCluster :=
  if rank M member (first M atom) < rank M member (second M atom) then second M atom else first M atom

private theorem oOwner_iff (atom : M.data.incidence.OAtom) (cluster : M.data.incidence.DeletedCluster) :
    oOwner M member atom = cluster ↔ ∃ earlier,
      (M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts).Connects atom cluster earlier ∧
        rank M member earlier < rank M member cluster := by
  have different : rank M member (first M atom) ≠ rank M member (second M atom) :=
    fun equal => endpoints_distinct M member atom ((rank_spec M member).2.2.1 equal)
  constructor
  · intro owner
    by_cases forward : rank M member (first M atom) < rank M member (second M atom)
    · have later : second M atom = cluster := by simpa only [oOwner, ite_eq_left forward] using owner
      refine ⟨first M atom, ?_, later ▸ forward⟩
      change Sym2.mk (first M atom) (second M atom) = Sym2.mk cluster (first M atom)
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, later⟩)
    · have later : first M atom = cluster := by simpa only [oOwner, ite_eq_right forward] using owner
      refine ⟨second M atom, ?_, ?_⟩
      · change Sym2.mk (first M atom) (second M atom) = Sym2.mk cluster (second M atom)
        exact Sym2.eq_iff.mpr (Or.inl ⟨later, rfl⟩)
      · rw [← later]; omega
  · rintro ⟨earlier, joined, order⟩
    change Sym2.mk (first M atom) (second M atom) = Sym2.mk cluster earlier at joined
    rcases Sym2.eq_iff.mp joined with ⟨left, right⟩ | ⟨left, right⟩
    · have backward : ¬ rank M member (first M atom) < rank M member (second M atom) := by
        rw [left, right]; omega
      simpa only [oOwner, ite_eq_right backward] using left
    · have forward : rank M member (first M atom) < rank M member (second M atom) := by
        rw [left, right]; exact order
      simpa only [oOwner, ite_eq_left forward] using right

/-- The assigned cluster is joined by this O-atom to a strictly earlier
cluster. This exposes the already proved ordering witness for actual cuts. -/
theorem joining_earlier (atom : M.data.incidence.OAtom) :
    ∃ earlier,
      (M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts).Connects
        atom (oOwner M member atom) earlier ∧
      rank M member earlier < rank M member (oOwner M member atom) :=
  (oOwner_iff M member atom _).mp rfl

/-- Every non-root cluster owns exactly its one earlier joining O-atom;
the root cluster owns none. This is derived from the actual forest order. -/
theorem oOwner_fibers :
    (∀ atom, oOwner M member atom ≠
      definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)) ∧
    (∀ cluster, cluster ≠ definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1) →
      ∃! atom : M.data.incidence.OAtom, oOwner M member atom = cluster) := by
  constructor
  · intro atom owner
    obtain ⟨earlier, _, order⟩ := (oOwner_iff M member atom _).mp owner
    rw [(rank_spec M member).1] at order
    omega
  · intro cluster different
    obtain ⟨joined, valid, unique⟩ := (rank_spec M member).2.2.2 cluster different
    refine ⟨joined.1, (oOwner_iff M member _ _).mpr ⟨joined.2, valid⟩, ?_⟩
    intro atom owner
    obtain ⟨earlier, connects, order⟩ := (oOwner_iff M member atom cluster).mp owner
    exact congrArg Prod.fst (unique (atom, earlier) ⟨connects, order⟩)

/-- The literal Choice 2 assignment of every original atom to a cluster piece. -/
def atomOwner (atom : M.data.incidence.Atom) : M.data.incidence.DeletedCluster :=
  if isC : M.data.incidence.atomKind atom = .C then
    M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts ⟨atom, isC⟩
  else oOwner M member ⟨atom, by cases kind : M.data.incidence.atomKind atom <;> simp_all⟩

/-- The cluster's C-atoms together with its assigned joining O-atom. -/
def piece (cluster : M.data.incidence.DeletedCluster) : Finset M.data.incidence.Atom :=
  Finset.univ.filter fun atom => atomOwner M member atom = cluster

private theorem c_member (atom : M.data.incidence.CAtom) (cluster : M.data.incidence.DeletedCluster) :
    atom.val ∈ piece M member cluster ↔
      M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom = cluster := by
  simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and, atomOwner, dite_eq_left atom.property]

private theorem o_member (atom : M.data.incidence.OAtom) (cluster : M.data.incidence.DeletedCluster) :
    atom.val ∈ piece M member cluster ↔ oOwner M member atom = cluster := by
  have notC : M.data.incidence.atomKind atom.val ≠ .C := by rw [atom.property]; decide
  simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and, atomOwner, dite_eq_right notC]

/-- The actual cluster pieces cover every original atom exactly once and
retain exactly the original C-cluster fibers. -/
theorem piece_partition :
    (∀ atom, atom ∈ piece M member (atomOwner M member atom)) ∧
    (∀ first second, first ≠ second → Disjoint (piece M member first) (piece M member second)) ∧
    (∀ atom : M.data.incidence.CAtom, ∀ cluster,
      atom.val ∈ piece M member cluster ↔
        M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts atom = cluster) := by
  refine ⟨fun atom => by simp [piece], ?_, c_member M member⟩
  intro first second different
  apply Finset.disjoint_left.mpr
  intro atom inFirst inSecond
  exact different (((Finset.mem_filter.mp inFirst).2).symm.trans (Finset.mem_filter.mp inSecond).2)

/-- In the concrete atom pieces, the root has zero O-atoms and each other
cluster has exactly one O-atom. The latter is its earlier joining atom. -/
theorem piece_o_count (cluster : M.data.incidence.DeletedCluster) :
    ((piece M member cluster).filter fun atom => M.data.incidence.atomKind atom = .O).card =
      if cluster = definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1) then 0 else 1 := by
  by_cases root : cluster = definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)
  · rw [ite_eq_left root]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro atom inFilter
    obtain ⟨inside, kind⟩ := Finset.mem_filter.mp inFilter
    exact (oOwner_fibers M member).1 ⟨atom, kind⟩
      (((o_member M member ⟨atom, kind⟩ cluster).mp inside).trans root)
  · rw [ite_eq_right root]
    obtain ⟨atom, owner, unique⟩ := (oOwner_fibers M member).2 cluster root
    apply Finset.card_eq_one.mpr
    refine ⟨atom.val, ?_⟩
    ext other
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨inside, kind⟩
      exact congrArg Subtype.val (unique ⟨other, kind⟩ ((o_member M member ⟨other, kind⟩ cluster).mp inside))
    · intro equal
      subst other
      exact ⟨(o_member M member atom cluster).mpr owner, atom.property⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
