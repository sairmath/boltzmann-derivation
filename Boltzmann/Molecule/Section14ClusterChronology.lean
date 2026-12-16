module

public import Boltzmann.Molecule.Section14ClusterSegmentOrder

/-!
# Choice 2's actual rank states form one complete chronology

The previously constructed rooted cluster order is a permutation of its
finite rank interval. The state after rank k consists exactly of atoms
assigned rank at least k. Removing its cluster piece gives rank k+1,
including when the root cluster has no atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)

private theorem order_bounds :
    (∀ cluster, rank M member cluster < Fintype.card M.data.incidence.DeletedCluster) ∧
      Function.Injective (rank M member) := by
  have spec := Classical.choose_spec
    (Section14ClusterJoinOrder.section14_exactT_rooted_cluster_order M member)
  exact ⟨spec.2.1, spec.2.2.1⟩

/-- The actual rooted cluster ranks cover their finite interval exactly. -/
theorem cluster_at_rank (k : ℕ) (below : k < Fintype.card M.data.incidence.DeletedCluster) :
    ∃! cluster, rank M member cluster = k := by
  let index : M.data.incidence.DeletedCluster → Fin (Fintype.card M.data.incidence.DeletedCluster) :=
    fun cluster => ⟨rank M member cluster, (order_bounds M member).1 cluster⟩
  have injective : Function.Injective index := fun a b equal =>
    (order_bounds M member).2 (congrArg Fin.val equal)
  have bijective : Function.Bijective index :=
    (Fintype.bijective_iff_injective_and_card index).mpr ⟨injective, by simp⟩
  obtain ⟨cluster, equal⟩ := bijective.2 ⟨k, below⟩
  have ranked : rank M member cluster = k := congrArg Fin.val equal
  exact ⟨cluster, ranked, fun other same => (order_bounds M member).2 (same.trans ranked.symm)⟩

/-- The actual state after all pieces of rank strictly below k. -/
def stateAfter (k : ℕ) : Finset M.data.incidence.Atom :=
  Finset.univ.filter fun atom => k ≤ rank M member (atomOwner M member atom)

/-- The rank chronology starts at every original atom. -/
theorem stateAfter_zero : stateAfter M member 0 = Finset.univ := by
  ext atom
  simp [stateAfter]

/-- After all cluster ranks the actual remaining atom set is empty. -/
theorem stateAfter_end :
    stateAfter M member (Fintype.card M.data.incidence.DeletedCluster) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro atom selected
  have bound := (order_bounds M member).1 (atomOwner M member atom)
  have lower := (Finset.mem_filter.mp selected).2
  exact (Nat.not_le_of_gt bound) lower

/-- The source state of a cluster's native DOWN block is the same literal
state in the rank chronology. -/
theorem remainingAt_eq_stateAfter (cluster : M.data.incidence.DeletedCluster) :
    remainingAt M member cluster = stateAfter M member (rank M member cluster) := rfl

/-- Removing the actual cluster piece advances precisely one rank. -/
theorem stateAfter_remove_piece (cluster : M.data.incidence.DeletedCluster) :
    stateAfter M member (rank M member cluster) \ piece M member cluster =
      stateAfter M member (rank M member cluster + 1) := by
  ext atom
  simp only [stateAfter, piece, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have equivalent : atomOwner M member atom = cluster ↔
      rank M member (atomOwner M member atom) = rank M member cluster :=
    ⟨congrArg (rank M member), fun equal => (order_bounds M member).2 equal⟩
  rw [equivalent]
  omega

end
end Boltzmann.Molecule.Section14ClusterPieces
