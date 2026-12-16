module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoBlocks
public import Boltzmann.Molecule.Section14ClusterBlockConcatenation

/-!
# Choice 2 on one layer component: the complete component run (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
pp. 133-134): "By applying the above process to each component `Q'` of `Q`,
we obtain `#good ≥ Y` (number of cyclic `Q_j`) and `#{4} ≤ X` (total number of
components)."

For one complete layer component, from a state in which it is untouched:
the cluster blocks in the rooted Choice 2 order concatenate into one original
run that removes exactly the component, with at most one Four piece (at the
root) and only elementary pieces.  Every cyclic cluster other than the root
carries its own block's two free references and one good piece in each
near/far subcase.

The root cluster is cut as a full piece, for which this development has no
good certificate: the count is one less than the printed `Y` when the root is
cyclic (`card_cyclic`).  The consumers pay with this weaker count.

Nonclaims: no tree, word, leaf, inherited gain or payment statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Combinatorics

noncomputable section

namespace C12ChoiceTwo

namespace Setup

variable {data : MoleculeData} (X : Setup data)

/-- The number of clusters of the component. -/
abbrev size : ℕ := X.D.clusters.card

/-- Every rank below the number of clusters is the rank of a cluster. -/
theorem exists_cluster_at (i : ℕ) (lt : i < X.size) : ∃ c ∈ X.D.clusters, X.order c = i := by
  have sub : X.D.clusters.image X.order ⊆ Finset.range X.size := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (X.order_spec.2.1 c hc)
  have card : (X.D.clusters.image X.order).card = X.size :=
    Finset.card_image_of_injOn (fun x hx y hy e => X.order_spec.2.2.1 x hx y hy e)
  have eq : X.D.clusters.image X.order = Finset.range X.size :=
    Finset.eq_of_subset_of_card_le sub (by rw [card, Finset.card_range])
  have member : i ∈ X.D.clusters.image X.order := by
    rw [eq]
    exact Finset.mem_range.mpr lt
  obtain ⟨c, hc, h⟩ := Finset.mem_image.mp member
  exact ⟨c, hc, h⟩

/-- The cluster of a given rank. -/
def clusterAt (i : Fin X.size) : data.ExactLayerCluster X.layer :=
  Classical.choose (X.exists_cluster_at i.1 i.2)

theorem clusterAt_mem (i : Fin X.size) : X.clusterAt i ∈ X.D.clusters :=
  (Classical.choose_spec (X.exists_cluster_at i.1 i.2)).1

theorem order_clusterAt (i : Fin X.size) : X.order (X.clusterAt i) = i.1 :=
  (Classical.choose_spec (X.exists_cluster_at i.1 i.2)).2

/-- The cyclic clusters of the component other than its root. -/
def cyclicClusters : Finset (data.ExactLayerCluster X.layer) :=
  X.D.clusters.filter fun c => c ≠ X.root ∧ 0 < data.exactLayerClusterRecollisionNumber X.wf X.layer c

/-- The certified clusters. -/
abbrev Cyclic := {c // c ∈ X.cyclicClusters}

/-- The rank of a certified cluster, as a block index. -/
def cyclicIndex : X.Cyclic ↪ Fin X.size where
  toFun q := ⟨X.order q.1, X.order_spec.2.1 _ (Finset.mem_filter.mp q.2).1⟩
  inj' := by
    intro q r same
    have equal : X.order q.1 = X.order r.1 := congrArg Fin.val same
    exact Subtype.ext (X.order_spec.2.2.1 _ (Finset.mem_filter.mp q.2).1 _
      (Finset.mem_filter.mp r.2).1 equal)

/-- The certified clusters are all cyclic clusters except possibly the root. -/
theorem card_cyclic :
    (X.D.clusters.filter fun c => 0 < data.exactLayerClusterRecollisionNumber X.wf X.layer c).card ≤
      Fintype.card X.Cyclic + 1 := by
  rw [Fintype.card_coe]
  have sub : (X.D.clusters.filter fun c => 0 < data.exactLayerClusterRecollisionNumber X.wf X.layer c) ⊆
      insert X.root X.cyclicClusters := by
    intro c member
    obtain ⟨cMem, cyclic⟩ := Finset.mem_filter.mp member
    by_cases root : c = X.root
    · exact Finset.mem_insert.mpr (Or.inl root)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨cMem, root, cyclic⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

/-- The block of each rank, with the certificate of a certified cluster. -/
theorem block_entries (full : data.IsFull) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) {S : Finset data.incidence.Atom}
    (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (i : Fin X.size) :
    ∃ R : data.incidence.proposition1217Run,
      R.start = X.state S i.1 ∧ R.remaining = X.state S (i.1 + 1) ∧
      R.fourCount ≤ (if X.clusterAt i = X.root then 1 else 0) ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
          data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∀ q : X.Cyclic, X.cyclicIndex q = i →
        ∃ first second : Section14FreeReference data.incidence R.steps,
        ∃ _pair : Section14FirstPairWitness data.incidence R.steps first.port second.port,
        ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
          (data.incidence.portEdge second.port) ∧
        ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
          1 ≤ (GoodnessContext.mk epsilon (support ∩ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) j)
              links layers).goodCount (data.incidence.section14RecordedPieces R.steps) := by
  have cMem := X.clusterAt_mem i
  have rankEq := X.order_clusterAt i
  have remaining : X.state S (i.1 + 1) = X.state S (X.order (X.clusterAt i)) \
      X.piece (X.order (X.clusterAt i)) := by
    rw [rankEq, X.state_succ]
  by_cases certified : X.clusterAt i ∈ X.cyclicClusters
  · obtain ⟨_, notRoot, cyclic⟩ := Finset.mem_filter.mp certified
    obtain ⟨R, first, second, pairWitness, start, finish, four, shapes, notSame, good⟩ :=
      X.cyclic_block full regular noTwo fresh inside cMem notRoot cyclic epsilon presentations
        support contacts
    refine ⟨R, by rw [start, rankEq], by rw [finish, remaining], by rw [four]; exact Nat.zero_le _,
      ?_, ?_⟩
    · intro entry member
      rcases shapes entry member with two | three | pair
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inr pair))
    · intro q indexed
      have same : q.1 = X.clusterAt i := by
        apply X.order_spec.2.2.1 _ (Finset.mem_filter.mp q.2).1 _ cMem
        rw [rankEq]
        exact congrArg Fin.val indexed
      exact ⟨first, second, pairWitness, notSame, good⟩
  · obtain ⟨R, start, finish, four, shapes⟩ := X.plain_block full regular noTwo fresh inside cMem
    refine ⟨R, by rw [start, rankEq], by rw [finish, remaining], four, shapes, ?_⟩
    intro q indexed
    have same : q.1 = X.clusterAt i := by
      apply X.order_spec.2.2.1 _ (Finset.mem_filter.mp q.2).1 _ cMem
      rw [rankEq]
      exact congrArg Fin.val indexed
    exact absurd (same ▸ q.2) certified

/-- **The complete component run of Choice 2.** -/
theorem component_run (full : data.IsFull) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) {S : Finset data.incidence.Atom}
    (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∃ (blocks : Fin X.size → data.incidence.proposition1217Run),
      (∀ i, (blocks i).start = X.state S i.1 ∧ (blocks i).remaining = X.state S (i.1 + 1)) ∧
      (∑ i, (blocks i).fourCount) ≤ 1 ∧
      (∀ i, ∀ entry ∈ (blocks i).steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
          data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∃ first second : (q : X.Cyclic) → Section14FreeReference data.incidence
          (blocks (X.cyclicIndex q)).steps,
      ∃ _pairs : (q : X.Cyclic) → Section14FirstPairWitness data.incidence
          (blocks (X.cyclicIndex q)).steps (first q).port (second q).port,
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧
      ∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon (support ∩ nearFarCases d data.incidence epsilon
          (data.incidence.portEdge (first q).port) (data.incidence.portEdge (second q).port) j)
            links layers).goodCount (data.incidence.section14RecordedPieces (blocks (X.cyclicIndex q)).steps) := by
  have entries := X.block_entries full regular noTwo fresh inside epsilon presentations support contacts
  choose blocks start finish four shapes certificates using entries
  have each (q : X.Cyclic) := certificates (X.cyclicIndex q) q rfl
  choose first second pairWitnesses notSame good using each
  refine ⟨blocks, fun i => ⟨start i, finish i⟩, ?_, shapes, first, second, pairWitnesses, notSame, good⟩
  -- at most one rank is the root
  have bound : (∑ i, (blocks i).fourCount) ≤ ∑ i : Fin X.size, (if X.clusterAt i = X.root then 1 else 0) :=
    Finset.sum_le_sum fun i _ => four i
  refine bound.trans ?_
  rw [Finset.sum_boole]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  apply Fin.ext
  rw [← X.order_clusterAt i, ← X.order_clusterAt j, hi', hj']

end Setup

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
