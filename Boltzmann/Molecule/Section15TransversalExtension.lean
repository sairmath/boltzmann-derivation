module

public import Boltzmann.Molecule.Section15TransversalRank
public import Boltzmann.Molecule.Cutting.ToyComponents

/-!
# Section 15: lowest-parent and highest-child transversal extensions

Locked source: arXiv:2408.07818v3, printed page 181, Proposition 15.4 (4).
The actual decomposition is modified by moving strict descendants of the
chosen lowest parent from the upper part to the lower part. The dual
construction moves strict ancestors of a highest child upward. No atom
carrier or parent relation is replaced by an abstract graph.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The set `C` in Figure 66: upper atoms strictly below the added parent. -/
def section15LowerPlus {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (n : M.Atom) : Finset M.Atom :=
  w.plus.filter fun m => M.Precedes m n

/-- The dual moved set: lower atoms strictly above the added child. -/
def section15UpperMinus {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (n : M.Atom) : Finset M.Atom :=
  w.minus.filter fun m => M.Precedes n m

/-- Figure 66's actual transversal decomposition after adding a lowest
outside parent. The minimality condition concerns the original parent
order and original boundary to `A`. -/
def Section15TransversalWitness.insertLowestParent {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (hacyclic : M.ParentAcyclic)
    {n : M.Atom} (hn : n ∈ w.plus)
    (hminimal : ∀ m, m ∉ A → M.Precedes m n → ∀ a ∈ A, ¬ M.Parent m a) :
    M.Section15TransversalWitness (insert n A) := by
  let C := section15LowerPlus w n
  have hCn : n ∉ C := by
    intro hmem
    exact hacyclic.precedes_irrefl n (Finset.mem_filter.mp hmem).2
  have hnminus : n ∉ w.minus := fun hmem => Finset.disjoint_left.mp w.disjoint hn hmem
  refine {
    plus := w.plus \ insert n C
    minus := w.minus ∪ C
    disjoint := ?_
    cover := ?_
    minus_not_parent := ?_
    base_not_parent := ?_
  }
  · apply Finset.disjoint_left.mpr
    intro b hbplus hbminus
    obtain ⟨hbp, hbnot⟩ := Finset.mem_sdiff.mp hbplus
    rcases Finset.mem_union.mp hbminus with hbm | hbC
    · exact Finset.disjoint_left.mp w.disjoint hbp hbm
    · exact hbnot (Finset.mem_insert_of_mem hbC)
  · ext b
    by_cases hbn : b = n
    · subst b
      simp [hnminus, hCn]
    · have hc : b ∈ w.plus ∨ b ∈ w.minus ↔ b ∉ A := by
        have hc := congrArg (fun S : Finset M.Atom => b ∈ S) w.cover
        simpa using hc
      have hCp : b ∈ C → b ∈ w.plus := fun hb => (Finset.mem_filter.mp hb).1
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_univ, true_and]
      tauto
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ham | haC
    · apply w.minus_not_parent a ham b
      · rcases Finset.mem_union.mp hb with hbA | hbp
        · rcases Finset.mem_insert.mp hbA with rfl | hbA
          · exact Finset.mem_union_right _ hn
          · exact Finset.mem_union_left _ hbA
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hbp).1
      · exact hab
    · obtain ⟨hap, han⟩ := Finset.mem_filter.mp haC
      rcases Finset.mem_union.mp hb with hbA | hbp
      · rcases Finset.mem_insert.mp hbA with hbn | hbA
        · subst b
          exact (hacyclic.precedes_asymm han) (M.precedes_of_parent hab)
        · exact hminimal a (w.plus_not_mem hap) han b hbA hab
      · obtain ⟨hbp, hbnot⟩ := Finset.mem_sdiff.mp hbp
        apply hbnot
        apply Finset.mem_insert_of_mem
        exact Finset.mem_filter.mpr ⟨hbp, Precedes.trans M (M.precedes_of_parent hab) han⟩
  · intro a ha b hb hab
    obtain ⟨hbp, hbnot⟩ := Finset.mem_sdiff.mp hb
    rcases Finset.mem_insert.mp ha with rfl | haA
    · apply hbnot
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨hbp, M.precedes_of_parent hab⟩
    · exact w.base_not_parent a haA b hbp hab

/-- The dual actual decomposition after adding a highest outside child. -/
def Section15TransversalWitness.insertHighestChild {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (hacyclic : M.ParentAcyclic)
    {n : M.Atom} (hn : n ∈ w.minus)
    (hmaximal : ∀ m, m ∉ A → M.Precedes n m → ∀ a ∈ A, ¬ M.Parent a m) :
    M.Section15TransversalWitness (insert n A) := by
  let C := section15UpperMinus w n
  have hCn : n ∉ C := by
    intro hmem
    exact hacyclic.precedes_irrefl n (Finset.mem_filter.mp hmem).2
  have hnplus : n ∉ w.plus := fun hmem => Finset.disjoint_left.mp w.disjoint hmem hn
  refine {
    plus := w.plus ∪ C
    minus := w.minus \ insert n C
    disjoint := ?_
    cover := ?_
    minus_not_parent := ?_
    base_not_parent := ?_
  }
  · apply Finset.disjoint_left.mpr
    intro b hbplus hbminus
    obtain ⟨hbm, hbnot⟩ := Finset.mem_sdiff.mp hbminus
    rcases Finset.mem_union.mp hbplus with hbp | hbC
    · exact Finset.disjoint_left.mp w.disjoint hbp hbm
    · exact hbnot (Finset.mem_insert_of_mem hbC)
  · ext b
    by_cases hbn : b = n
    · subst b
      simp [hnplus, hCn]
    · have hc : b ∈ w.plus ∨ b ∈ w.minus ↔ b ∉ A := by
        have hc := congrArg (fun S : Finset M.Atom => b ∈ S) w.cover
        simpa using hc
      have hCm : b ∈ C → b ∈ w.minus := fun hb => (Finset.mem_filter.mp hb).1
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_univ, true_and]
      tauto
  · intro a ha b hb hab
    obtain ⟨ham, hanot⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp hb with hbA | hbp
    · rcases Finset.mem_insert.mp hbA with hbn | hbA
      · subst b
        exact hanot (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨ham, M.precedes_of_parent hab⟩))
      · exact w.minus_not_parent a ham b (Finset.mem_union_left _ hbA) hab
    · rcases Finset.mem_union.mp hbp with hbp | hbC
      · exact w.minus_not_parent a ham b (Finset.mem_union_right _ hbp) hab
      · obtain ⟨_, hnb⟩ := Finset.mem_filter.mp hbC
        exact hanot (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨ham, Precedes.trans M hnb (M.precedes_of_parent hab)⟩))
  · intro a ha b hb hab
    rcases Finset.mem_union.mp hb with hbp | hbC
    · rcases Finset.mem_insert.mp ha with rfl | haA
      · exact w.minus_not_parent a hn b (Finset.mem_union_right _ hbp) hab
      · exact w.base_not_parent a haA b hbp hab
    · obtain ⟨hbm, hnb⟩ := Finset.mem_filter.mp hbC
      rcases Finset.mem_insert.mp ha with han | haA
      · subst a
        exact (hacyclic.precedes_asymm hnb) (M.precedes_of_parent hab)
      · exact hmaximal b (w.minus_not_mem hbm) hnb a haA hab

/-- A proper nonempty transversal subset of a connected molecule admits
an actual adjacent atom whose singleton extension is still transversal.
The selection is made by the well-founded original parent order; the
boundary existence is reused from the Section 11 actual-incidence API. -/
theorem section15_exists_transversal_adjacent_extension (hacyclic : M.ParentAcyclic)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset M.Atom} (hne : A.Nonempty) (hproper : A ≠ Finset.univ)
    (htrans : M.Section15IsTransversal A) :
    ∃ n : M.Atom, n ∉ A ∧ (∃ a ∈ A, M.BondAdjacent n a) ∧
      M.Section15IsTransversal (insert n A) := by
  obtain ⟨w⟩ := htrans
  obtain ⟨a, ha⟩ := hne
  have hmissing : ∃ b : M.Atom, b ∉ A := by
    by_contra! hfull
    exact hproper (Finset.eq_univ_iff_forall.mpr hfull)
  obtain ⟨b, hb⟩ := hmissing
  obtain ⟨x, hx, y, hy, hxy⟩ := M.toy_exists_boundary hconn ha hb
  rcases hxy with hchild | hparent
  · let S : Set M.Atom := {n | n ∉ A ∧ ∃ a ∈ A, M.Parent a n}
    have hSne : S.Nonempty := ⟨y, hy, x, hx, hchild⟩
    obtain ⟨n, hn, hmax⟩ := hacyclic.wellFounded_parent.transGen.has_min S hSne
    obtain ⟨hnA, a, ha, han⟩ := hn
    have hnminus : n ∈ w.minus := by
      rcases w.mem_plus_or_minus hnA with hnp | hnm
      · exact False.elim (w.base_not_parent a ha n hnp han)
      · exact hnm
    refine ⟨n, hnA, ⟨a, ha, Or.inr han⟩, ?_⟩
    apply Nonempty.intro
    apply w.insertHighestChild hacyclic hnminus
    intro m hm hnm a ha ham
    exact hmax m ⟨hm, a, ha, ham⟩ hnm
  · let S : Set M.Atom := {n | n ∉ A ∧ ∃ a ∈ A, M.Parent n a}
    have hSne : S.Nonempty := ⟨y, hy, x, hx, hparent⟩
    obtain ⟨n, hn, hmin⟩ := hacyclic.wellFounded_precedes.has_min S hSne
    obtain ⟨hnA, a, ha, hna⟩ := hn
    have hnplus : n ∈ w.plus := by
      rcases w.mem_plus_or_minus hnA with hnp | hnm
      · exact hnp
      · exact False.elim (w.minus_not_parent n hnm a (Finset.mem_union_left _ ha) hna)
    refine ⟨n, hnA, ⟨a, ha, Or.inl hna⟩, ?_⟩
    apply Nonempty.intro
    apply w.insertLowestParent hacyclic hnplus
    intro m hm hmn a ha hma
    exact hmin m ⟨hm, a, ha, hma⟩ hmn

/-- Proposition 15.4 (4), with the original Definition 3.13 integer rank:
there is a connected transversal superset with the same rank that either
fills the molecule or has a nonempty actual two-bond initial closure.
The proof maximizes the finite family of legitimate supersets and derives
the contradiction by a proved adjacent singleton extension. -/
theorem section15_exists_rank_preserving_transversal_extension
    (h : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset M.Atom} (hne : A.Nonempty)
    (hc : (M.bondSimpleGraph A).Preconnected) (htrans : M.Section15IsTransversal A) :
    ∃ B : Finset M.Atom, A ⊆ B ∧ (M.bondSimpleGraph B).Preconnected ∧
      M.Section15IsTransversal B ∧ M.recollisionNumber h B = M.recollisionNumber h A ∧
      (B = Finset.univ ∨ M.section15XZero h B ≠ ∅) := by
  classical
  let candidates := Finset.univ.filter fun B : Finset M.Atom =>
    A ⊆ B ∧ (M.bondSimpleGraph B).Preconnected ∧ M.Section15IsTransversal B ∧
      M.recollisionNumber h B = M.recollisionNumber h A
  have hcandidates : candidates.Nonempty := by
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hc, htrans, rfl⟩⟩
  obtain ⟨B, hB, hmax⟩ := candidates.exists_max_image Finset.card hcandidates
  obtain ⟨hAB, hcB, htB, hrB⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨B, hAB, hcB, htB, hrB, ?_⟩
  by_cases hfull : B = Finset.univ
  · exact Or.inl hfull
  · right
    intro hzero
    have hBne : B.Nonempty := hne.mono hAB
    obtain ⟨n, hn, ⟨a, ha, hna⟩, htinsert⟩ :=
      section15_exists_transversal_adjacent_extension hacyclic hconn hBne hfull htB
    have hcinsert := section15_insert_preconnected ha hna hcB
    have hex : ∃ e : M.BondEdge, M.Section15BondTo h B n e := by
      rcases hna with hparent | hchild
      · obtain ⟨e, hen, hea⟩ := (h.parent_iff_exists_bondEdge n a).mp hparent
        exact ⟨e, Or.inl ⟨hen.symm, hea ▸ ha⟩⟩
      · obtain ⟨e, hea, hen⟩ := (h.parent_iff_exists_bondEdge a n).mp hchild
        exact ⟨e, Or.inr ⟨hen.symm, hea ▸ ha⟩⟩
    obtain ⟨e, he⟩ := hex
    have hrank := M.section15_recollisionNumber_insert_one_bond h hacyclic hn hcB he
      (M.section15_unique_bond_of_XZero_empty h hzero hn he)
    have hinsert : insert n B ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hAB.trans (Finset.subset_insert _ _), hcinsert,
        htinsert, hrank.trans hrB⟩
    have hcard := hmax (insert n B) hinsert
    rw [Finset.card_insert_of_notMem hn] at hcard
    omega

end
end Boltzmann.Molecule.RawIncidence
