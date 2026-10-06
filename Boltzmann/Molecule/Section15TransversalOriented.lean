module

public import Boltzmann.Molecule.Section15TransversalValence

/-!
# Section 15: oriented closure stages

Locked source: arXiv:2408.07818v3, printed pages 180–181,
Proposition 15.4 (2). All oriented stages retain original bond identities.
The side-valence argument ensures that every child or parent of an activated
atom is already in the corresponding oriented stage or in the original base.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Oriented upper stages contain no original base atom. -/
theorem section15XPlusStage_not_mem (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (q : ℕ) {n : M.Atom}
    (hn : n ∈ M.section15XPlusStage h A q) : n ∉ A := by
  cases q <;> exact (Finset.mem_filter.mp hn).2.1

/-- Oriented lower stages contain no original base atom. -/
theorem section15XMinusStage_not_mem (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (q : ℕ) {n : M.Atom}
    (hn : n ∈ M.section15XMinusStage h A q) : n ∉ A := by
  cases q <;> exact (Finset.mem_filter.mp hn).2.1

/-- The upper oriented stages are increasing. -/
theorem section15XPlusStage_mono (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Monotone (M.section15XPlusStage h A) := by
  apply monotone_nat_of_le_succ
  intro q n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    M.section15XPlusStage_not_mem h A q hn, Or.inl hn⟩

/-- The lower oriented stages are increasing. -/
theorem section15XMinusStage_mono (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Monotone (M.section15XMinusStage h A) := by
  apply monotone_nat_of_le_succ
  intro q n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    M.section15XMinusStage_not_mem h A q hn, Or.inl hn⟩

/-- Every child of an upper-stage atom is in that same stage or the base.
This is a consequence of the two actual bottom ports, not an assumption. -/
theorem section15XPlusStage_all_children (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) (q : ℕ) {n a : M.Atom}
    (hn : n ∈ M.section15XPlusStage h A q) (hna : M.Parent n a) :
    a ∈ M.section15XPlusStage h A q ∪ A := by
  induction q with
  | zero =>
    exact Finset.mem_union_right _ (M.section15TwoChildrenIn_all_children h htop hbottom
      (Finset.mem_filter.mp hn).2.2 hna)
  | succ q ih =>
    have ha : a ∈ M.section15XPlusStage h A q ∪ A := by
      rcases (Finset.mem_filter.mp hn).2.2 with hn | hn
      · exact ih hn
      · exact M.section15TwoChildrenIn_all_children h htop hbottom hn hna
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (M.section15XPlusStage_mono h A (Nat.le_succ _) ha)
    · exact Finset.mem_union_right _ ha

/-- Every parent of a lower-stage atom is in that same stage or the base. -/
theorem section15XMinusStage_all_parents (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (A : Finset M.Atom) (q : ℕ) {n a : M.Atom}
    (hn : n ∈ M.section15XMinusStage h A q) (han : M.Parent a n) :
    a ∈ M.section15XMinusStage h A q ∪ A := by
  induction q with
  | zero =>
    exact Finset.mem_union_right _ (M.section15TwoParentsIn_all_parents h htop hbottom
      (Finset.mem_filter.mp hn).2.2 han)
  | succ q ih =>
    have ha : a ∈ M.section15XMinusStage h A q ∪ A := by
      rcases (Finset.mem_filter.mp hn).2.2 with hn | hn
      · exact ih hn
      · exact M.section15TwoParentsIn_all_parents h htop hbottom hn han
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (M.section15XMinusStage_mono h A (Nat.le_succ _) ha)
    · exact Finset.mem_union_right _ ha

/-- At a new upper atom, every bond into the preceding undirected stage
is a child bond into its upper part or the base. The lower-stage alternative
is excluded by the already exhausted two parent ports there. -/
theorem section15XStage_bond_upper (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) (q : ℕ)
    (hp : M.section15XPlusStage h A q = M.section15XStage h A q ∩ w.plus)
    (hm : M.section15XMinusStage h A q = M.section15XStage h A q ∩ w.minus)
    {n : M.Atom} (hn : n ∈ w.plus) (hnold : n ∉ M.section15XStage h A q)
    {e : M.BondEdge} (he : M.Section15BondTo h (M.section15XStage h A q ∪ A) n e) :
    h.parentAtom e = n ∧ h.childAtom e ∈ M.section15XPlusStage h A q ∪ A := by
  have hpS : M.section15XPlusStage h A q ⊆ M.section15XStage h A q := by
    rw [hp]; exact Finset.inter_subset_left
  have hmS : M.section15XMinusStage h A q ⊆ M.section15XStage h A q := by
    rw [hm]; exact Finset.inter_subset_left
  have hnot (S : Finset M.Atom) (hS : S ⊆ M.section15XStage h A q)
      (hnS : n ∈ S ∪ A) : False := by
    rcases Finset.mem_union.mp hnS with hnS | hnA
    · exact hnold (hS hnS)
    · exact w.plus_not_mem hn hnA
  rcases he with ⟨hen, heA⟩ | ⟨hen, heA⟩
  · refine ⟨hen, ?_⟩
    rcases Finset.mem_union.mp heA with heS | heA
    · rcases w.mem_plus_or_minus (M.section15XStage_not_mem h A q heS) with hep | hem
      · apply Finset.mem_union_left
        rw [hp]
        exact Finset.mem_inter.mpr ⟨heS, hep⟩
      · have hmemb : h.childAtom e ∈ M.section15XMinusStage h A q := by
          rw [hm]; exact Finset.mem_inter.mpr ⟨heS, hem⟩
        have hparent : M.Parent n (h.childAtom e) := by
          rw [← hen]; exact ⟨e.1, h.parentVia_endpoints e⟩
        exact False.elim (hnot _ hmS (M.section15XMinusStage_all_parents
          h htop hbottom A q hmemb hparent))
    · exact Finset.mem_union_right _ heA
  · exfalso
    have hparent : M.Parent (h.parentAtom e) n := by
      rw [← hen]; exact ⟨e.1, h.parentVia_endpoints e⟩
    rcases Finset.mem_union.mp heA with heS | heA
    · rcases w.mem_plus_or_minus (M.section15XStage_not_mem h A q heS) with hep | hem
      · have hmemb : h.parentAtom e ∈ M.section15XPlusStage h A q := by
          rw [hp]; exact Finset.mem_inter.mpr ⟨heS, hep⟩
        exact hnot _ hpS (M.section15XPlusStage_all_children h htop hbottom A q hmemb hparent)
      · exact w.minus_not_parent _ hem n (Finset.mem_union_right _ hn) hparent
    · exact w.base_not_parent _ heA n hn hparent

/-- The symmetric parent-bond assertion at a new lower atom. -/
theorem section15XStage_bond_lower (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) (q : ℕ)
    (hp : M.section15XPlusStage h A q = M.section15XStage h A q ∩ w.plus)
    (hm : M.section15XMinusStage h A q = M.section15XStage h A q ∩ w.minus)
    {n : M.Atom} (hn : n ∈ w.minus) (hnold : n ∉ M.section15XStage h A q)
    {e : M.BondEdge} (he : M.Section15BondTo h (M.section15XStage h A q ∪ A) n e) :
    h.childAtom e = n ∧ h.parentAtom e ∈ M.section15XMinusStage h A q ∪ A := by
  have hpS : M.section15XPlusStage h A q ⊆ M.section15XStage h A q := by
    rw [hp]; exact Finset.inter_subset_left
  have hmS : M.section15XMinusStage h A q ⊆ M.section15XStage h A q := by
    rw [hm]; exact Finset.inter_subset_left
  have hnot (S : Finset M.Atom) (hS : S ⊆ M.section15XStage h A q)
      (hnS : n ∈ S ∪ A) : False := by
    rcases Finset.mem_union.mp hnS with hnS | hnA
    · exact hnold (hS hnS)
    · exact w.minus_not_mem hn hnA
  rcases he with ⟨hen, heA⟩ | ⟨hen, heA⟩
  · exfalso
    have hparent : M.Parent n (h.childAtom e) := by
      rw [← hen]; exact ⟨e.1, h.parentVia_endpoints e⟩
    rcases Finset.mem_union.mp heA with heS | heA
    · rcases w.mem_plus_or_minus (M.section15XStage_not_mem h A q heS) with hep | hem
      · exact w.minus_not_parent n hn _ (Finset.mem_union_right _ hep) hparent
      · have hmemb : h.childAtom e ∈ M.section15XMinusStage h A q := by
          rw [hm]; exact Finset.mem_inter.mpr ⟨heS, hem⟩
        exact hnot _ hmS (M.section15XMinusStage_all_parents h htop hbottom A q hmemb hparent)
    · exact w.minus_not_parent n hn _ (Finset.mem_union_left _ heA) hparent
  · refine ⟨hen, ?_⟩
    rcases Finset.mem_union.mp heA with heS | heA
    · rcases w.mem_plus_or_minus (M.section15XStage_not_mem h A q heS) with hep | hem
      · have hmemb : h.parentAtom e ∈ M.section15XPlusStage h A q := by
          rw [hp]; exact Finset.mem_inter.mpr ⟨heS, hep⟩
        have hparent : M.Parent (h.parentAtom e) n := by
          rw [← hen]; exact ⟨e.1, h.parentVia_endpoints e⟩
        exact False.elim (hnot _ hpS (M.section15XPlusStage_all_children
          h htop hbottom A q hmemb hparent))
      · apply Finset.mem_union_left
        rw [hm]
        exact Finset.mem_inter.mpr ⟨heS, hem⟩
    · exact Finset.mem_union_right _ heA

/-- Proposition 15.4 (2), both exact oriented equalities at every finite
stage. The proof uses actual side-valence and simultaneous induction. -/
theorem section15XStage_oriented_eq (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) (q : ℕ) :
    M.section15XPlusStage h A q = M.section15XStage h A q ∩ w.plus ∧
      M.section15XMinusStage h A q = M.section15XStage h A q ∩ w.minus := by
  induction q with
  | zero => exact ⟨M.section15XPlusZero_eq h w, M.section15XMinusZero_eq h w⟩
  | succ q ih =>
    obtain ⟨hp, hm⟩ := ih
    have hpS : M.section15XPlusStage h A q ⊆ M.section15XStage h A q := by
      rw [hp]; exact Finset.inter_subset_left
    have hmS : M.section15XMinusStage h A q ⊆ M.section15XStage h A q := by
      rw [hm]; exact Finset.inter_subset_left
    constructor
    · ext n
      constructor
      · intro hn
        obtain ⟨_, hnA, hn⟩ := Finset.mem_filter.mp hn
        rcases hn with hold | ⟨e, f, hef, he, hf⟩
        · have hmem := hold
          rw [hp] at hmem
          exact Finset.mem_inter.mpr ⟨M.section15XStage_mono h A (Nat.le_succ _)
            (Finset.mem_inter.mp hmem).1, (Finset.mem_inter.mp hmem).2⟩
        · have hlift : M.section15XPlusStage h A q ∪ A ⊆ M.section15XStage h A q ∪ A :=
            Finset.union_subset_union_left hpS
          have hnew := (M.mem_section15XStage_succ h A q n).mpr
            ⟨hnA, Or.inr ⟨e, f, hef, Or.inl ⟨he.1, hlift he.2⟩,
              Or.inl ⟨hf.1, hlift hf.2⟩⟩⟩
          have hnplus : n ∈ w.plus := by
            rcases w.mem_plus_or_minus hnA with hnplus | hnminus
            · exact hnplus
            · exfalso
              have hchild : h.childAtom e ∈ A ∪ w.plus := by
                rcases Finset.mem_union.mp he.2 with heP | heA
                · rw [hp] at heP
                  exact Finset.mem_union_right _ (Finset.mem_inter.mp heP).2
                · exact Finset.mem_union_left _ heA
              apply w.minus_not_parent n hnminus _ hchild
              rw [← he.1]; exact ⟨e.1, h.parentVia_endpoints e⟩
          exact Finset.mem_inter.mpr ⟨hnew, hnplus⟩
      · intro hn
        obtain ⟨hnew, hnplus⟩ := Finset.mem_inter.mp hn
        obtain ⟨hnA, hold | htwo⟩ := (M.mem_section15XStage_succ h A q n).mp hnew
        · apply M.section15XPlusStage_mono h A (Nat.le_succ _)
          rw [hp]; exact Finset.mem_inter.mpr ⟨hold, hnplus⟩
        · by_cases hold : n ∈ M.section15XStage h A q
          · apply M.section15XPlusStage_mono h A (Nat.le_succ _)
            rw [hp]; exact Finset.mem_inter.mpr ⟨hold, hnplus⟩
          · obtain ⟨e, f, hef, he, hf⟩ := htwo
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnA, Or.inr ⟨e, f, hef,
              M.section15XStage_bond_upper h htop hbottom w q hp hm hnplus hold he,
              M.section15XStage_bond_upper h htop hbottom w q hp hm hnplus hold hf⟩⟩
    · ext n
      constructor
      · intro hn
        obtain ⟨_, hnA, hn⟩ := Finset.mem_filter.mp hn
        rcases hn with hold | ⟨e, f, hef, he, hf⟩
        · have hmem := hold
          rw [hm] at hmem
          exact Finset.mem_inter.mpr ⟨M.section15XStage_mono h A (Nat.le_succ _)
            (Finset.mem_inter.mp hmem).1, (Finset.mem_inter.mp hmem).2⟩
        · have hlift : M.section15XMinusStage h A q ∪ A ⊆ M.section15XStage h A q ∪ A :=
            Finset.union_subset_union_left hmS
          have hnew := (M.mem_section15XStage_succ h A q n).mpr
            ⟨hnA, Or.inr ⟨e, f, hef, Or.inr ⟨he.1, hlift he.2⟩,
              Or.inr ⟨hf.1, hlift hf.2⟩⟩⟩
          have hnminus : n ∈ w.minus := by
            rcases w.mem_plus_or_minus hnA with hnplus | hnminus
            · exfalso
              have hparent : M.Parent (h.parentAtom e) n := by
                rw [← he.1]; exact ⟨e.1, h.parentVia_endpoints e⟩
              rcases Finset.mem_union.mp he.2 with heM | heA
              · rw [hm] at heM
                exact w.minus_not_parent _ (Finset.mem_inter.mp heM).2 n
                  (Finset.mem_union_right _ hnplus) hparent
              · exact w.base_not_parent _ heA n hnplus hparent
            · exact hnminus
          exact Finset.mem_inter.mpr ⟨hnew, hnminus⟩
      · intro hn
        obtain ⟨hnew, hnminus⟩ := Finset.mem_inter.mp hn
        obtain ⟨hnA, hold | htwo⟩ := (M.mem_section15XStage_succ h A q n).mp hnew
        · apply M.section15XMinusStage_mono h A (Nat.le_succ _)
          rw [hm]; exact Finset.mem_inter.mpr ⟨hold, hnminus⟩
        · by_cases hold : n ∈ M.section15XStage h A q
          · apply M.section15XMinusStage_mono h A (Nat.le_succ _)
            rw [hm]; exact Finset.mem_inter.mpr ⟨hold, hnminus⟩
          · obtain ⟨e, f, hef, he, hf⟩ := htwo
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnA, Or.inr ⟨e, f, hef,
              M.section15XStage_bond_lower h htop hbottom w q hp hm hnminus hold he,
              M.section15XStage_bond_lower h htop hbottom w q hp hm hnminus hold hf⟩⟩

/-- Proposition 15.4 (2), the exact upper and lower union equalities. -/
theorem section15X_oriented_eq (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    M.section15XPlus h A = M.section15X h A ∩ w.plus ∧
      M.section15XMinus h A = M.section15X h A ∩ w.minus := by
  constructor
  · ext n
    have hp (q : ℕ) : M.section15XPlusStage h A q = M.section15XStage h A q ∩ w.plus :=
      (M.section15XStage_oriented_eq h htop hbottom w q).1
    simp only [section15XPlus, Finset.mem_filter, Finset.mem_univ, true_and,
      hp, Finset.mem_inter, M.mem_section15X]
    exact exists_and_right
  · ext n
    have hm (q : ℕ) : M.section15XMinusStage h A q = M.section15XStage h A q ∩ w.minus :=
      (M.section15XStage_oriented_eq h htop hbottom w q).2
    simp only [section15XMinus, Finset.mem_filter, Finset.mem_univ, true_and,
      hm, Finset.mem_inter, M.mem_section15X]
    exact exists_and_right

end
end Boltzmann.Molecule.RawIncidence
