module

public import Boltzmann.Molecule.Cutting.Prop122FourTree

/-!
# Invariants of cutting sequences on the whole molecule

Locked source: arXiv:2408.07818v3, Definition 8.3 and Remark 8.6(1), printed
pages 68–69, and Definition 8.16, page 73.

Along any legal cutting sequence started from the whole molecule (no
deletions, Definition 8.10 without operation (1)), the components of the
current molecule satisfy three structural properties used by Lemma 12.6:

* every component has atoms;
* the atom sets of distinct components are disjoint;
* a maximal ov-segment broken on a component's side (Remark 8.6(1)) has an
  atom in a component listed before it in `≺cut` (Definition 8.16): a
  segment is broken on the fixed side only, and the fixed side is the
  remainder, listed after the piece cut as free.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

namespace CutMolecule

/-- **Broken segments are witnessed by earlier components.** -/
def DeadWitnessed (mol : M.CutMolecule) : Prop :=
  ∀ (i : ℕ) (X : M.CutComponent), mol[i]? = some X → ∀ e : M.Edge, X.dead e →
    ∃ k < i, ∃ Y : M.CutComponent, mol[k]? = some Y ∧ ∃ a ∈ M.segmentAtoms e, a ∈ Y.atoms

/-- The structural invariant of cutting sequences from the whole molecule. -/
structure Sound (mol : M.CutMolecule) : Prop where
  deadWitnessed : mol.DeadWitnessed
  disjoint : mol.Disjoint'
  nonempty : ∀ X ∈ mol, X.atoms.Nonempty

/-! ## Positions after a cut -/

theorem cutAt_getElem?_proper (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} (hA : A ≠ ∅) (hrest : C.atoms \ A ≠ ∅)
    (j : ℕ) (hj : i + 2 ≤ j) : (mol.cutAt i A)[j]? = mol[j - 1]? := by
  have hlen := mol.length_take_of_getElem hC
  rw [mol.cutAt_eq_append_of_proper hC hA hrest,
    List.getElem?_append_right (by simp only [List.length_append, hlen]; simp; omega),
    List.getElem?_drop]
  congr 1
  simp only [List.length_append, hlen, List.length_cons, List.length_nil]
  omega

theorem cutAt_getElem?_single (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} {P : M.CutComponent}
    (hcut : mol.cutAt i A = mol.take i ++ [P] ++ mol.drop (i + 1)) (j : ℕ) :
    (mol.cutAt i A)[j]? = if j = i then some P else mol[j]? := by
  have hlen := mol.length_take_of_getElem hC
  rw [hcut]
  by_cases hji : j < i
  · rw [ite_eq_right (by omega), List.getElem?_append_left (by simp only [List.length_append, hlen]; simp; omega),
      List.getElem?_append_left (by omega), List.getElem?_take_of_lt hji]
  · by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl, List.getElem?_append_left (by simp only [List.length_append, hlen]; simp),
        List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
    · rw [ite_eq_right hj, List.getElem?_append_right (by simp only [List.length_append, hlen]; simp; omega),
        List.getElem?_drop]
      congr 1
      simp only [List.length_append, hlen, List.length_cons, List.length_nil]
      omega

/-- The result of a cut with an empty cut set, or taking all atoms, in the
single-component form. -/
theorem cutAt_eq_single_cases (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} (hCne : C.atoms ≠ ∅)
    (hnot : ¬ (A ≠ ∅ ∧ C.atoms \ A ≠ ∅)) :
    (A = ∅ ∧ mol.cutAt i A = mol.take i ++ [C.remainder A] ++ mol.drop (i + 1)) ∨
    (A ≠ ∅ ∧ C.atoms \ A = ∅ ∧ mol.cutAt i A = mol.take i ++ [C.piece A] ++ mol.drop (i + 1)) := by
  by_cases hA : A = ∅
  · left
    refine ⟨hA, ?_⟩
    rw [mol.cutAt_eq_append hC A, optional_of_eq _ (by rw [CutComponent.piece_atoms]; exact hA),
      optional_of_ne _ (by rw [CutComponent.remainder_atoms, hA, Finset.sdiff_empty]; exact hCne)]
    simp
  · right
    have hrest : C.atoms \ A = ∅ := by
      by_contra h
      exact hnot ⟨hA, h⟩
    exact ⟨hA, hrest, mol.cutAt_eq_append_of_all hC hA hrest⟩

/-! ## Preservation of the invariant -/

/-- The positions of a proper cut, as a case distinction. -/
theorem cutAt_position_proper (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} (hA : A ≠ ∅) (hrest : C.atoms \ A ≠ ∅)
    {j : ℕ} {X : M.CutComponent} (hX : (mol.cutAt i A)[j]? = some X) :
    (j < i ∧ mol[j]? = some X) ∨ (i = j ∧ X = C.piece A) ∨ (i + 1 = j ∧ X = C.remainder A) ∨
      (i + 2 ≤ j ∧ mol[j - 1]? = some X) := by
  by_cases hji : j < i
  · exact Or.inl ⟨hji, by rw [← mol.cutAt_getElem_of_lt hC A hji]; exact hX⟩
  · by_cases hj : i = j
    · subst hj
      rw [mol.cutAt_getElem_piece hC hA hrest] at hX
      exact Or.inr (Or.inl ⟨rfl, (Option.some.inj hX).symm⟩)
    · by_cases hj' : i + 1 = j
      · subst hj'
        rw [mol.cutAt_getElem_remainder hC hA hrest] at hX
        exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj hX).symm⟩))
      · rw [mol.cutAt_getElem?_proper hC hA hrest j (by omega)] at hX
        exact Or.inr (Or.inr (Or.inr ⟨by omega, hX⟩))

theorem cutAt_position_single (mol : M.CutMolecule) {i : ℕ} {C : M.CutComponent}
    (hC : mol[i]? = some C) {A : Finset M.Atom} {P : M.CutComponent}
    (hcut : mol.cutAt i A = mol.take i ++ [P] ++ mol.drop (i + 1))
    {j : ℕ} {X : M.CutComponent} (hX : (mol.cutAt i A)[j]? = some X) :
    (i = j ∧ X = P) ∨ (j ≠ i ∧ mol[j]? = some X) := by
  rw [mol.cutAt_getElem?_single hC hcut] at hX
  by_cases hj : j = i
  · rw [ite_eq_left hj] at hX
    exact Or.inl ⟨hj.symm, (Option.some.inj hX).symm⟩
  · rw [ite_eq_right hj] at hX
    exact Or.inr ⟨hj, hX⟩

theorem Sound.cutAt {mol : M.CutMolecule} (h : mol.Sound) {i : ℕ} {A : Finset M.Atom}
    (hlegal : mol.LegalCut i A) : (mol.cutAt i A).Sound := by
  classical
  obtain ⟨C, hC, hAC⟩ := hlegal
  have hCne : C.atoms ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp (h.nonempty C (List.mem_of_getElem? hC))
  by_cases hproper : A ≠ ∅ ∧ C.atoms \ A ≠ ∅
  · obtain ⟨hA, hrest⟩ := hproper
    have hpiece : (mol.cutAt i A)[i]? = some (C.piece A) := mol.cutAt_getElem_piece hC hA hrest
    have hrem : (mol.cutAt i A)[i + 1]? = some (C.remainder A) :=
      mol.cutAt_getElem_remainder hC hA hrest
    have hlt : ∀ {k : ℕ}, k < i → (mol.cutAt i A)[k]? = mol[k]? := fun hk =>
      mol.cutAt_getElem_of_lt hC A hk
    have hgt : ∀ {k : ℕ}, i < k → (mol.cutAt i A)[k + 1]? = mol[k]? := by
      intro k hk
      rw [mol.cutAt_getElem?_proper hC hA hrest (k + 1) (by omega), Nat.add_sub_cancel]
    -- a witness in the old molecule gives a witness in the new one
    have hwitness : ∀ {k : ℕ} {Y : M.CutComponent}, mol[k]? = some Y →
        ∀ {a : M.Atom}, a ∈ Y.atoms → ∀ {j : ℕ}, k < j →
        ∃ k' < (if j ≤ i then j else j + 1), ∃ Y' : M.CutComponent,
          (mol.cutAt i A)[k']? = some Y' ∧ a ∈ Y'.atoms := by
      intro k Y hY a haY j hkj
      by_cases hki : k < i
      · exact ⟨k, by split_ifs <;> omega, Y, hlt hki ▸ hY, haY⟩
      · by_cases hk : k = i
        · subst hk
          rw [hC] at hY
          obtain rfl := Option.some.inj hY
          by_cases haA : a ∈ A
          · exact ⟨k, by split_ifs <;> omega, C.piece A, hpiece,
              by rw [CutComponent.piece_atoms]; exact haA⟩
          · exact ⟨k + 1, by split_ifs <;> omega, C.remainder A, hrem,
              by rw [CutComponent.remainder_atoms]; exact Finset.mem_sdiff.mpr ⟨haY, haA⟩⟩
        · have hik : i < k := by omega
          exact ⟨k + 1, by split_ifs <;> omega, Y, hgt hik ▸ hY, haY⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j X hX e hdead
      rcases mol.cutAt_position_proper hC hA hrest hX with ⟨hji, hX⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨hji, hX⟩
      · obtain ⟨k, hk, Y, hY, a, hae, haY⟩ := h.deadWitnessed j X hX e hdead
        obtain ⟨k', hk', Y', hY', haY'⟩ := hwitness hY haY hk
        exact ⟨k', by rw [ite_eq_left (by omega)] at hk'; exact hk', Y', hY', a, hae, haY'⟩
      · obtain ⟨k, hk, Y, hY, a, hae, haY⟩ := h.deadWitnessed i C hC e hdead
        obtain ⟨k', hk', Y', hY', haY'⟩ := hwitness hY haY hk
        exact ⟨k', by rw [ite_eq_left le_rfl] at hk'; exact hk', Y', hY', a, hae, haY'⟩
      · rcases hdead with hdead | ⟨a, haA, hae⟩
        · obtain ⟨k, hk, Y, hY, a, hae, haY⟩ := h.deadWitnessed i C hC e hdead
          obtain ⟨k', hk', Y', hY', haY'⟩ := hwitness hY haY hk
          exact ⟨k', by rw [ite_eq_left le_rfl] at hk'; omega, Y', hY', a, hae, haY'⟩
        · exact ⟨i, by omega, C.piece A, hpiece, a, hae, by rw [CutComponent.piece_atoms]; exact haA⟩
      · obtain ⟨k, hk, Y, hY, a, hae, haY⟩ := h.deadWitnessed (j - 1) X hX e hdead
        obtain ⟨k', hk', Y', hY', haY'⟩ := hwitness hY haY hk
        exact ⟨k', by rw [ite_eq_right (by omega)] at hk'; omega, Y', hY', a, hae, haY'⟩
    · intro j j' hjj' X X' hX hX'
      -- each new component lies inside an old one; only piece and remainder share it
      have hold : ∀ {j : ℕ} {X : M.CutComponent}, (mol.cutAt i A)[j]? = some X →
          ∃ k Y, mol[k]? = some Y ∧ X.atoms ⊆ Y.atoms ∧
            (k = i → (i = j ∧ X = C.piece A) ∨ (i + 1 = j ∧ X = C.remainder A)) ∧
            (k ≠ i → (j < i ∧ k = j) ∨ (i + 2 ≤ j ∧ k = j - 1)) := by
        intro j X hX
        rcases mol.cutAt_position_proper hC hA hrest hX with ⟨hji, hX⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨hji, hX⟩
        · exact ⟨j, X, hX, le_rfl, fun hk => absurd hk (by omega), fun _ => Or.inl ⟨hji, rfl⟩⟩
        · exact ⟨i, C, hC, by rw [CutComponent.piece_atoms]; exact hAC,
            fun _ => Or.inl ⟨rfl, rfl⟩, fun hk => absurd rfl hk⟩
        · exact ⟨i, C, hC, by rw [CutComponent.remainder_atoms]; exact Finset.sdiff_subset,
            fun _ => Or.inr ⟨rfl, rfl⟩, fun hk => absurd rfl hk⟩
        · exact ⟨j - 1, X, hX, le_rfl, fun hk => absurd hk (by omega),
            fun _ => Or.inr ⟨hji, rfl⟩⟩
      obtain ⟨k, Y, hY, hXY, hki, hkni⟩ := hold hX
      obtain ⟨k', Y', hY', hXY', hki', hkni'⟩ := hold hX'
      by_cases hkk : k = k'
      · subst hkk
        rw [hY] at hY'
        obtain rfl := Option.some.inj hY'
        by_cases hk : k = i
        · rcases hki hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hki' hk with ⟨hj', rfl⟩ | ⟨hj', rfl⟩
          · exact absurd hj' hjj'
          · rw [CutComponent.piece_atoms, CutComponent.remainder_atoms]; exact Finset.disjoint_sdiff
          · rw [CutComponent.piece_atoms, CutComponent.remainder_atoms]; exact Finset.disjoint_sdiff.symm
          · exact absurd hj' hjj'
        · exfalso
          rcases hkni hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hkni' hk with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      · exact Finset.disjoint_of_subset_left hXY
          (Finset.disjoint_of_subset_right hXY' (h.disjoint k k' hkk Y Y' hY hY'))
    · intro X hX
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hX
      rcases mol.cutAt_position_proper hC hA hrest hj with ⟨_, hX'⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, hX'⟩
      · exact h.nonempty X (List.mem_of_getElem? hX')
      · rw [CutComponent.piece_atoms]; exact Finset.nonempty_iff_ne_empty.mpr hA
      · rw [CutComponent.remainder_atoms]; exact Finset.nonempty_iff_ne_empty.mpr hrest
      · exact h.nonempty X (List.mem_of_getElem? hX')
  · -- a single component replaces the cut one
    obtain ⟨P, hcut, hPatoms, hPdead⟩ : ∃ P : M.CutComponent,
        mol.cutAt i A = mol.take i ++ [P] ++ mol.drop (i + 1) ∧ P.atoms = C.atoms ∧
        ∀ e, P.dead e → C.dead e := by
      rcases mol.cutAt_eq_single_cases hC hCne hproper with ⟨hA, hcut⟩ | ⟨_, hrest, hcut⟩
      · refine ⟨C.remainder A, hcut, by rw [CutComponent.remainder_atoms, hA, Finset.sdiff_empty],
          fun e hd => ?_⟩
        rcases hd with hd | ⟨a, ha, _⟩
        · exact hd
        · rw [hA] at ha; exact absurd ha (Finset.notMem_empty a)
      · have hAeq : A = C.atoms := hAC.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hrest)
        exact ⟨C.piece A, hcut, by rw [CutComponent.piece_atoms, hAeq], fun _ hd => hd⟩
    have hget := mol.cutAt_getElem?_single hC hcut
    have hwitness : ∀ {k : ℕ} {Y : M.CutComponent}, mol[k]? = some Y →
        ∀ {a : M.Atom}, a ∈ Y.atoms → ∃ Y' : M.CutComponent,
          (mol.cutAt i A)[k]? = some Y' ∧ a ∈ Y'.atoms := by
      intro k Y hY a haY
      by_cases hk : k = i
      · subst hk
        rw [hC] at hY
        obtain rfl := Option.some.inj hY
        exact ⟨P, by rw [hget, ite_eq_left rfl], by rw [hPatoms]; exact haY⟩
      · exact ⟨Y, by rw [hget, ite_eq_right hk]; exact hY, haY⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j X hX e hdead
      rcases mol.cutAt_position_single hC hcut hX with ⟨rfl, rfl⟩ | ⟨_, hX⟩
      · obtain ⟨k, hk, Y, hY, a, hae, haY⟩ := h.deadWitnessed i C hC e (hPdead e hdead)
        obtain ⟨Y', hY', haY'⟩ := hwitness hY haY
        exact ⟨k, hk, Y', hY', a, hae, haY'⟩
      · obtain ⟨k, hk, Y, hY, a, hae, haY⟩ := h.deadWitnessed j X hX e hdead
        obtain ⟨Y', hY', haY'⟩ := hwitness hY haY
        exact ⟨k, hk, Y', hY', a, hae, haY'⟩
    · intro j j' hjj' X X' hX hX'
      have hold : ∀ {j : ℕ} {X : M.CutComponent}, (mol.cutAt i A)[j]? = some X →
          ∃ Y, mol[j]? = some Y ∧ X.atoms = Y.atoms := by
        intro j X hX
        rcases mol.cutAt_position_single hC hcut hX with ⟨rfl, rfl⟩ | ⟨_, hX⟩
        · exact ⟨C, hC, hPatoms⟩
        · exact ⟨X, hX, rfl⟩
      obtain ⟨Y, hY, hXY⟩ := hold hX
      obtain ⟨Y', hY', hXY'⟩ := hold hX'
      rw [hXY, hXY']
      exact h.disjoint j j' hjj' Y Y' hY hY'
    · intro X hX
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hX
      rcases mol.cutAt_position_single hC hcut hj with ⟨_, rfl⟩ | ⟨_, hX'⟩
      · rw [hPatoms]; exact Finset.nonempty_iff_ne_empty.mpr hCne
      · exact h.nonempty X (List.mem_of_getElem? hX')

/-- The whole molecule, when it has atoms, satisfies the invariant. -/
theorem sound_whole (M : RawIncidence) (hne : (Finset.univ : Finset M.Atom).Nonempty) :
    CutMolecule.Sound ([CutComponent.whole M] : M.CutMolecule) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i X hX e hdead
    exfalso
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hX
      subst hX
      exact hdead (M.segmentIntact_univ e)
    · simp at hX
  · intro i j hij C D hC hD
    exfalso
    rcases i with _ | i <;> rcases j with _ | j
    · exact hij rfl
    · simp at hD
    · simp at hC
    · simp at hC
  · intro X hX
    rw [List.mem_singleton] at hX
    subst hX
    exact hne

end CutMolecule

/-- **Every state along a legal branch from the whole molecule is sound.** -/
theorem OperationTree.Branch.sound_run {V : Type} :
    ∀ {t : OperationTree M V} (b : OperationTree.Branch t) (s : OperationTree.State M V),
      b.Legal s → CutMolecule.Sound s.molecule → CutMolecule.Sound (b.run s).molecule
  | _, OperationTree.Branch.leaf, _, _, hs => hs
  | OperationTree.cut _ _ _, OperationTree.Branch.cut b, _, h, hs =>
      b.sound_run _ h.2 (hs.cutAt h.1)
  | OperationTree.split _ _ _, OperationTree.Branch.split _ b, _, h, hs =>
      b.sound_run _ h.2 hs

end Boltzmann.Molecule.RawIncidence
