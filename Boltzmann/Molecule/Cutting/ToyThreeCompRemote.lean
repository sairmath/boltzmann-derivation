module

public import Boltzmann.Molecule.Cutting.ToyThreeCompCharge

/-!
# Section 11: remote marked components survive until their child is cut

Locked source: arXiv:2408.07818v3, printed page 117, Figure 36.
The actual forest attachment theorem identifies the unique boundary parent
and child of each marked component disjoint from the selected region.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A remote marked component is disjoint from the selected region. -/
theorem toyThreeRemote_component_not_in_region (M : RawIncidence)
    {S A : Finset M.Atom} {q : M.Atom}
    (hq : q ∈ M.toyThreeRemoteBoundaryAtoms S A)
    (hqT : q ∈ M.toyDegreeThreeAtoms S)
    {y : M.Atom} (hy : y ∈ M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩}) : y ∉ A := by
  have hyT := M.toySelectedComponentAtoms_subset _ _ hy
  have hclass := (M.mem_toySelectedComponentAtoms _ _ ⟨y, hyT⟩).mp hy
  have heq := Finset.mem_singleton.mp hclass
  intro hyA
  apply (Finset.mem_filter.mp hq).2 hqT
  exact Finset.mem_image.mpr ⟨⟨y, hyT⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA⟩, heq⟩

/-- Within a forest, every edge from `A` into a remote marked component is
the same original attachment endpoint pair. -/
theorem toyThreeRemote_unique_attachment (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    {q a : M.Atom} (hq : q ∈ M.toyThreeRemoteBoundaryAtoms S A)
    (hqT : q ∈ M.toyDegreeThreeAtoms S) (ha : a ∈ A) (haq : M.BondAdjacent a q)
    {y b : M.Atom} (hy : y ∈ M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩})
    (hb : b ∈ A) (hby : M.BondAdjacent b y) : a = b ∧ q = y := by
  let T := M.toyDegreeThreeAtoms S
  let c := M.atomBondComponent T ⟨q, hqT⟩
  let Y := M.toySelectedComponentAtoms T {c}
  have hyT := M.toySelectedComponentAtoms_subset T {c} hy
  have hqY : q ∈ Y := (M.mem_toySelectedComponentAtoms T {c} ⟨q, hqT⟩).mpr (by simp [c])
  have hYsub : Y ⊆ S \ A := by
    intro n hn
    have hnT := M.toySelectedComponentAtoms_subset T {c} hn
    exact Finset.mem_sdiff.mpr ⟨((M.mem_toyDegreeThreeAtoms S n).mp hnT).1,
      M.toyThreeRemote_component_not_in_region hq hqT hn⟩
  have hclass := Finset.mem_singleton.mp ((M.mem_toySelectedComponentAtoms T {c} ⟨y, hyT⟩).mp hy)
  have hqyT : M.SameBondComponentWithin T ⟨q, hqT⟩ ⟨y, hyT⟩ :=
    (M.bondComponentMk_eq_iff T _ _).mp hclass.symm
  have hqyY : M.SameBondComponentWithin Y ⟨q, hqY⟩ ⟨y, hy⟩ :=
    M.toy_sameBondComponent_restrict_closed
      (fun _ hn _ hm hnm => M.toySelectedComponentAtoms_closed T {c} hn hm hnm)
      hqyT hqY hy
  have hqy := toy_sameBondComponent_mono hYsub hqyY
  have hpair := M.toy_forest_boundary_endpoints_unique hAS hforest hAconn
    ⟨a, ha⟩ ⟨b, hb⟩ ⟨q, hYsub hqY⟩ ⟨y, hYsub hy⟩ haq hby hqy
  exact ⟨congrArg Subtype.val hpair.1, congrArg Subtype.val hpair.2⟩

/-- Cutting only inside the marked closure cannot alter the remote marked
component while that whole component and its unique child still survive. -/
theorem toyThreeRemote_degree_unchanged (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A R : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    {q a : M.Atom} (hq : q ∈ M.toyThreeRemoteBoundaryAtoms S A)
    (hqT : q ∈ M.toyDegreeThreeAtoms S) (ha : a ∈ A) (haq : M.BondAdjacent a q)
    (hRS : R ⊆ S) (hcomplement : S \ M.toyThreeClosure S A ⊆ R) (haR : a ∈ R)
    (hY : M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩} ⊆ R)
    {y : M.Atom} (hy : y ∈ M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩}) : M.degreeIn R y = 3 := by
  let T := M.toyDegreeThreeAtoms S
  let c := M.atomBondComponent T ⟨q, hqT⟩
  let Y := M.toySelectedComponentAtoms T {c}
  have hyT := M.toySelectedComponentAtoms_subset T {c} hy
  have hy3 := ((M.mem_toyDegreeThreeAtoms S y).mp hyT).2
  have hempty : M.newlyFixedPortsAt S R y = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨b, hbS, hbR, hby⟩ := M.toy_newlyFixed_neighbor_of_subset hpath hC hRS (hY hy) hp
    have hbB : b ∈ M.toyThreeClosure S A := by
      by_contra hbB
      exact hbR (hcomplement (Finset.mem_sdiff.mpr ⟨hbS, hbB⟩))
    rcases Finset.mem_union.mp hbB with hbA | hbMarked
    · have hab := (M.toyThreeRemote_unique_attachment hAS hforest hAconn hq hqT ha haq hy hbA hby).1
      exact hbR (hab ▸ haR)
    · have hbT := M.toySelectedComponentAtoms_subset _ _ hbMarked
      have hbY : b ∈ Y := M.toySelectedComponentAtoms_closed T {c} hy hbT (M.bondAdjacent_symm hby)
      exact hbR (hY hbY)
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath (M.isRegular_of_isCMolecule hC) hRS (hY hy)
  rw [hempty, Finset.card_empty, Nat.add_zero, hy3] at hsum
  exact hsum

/-- A genuine UP step preserves the entire remote marked component whenever
its attachment child survives that step. -/
theorem toyThreeRemote_upStep_preserves_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    {q a : M.Atom} (hq : q ∈ M.toyThreeRemoteBoundaryAtoms S A)
    (hqT : q ∈ M.toyDegreeThreeAtoms S) (ha : a ∈ A) (haq : M.BondAdjacent a q)
    {st st' : UpState M} {cut : Finset M.Atom} (hstep : M.UpStep st cut st')
    (hfocus : st.focus ⊆ A) (hRS : st.remaining ⊆ S)
    (hcomplement : S \ M.toyThreeClosure S A ⊆ st.remaining)
    (haR : a ∈ st'.remaining)
    (hY : M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩} ⊆ st.remaining) :
    M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩} ⊆ st'.remaining := by
  have haOld := M.toyUpStep_remaining_subset hstep haR
  have hYnotcut : Disjoint (M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩}) cut := by
    apply Finset.disjoint_left.mpr
    intro y hy hycut
    cases hstep with
    | @degTwo n _ _ hnTwo =>
        have hyn := Finset.mem_singleton.mp hycut
        subst y
        have h3 := M.toyThreeRemote_degree_unchanged hpath hC hAS hforest hAconn
          hq hqT ha haq hRS hcomplement haOld hY hy
        omega
    | chooseDegThree _ _ _ => exact Finset.notMem_empty _ hycut
    | chooseAny _ _ _ _ => exact Finset.notMem_empty _ hycut
    | cutSingle hhigh _ =>
        have hym := Finset.mem_singleton.mp hycut
        exact M.toyThreeRemote_component_not_in_region hq hqT hy (hym ▸ hfocus hhigh.1)
    | @cutPair m k hhigh _ _ _ _ hadj =>
        have hyNotA := M.toyThreeRemote_component_not_in_region hq hqT hy
        have hymem : y = m ∨ y = k := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hycut
        rcases hymem with hym | hyk
        · exact hyNotA (hym ▸ hfocus hhigh.1)
        · subst y
          have hmk : M.BondAdjacent m k := by
            rcases hadj with h | h
            · exact Or.inr ((M.toy_ovParentIn_iff hpath hacyclic hC).mp h).2.2
            · exact Or.inl ((M.toy_ovParentIn_iff hpath hacyclic hC).mp h).2.2
          have ham := (M.toyThreeRemote_unique_attachment hAS hforest hAconn
            hq hqT ha haq hy (hfocus hhigh.1) hmk).1
          exact (Finset.mem_sdiff.mp haR).2 (by simp [ham])
  rw [toyThreeComp_upStep_remaining hstep]
  intro y hy
  exact Finset.mem_sdiff.mpr ⟨hY hy, fun hycut => Finset.disjoint_left.mp hYnotcut hy hycut⟩

/-- The remote boundary atom remains present with degree three at every
actual pre-cut state in which its attachment child still survives. -/
theorem ToyUpRun.remote_boundary_degree_at_entries (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S) (hA : A.Nonempty)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {q a : M.Atom} (hq : q ∈ M.toyThreeRemoteBoundaryAtoms S A)
    (hqT : q ∈ M.toyDegreeThreeAtoms S) (ha : a ∈ A) (haq : M.BondAdjacent a q)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A)
    (hRS : st.remaining ⊆ S) (hcomplement : S \ M.toyThreeClosure S A ⊆ st.remaining)
    (hY : a ∈ st.remaining → M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
      {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩} ⊆ st.remaining) :
    ∀ entry ∈ steps, a ∈ entry.1.remaining →
      q ∈ entry.1.remaining ∧ M.degreeIn entry.1.remaining q = 3 := by
  induction hrun with
  | nil => simp
  | @cons st st' fin cut steps hstep _ ih =>
      have hcut := M.toyThreeComp_upStep_cut_subset_closure hpath hacyclic hC h104
        hAS hforest hA hAconn hdegree hstep hinv
        (hfocus _ (List.mem_cons_self ..)) hRS hcomplement
      have hcomplement' : S \ M.toyThreeClosure S A ⊆ st'.remaining := by
        rw [toyThreeComp_upStep_remaining hstep]
        intro n hn
        exact Finset.mem_sdiff.mpr ⟨hcomplement hn, fun hncut =>
          (Finset.mem_sdiff.mp hn).2 (hcut hncut)⟩
      have hY' : a ∈ st'.remaining → M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
          {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩} ⊆ st'.remaining := by
        intro haR
        exact M.toyThreeRemote_upStep_preserves_component hpath hacyclic hC hAS hforest hAconn
          hq hqT ha haq hstep (hfocus _ (List.mem_cons_self ..)) hRS hcomplement haR
          (hY (M.toyUpStep_remaining_subset hstep haR))
      intro entry he haR
      rcases List.mem_cons.mp he with rfl | he
      · have hqY : q ∈ M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
            {M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩} :=
          (M.mem_toySelectedComponentAtoms _ _ ⟨q, hqT⟩).mpr (by simp)
        exact ⟨hY haR hqY, M.toyThreeRemote_degree_unchanged hpath hC hAS hforest hAconn
          hq hqT ha haq hRS hcomplement haR (hY haR) hqY⟩
      · exact ih (hstep.upInvariant hinv)
          (fun e he => hfocus e (List.mem_cons_of_mem _ he))
          ((M.toyUpStep_remaining_subset hstep).trans hRS) hcomplement' hY' entry he haR

/-- A degree-three attachment child with its surviving degree-three boundary
parent cannot be cut singly: the existing UP pair-priority test forces the
recorded piece to be a `{33}`. -/
theorem toyThreeRemote_degree_three_cut_is_thirtyThree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {st st' : UpState M} {cut : Finset M.Atom}
    (hstep : M.UpStep st cut st') (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    {a q : M.Atom} (ha : a ∈ cut) (ha3 : M.degreeIn st.remaining a = 3)
    (hq : q ∈ st.remaining) (hq3 : M.degreeIn st.remaining q = 3)
    (hparent : M.Parent q a) : M.PieceIsThirtyThree st.remaining cut := by
  have haq : a ≠ q := by
    intro heq
    exact hacyclic q (Relation.TransGen.single (heq ▸ hparent))
  cases hstep with
  | @degTwo n _ _ hnTwo =>
      have han := Finset.mem_singleton.mp ha
      subst a
      omega
  | chooseDegThree _ _ _ => exact False.elim (Finset.notMem_empty _ ha)
  | chooseAny _ _ _ _ => exact False.elim (Finset.notMem_empty _ ha)
  | @cutSingle m hhigh hpair =>
      have ham := Finset.mem_singleton.mp ha
      subst a
      apply False.elim (hpair ⟨ha3, ?_⟩)
      exact ⟨q, hq, Ne.symm haq, hq3, Or.inl
        ((M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨hq, hinv.focus_subset hhigh.1, hparent⟩)⟩
  | @cutPair m k hhigh hm hk hkm hk3 hadj =>
      exact (M.pieceShape_pair hpath hacyclic (M.isRegular_of_isCMolecule hC) h104
        hinv hmono hhigh hm hk hkm hk3 hadj).1

end Boltzmann.Molecule.RawIncidence
