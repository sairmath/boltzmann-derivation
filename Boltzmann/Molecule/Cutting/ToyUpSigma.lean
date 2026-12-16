module

public import Boltzmann.Molecule.Cutting.ToyUpCount

/-!
# The edge potential in the proof of Proposition 11.12(3)

Locked source: arXiv:2408.07818v3, printed page 110.

The potential counts actual surviving bonds and nonempty free ends.  Empty
ends are excluded because Section 11 assumes none.  In a C-molecule every
broken original bond gives a fixed end on the remaining side, so the live
original edges are exactly the bonds and free ends of the remaining state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- The actual bonds and nonempty free ends left by the free cuts. -/
noncomputable def toyLiveEdges (M : RawIncidence) (S : Finset M.Atom) :
    Finset M.Edge := by
  classical
  exact Finset.univ.filter fun e => M.edgeForm e ≠ .nonemptyEnd .fixed ∧
    (M.segmentAtoms e).Nonempty ∧ M.SegmentIntact S e

theorem mem_toyLiveEdges (M : RawIncidence) (S : Finset M.Atom) (e : M.Edge) :
    e ∈ M.toyLiveEdges S ↔ M.edgeForm e ≠ .nonemptyEnd .fixed ∧
      (M.segmentAtoms e).Nonempty ∧ M.SegmentIntact S e := by
  classical
  simp [toyLiveEdges]

/-- In a C-molecule a port is nonfixed exactly when its original edge is
nonfixed and its segment has not been broken. -/
theorem toy_portForm_ne_fixed_iff (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (p : M.Port) :
    M.portForm S p ≠ .nonemptyEnd .fixed ↔
      M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed ∧
        M.SegmentIntact S (M.portEdge p) := by
  by_cases hint : M.SegmentIntact S (M.portEdge p)
  · rw [M.portForm_of_intact hint]
    simp [hint]
  · rw [M.portForm_of_broken_cAtom hint (hC _)]
    simp [hint]

/-- A singleton cut removes precisely its nonfixed incident edges from the
live-edge set.  Equality retains the original edge identities. -/
theorem toyLiveEdges_erase (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (n : M.Atom) :
    M.toyLiveEdges (S.erase n) = M.toyLiveEdges S \
      (M.nonFixedPortsIn S n).image M.portEdge := by
  classical
  ext e
  rw [Finset.mem_sdiff, mem_toyLiveEdges, mem_toyLiveEdges]
  constructor
  · rintro ⟨hne, hnonempty, hint⟩
    refine ⟨⟨hne, hnonempty, hint.mono (Finset.erase_subset n S)⟩, ?_⟩
    rintro hmem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
    have hpatom := ((M.mem_nonFixedPortsIn S n p).mp hp).1
    have hn := hint (M.portAtom_mem_segmentAtoms p)
    exact (Finset.mem_erase.mp hn).1 hpatom
  · rintro ⟨⟨hne, hnonempty, hint⟩, hnot⟩
    refine ⟨hne, hnonempty, ?_⟩
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_, hint ha⟩
    intro heq
    subst a
    obtain ⟨p, hpatom, hsame⟩ := (M.mem_segmentAtoms e n).mp ha
    have hpedge : M.portEdge p = e :=
      ((M.toy_sameMaximalOvSegment_iff hC).mp hsame).symm
    apply hnot
    refine Finset.mem_image.mpr ⟨p, ?_, hpedge⟩
    refine (M.mem_nonFixedPortsIn S n p).mpr ⟨hpatom, ?_⟩
    apply (M.toy_portForm_ne_fixed_iff hC S p).mpr
    simpa [hpedge] using And.intro hne hint

/-- Every nonfixed port at a surviving C-atom lies on a live edge. -/
theorem toy_nonFixedPortEdges_subset_live (M : RawIncidence)
    (hC : M.IsCMolecule) (S : Finset M.Atom) (n : M.Atom) :
    (M.nonFixedPortsIn S n).image M.portEdge ⊆ M.toyLiveEdges S := by
  classical
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  have hnonfixed := ((M.mem_nonFixedPortsIn S n p).mp hp).2
  have h := (M.toy_portForm_ne_fixed_iff hC S p).mp hnonfixed
  exact (M.mem_toyLiveEdges S _).mpr
    ⟨h.1, ⟨M.portAtom p, M.portAtom_mem_segmentAtoms p⟩, h.2⟩

/-- The degree of a cut atom is exactly the number of live original edges
removed by that singleton cut. -/
theorem toyLiveEdges_card_erase_add_degree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (S : Finset M.Atom) (n : M.Atom) :
    (M.toyLiveEdges (S.erase n)).card + M.degreeIn S n =
      (M.toyLiveEdges S).card := by
  classical
  rw [M.toyLiveEdges_erase hC]
  have hcard := Finset.card_sdiff_add_card_eq_card
    (M.toy_nonFixedPortEdges_subset_live hC S n)
  have hinj : Set.InjOn M.portEdge (M.nonFixedPortsIn S n) := by
    intro p hp q hq heq
    have hpatom := ((M.mem_nonFixedPortsIn S n p).mp hp).1
    have hqatom := ((M.mem_nonFixedPortsIn S n q).mp hq).1
    exact M.portEdge_injOn_portsAtAtom hpath hacyclic n
      (by simp [hpatom]) (by simp [hqatom]) heq
  rw [Finset.card_image_of_injOn hinj] at hcard
  exact hcard

/-- The paper's integer potential `#bo/fr - 3 #atom`. -/
noncomputable def toySigma (M : RawIncidence) (S : Finset M.Atom) : ℤ :=
  (M.toyLiveEdges S).card - 3 * (S.card : ℤ)

/-- A singleton cut changes the potential by `3 - degree`, as asserted in
the proof of Proposition 11.12(3). -/
theorem toySigma_erase (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S : Finset M.Atom} {n : M.Atom} (hn : n ∈ S) :
    M.toySigma (S.erase n) = M.toySigma S + 3 - M.degreeIn S n := by
  have hedges := M.toyLiveEdges_card_erase_add_degree hpath hacyclic hC S n
  have hatoms := Finset.card_erase_add_one hn
  unfold toySigma
  omega

/-- No live edge, including no original empty end, contributes to the
potential after all atoms have been cut. -/
theorem toySigma_empty (M : RawIncidence) : M.toySigma ∅ = 0 := by
  classical
  have hempty : M.toyLiveEdges ∅ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨_, ⟨a, ha⟩, hint⟩ := (M.mem_toyLiveEdges ∅ e).mp he
    exact Finset.notMem_empty a (hint ha)
  simp [toySigma, hempty]

/-- Legal UP steps retain exactly the complement of their actual cut set. -/
theorem toyUpStep_remaining_eq_sdiff {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') : st'.remaining = st.remaining \ A := by
  classical
  cases hstep <;> simp [Finset.sdiff_singleton_eq_erase]

/-- All atoms recorded in a legal cut were present in its pre-cut state. -/
theorem toyUpStep_cut_subset {st st' : UpState M} {A : Finset M.Atom}
    (hstep : M.UpStep st A st') (hinv : M.UpInvariant st) : A ⊆ st.remaining := by
  cases hstep with
  | degTwo _ hn _ => simpa using hn
  | chooseDegThree _ _ _ => exact Finset.empty_subset _
  | chooseAny _ _ _ _ => exact Finset.empty_subset _
  | cutSingle hhigh _ => simpa using hinv.focus_subset hhigh.1
  | cutPair hhigh _ hk _ _ _ =>
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hinv.focus_subset hhigh.1
      · exact Finset.mem_singleton.mp hx ▸ hk

/-- A `{33A}` cut has potential increment one.  The second singleton in its
defining actual cut order has degree two. -/
theorem toySigma_sdiff_thirtyThreeA (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hshape : M.PieceIsThirtyThreeA S A) :
    M.toySigma (S \ A) = M.toySigma S + 1 := by
  classical
  obtain ⟨h33, m, n, hmn, hA, hnTwo⟩ := hshape
  have hm : m ∈ S := hAS (by rw [hA]; simp)
  have hn : n ∈ S.erase m := Finset.mem_erase.mpr
    ⟨Ne.symm hmn, hAS (by rw [hA]; simp)⟩
  have hmThree : M.degreeIn S m = 3 := by
    rw [← M.pieceDegree_eq_degreeIn hpath (M.isRegular_of_isCMolecule hC)
      (show m ∈ A by rw [hA]; simp)]
    exact M.pieceDegree_eq_three_of_pieceIsThirtyThree h33 m (by rw [hA]; simp)
  have hnTwo' : M.degreeIn (S.erase m) n = 2 := by
    rw [← M.pieceDegree_singleton hpath (M.isRegular_of_isCMolecule hC)]
    exact hnTwo.1
  have hmSigma := M.toySigma_erase hpath hacyclic hC hm
  have hnSigma := M.toySigma_erase hpath hacyclic hC hn
  have hset : S \ A = (S.erase m).erase n := by
    rw [hA]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    tauto
  rw [hset]
  omega

/-- Every legal cut has exactly the potential increment specified on page
110.  Its indicators use the actual elementary predicates on the actual cut. -/
theorem toyUpStep_sigma (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st st' : UpState M} {A : Finset M.Atom} (hstep : M.UpStep st A st')
    (hinv : M.UpInvariant st) (hmono : M.MonoProperty st) :
    M.toySigma st'.remaining - M.toySigma st.remaining =
      (if M.PieceIsTwo st.remaining A then 1 else 0 : ℤ) +
      (if M.PieceIsThirtyThree st.remaining A then 1 else 0 : ℤ) -
      (if M.PieceIsFour st.remaining A then 1 else 0 : ℤ) := by
  classical
  have hreg := M.isRegular_of_isCMolecule hC
  have hsub := toyUpStep_cut_subset hstep hinv
  rw [toyUpStep_remaining_eq_sdiff hstep]
  by_cases hA : A.Nonempty
  · rcases M.upStep_pieceShape hpath hacyclic hreg htop hbottom h104 hstep
      hinv hmono hA with htwo | hthree | hfour | h33A
    · obtain ⟨n, hAeq, hnTwo⟩ := htwo
      have hn := hsub (show n ∈ A by rw [hAeq]; simp)
      have hnTwo' : M.degreeIn st.remaining n = 2 := by
        rw [← M.pieceDegree_eq_degreeIn hpath hreg
          (show n ∈ A by rw [hAeq]; simp)]
        exact hnTwo.1
      have hnot33 : ¬ M.PieceIsThirtyThree st.remaining A := by
        intro h
        have hc := M.card_eq_two_of_pieceIsThirtyThree h
        simp [hAeq] at hc
      have hnot4 : ¬ M.PieceIsFour st.remaining A := by
        rintro ⟨m, hm, hmFour⟩
        have hmn : m = n := Finset.singleton_injective (hm.symm.trans hAeq)
        subst m
        have := hnTwo.1
        omega
      have hsigma := M.toySigma_erase hpath hacyclic hC hn
      have htwo' : M.PieceIsTwo st.remaining A := ⟨n, hAeq, hnTwo⟩
      simp only [ite_eq_left htwo', ite_eq_right hnot33, ite_eq_right hnot4]
      rw [hAeq, Finset.sdiff_singleton_eq_erase]
      omega
    · obtain ⟨n, hAeq, hnThree⟩ := hthree
      have hn := hsub (show n ∈ A by rw [hAeq]; simp)
      have hnThree' : M.degreeIn st.remaining n = 3 := by
        rw [← M.pieceDegree_eq_degreeIn hpath hreg
          (show n ∈ A by rw [hAeq]; simp)]
        exact hnThree
      have hnot33 : ¬ M.PieceIsThirtyThree st.remaining A := by
        intro h
        have hc := M.card_eq_two_of_pieceIsThirtyThree h
        simp [hAeq] at hc
      have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
        rintro ⟨m, hm, hmTwo⟩
        have hmn : m = n := Finset.singleton_injective (hm.symm.trans hAeq)
        subst m
        have := hmTwo.1
        omega
      have hnot4 : ¬ M.PieceIsFour st.remaining A := by
        rintro ⟨m, hm, hmFour⟩
        have hmn : m = n := Finset.singleton_injective (hm.symm.trans hAeq)
        subst m
        omega
      have hsigma := M.toySigma_erase hpath hacyclic hC hn
      simp only [ite_eq_right hnot2, ite_eq_right hnot33, ite_eq_right hnot4]
      rw [hAeq, Finset.sdiff_singleton_eq_erase]
      omega
    · obtain ⟨n, hAeq, hnFour⟩ := hfour
      have hn := hsub (show n ∈ A by rw [hAeq]; simp)
      have hnFour' : M.degreeIn st.remaining n = 4 := by
        rw [← M.pieceDegree_eq_degreeIn hpath hreg
          (show n ∈ A by rw [hAeq]; simp)]
        exact hnFour
      have hnot33 : ¬ M.PieceIsThirtyThree st.remaining A := by
        intro h
        have hc := M.card_eq_two_of_pieceIsThirtyThree h
        simp [hAeq] at hc
      have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
        rintro ⟨m, hm, hmTwo⟩
        have hmn : m = n := Finset.singleton_injective (hm.symm.trans hAeq)
        subst m
        have := hmTwo.1
        omega
      have hsigma := M.toySigma_erase hpath hacyclic hC hn
      have hfour' : M.PieceIsFour st.remaining A := ⟨n, hAeq, hnFour⟩
      simp only [ite_eq_right hnot2, ite_eq_right hnot33, ite_eq_left hfour']
      rw [hAeq, Finset.sdiff_singleton_eq_erase]
      omega
    · have hcard := M.card_eq_two_of_pieceIsThirtyThree h33A.1
      have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
        intro h
        have := M.card_eq_one_of_pieceIsTwo h
        omega
      have hnot4 : ¬ M.PieceIsFour st.remaining A := by
        intro h
        have := M.card_eq_one_of_pieceIsFour h
        omega
      simp only [ite_eq_right hnot2, ite_eq_left h33A.1, ite_eq_right hnot4]
      have := M.toySigma_sdiff_thirtyThreeA hpath hacyclic hC hsub h33A
      omega
  · have hAeq : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hnot2 : ¬ M.PieceIsTwo st.remaining A := by
      intro h
      have := M.card_eq_one_of_pieceIsTwo h
      simp [hAeq] at this
    have hnot4 : ¬ M.PieceIsFour st.remaining A := by
      intro h
      have := M.card_eq_one_of_pieceIsFour h
      simp [hAeq] at this
    have hnot33 : ¬ M.PieceIsThirtyThree st.remaining A := by
      intro h
      have := M.card_eq_two_of_pieceIsThirtyThree h
      simp [hAeq] at this
    simp only [ite_eq_right hnot2, ite_eq_right hnot4, ite_eq_right hnot33]
    simp [hAeq]

/-- The sigma identity telescopes along the recorded actual cutting sequence. -/
theorem ToyUpRun.sigma_conservation (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) :
    M.toySigma fin.remaining - M.toySigma st.remaining =
      (M.toyUpCount M.PieceIsTwo steps : ℤ) +
      (M.toyUpCount M.PieceIsThirtyThree steps : ℤ) -
      (M.toyUpCount M.PieceIsFour steps : ℤ) := by
  classical
  induction hrun with
  | nil => simp [toyUpCount]
  | @cons st st' fin A steps hstep _ ih =>
      have hsingle := M.toyUpStep_sigma hpath hacyclic hC htop hbottom h104
        hstep hinv hmono
      have htail := ih (hstep.upInvariant hinv)
        (M.monoProperty_step hpath hacyclic (M.isRegular_of_isCMolecule hC)
          htop hbottom hstep hinv hmono)
      simp only [toyUpCount_cons]
      split_ifs at * <;> omega

/-- The exact count identity on page 110 for a complete recorded UP run. -/
theorem toyUp_complete_sigma_identity (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hnoTop : M.NoCTopFixedEnd) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    (M.toyUpCount M.PieceIsFour steps : ℤ) -
      ((M.toyUpCount M.PieceIsTwo steps : ℤ) +
        (M.toyUpCount M.PieceIsThirtyThree steps : ℤ)) =
      M.toySigma Finset.univ := by
  have h := hrun.sigma_conservation M hpath hacyclic hC htop hbottom h104
    (M.toyUp_initial_invariant) (M.monoProperty_initialUpState hnoTop)
  rw [hfin, M.toySigma_empty] at h
  change 0 - M.toySigma Finset.univ = _ at h
  omega

end Boltzmann.Molecule.RawIncidence
