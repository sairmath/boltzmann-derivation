module

public import Boltzmann.Molecule.Cutting.ToyThreeCompTrace
public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialCarriers

/-!
# Section 11: removal of a component containing one marked atom

Definition 11.17(5) is realized by the same proved active-region UP sweep.
The selected region is an actual induced component; its closure is itself,
and all other components retain their degrees on their original carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An actual component carrier is closed under neighbors in its source. -/
theorem toyBondComponentAtoms_closed (M : RawIncidence) (S : Finset M.Atom)
    (c : M.BondComponent S) {a b : M.Atom}
    (ha : a ∈ M.toyBondComponentAtoms S c) (hb : b ∈ S) (hab : M.BondAdjacent a b) :
    b ∈ M.toyBondComponentAtoms S c := by
  have haS := M.toyBondComponentAtoms_subset S c ha
  have hac := (M.toy_mem_bondComponentAtoms S c ⟨a, haS⟩).mp ha
  have habc : M.atomBondComponent S ⟨a, haS⟩ = M.atomBondComponent S ⟨b, hb⟩ :=
    (M.bondComponentMk_eq_iff S _ _).mpr (Relation.EqvGen.rel _ _ hab)
  exact (M.toy_mem_bondComponentAtoms S c ⟨b, hb⟩).mpr (habc.symm.trans hac)

/-- The induced graph of an actual component carrier is preconnected. -/
theorem toyBondComponentAtoms_preconnected (M : RawIncidence) (S : Finset M.Atom)
    (c : M.BondComponent S) : (M.bondSimpleGraph (M.toyBondComponentAtoms S c)).Preconnected := by
  intro a b
  have haS := M.toyBondComponentAtoms_subset S c a.2
  have hbS := M.toyBondComponentAtoms_subset S c b.2
  have ha := (M.toy_mem_bondComponentAtoms S c ⟨a.1, haS⟩).mp a.2
  have hb := (M.toy_mem_bondComponentAtoms S c ⟨b.1, hbS⟩).mp b.2
  have hab := (M.bondComponentMk_eq_iff S _ _).mp (ha.trans hb.symm)
  exact (M.bondSimpleGraph_reachable_iff _ a b).mpr
    (M.toy_sameBondComponent_restrict_closed
      (fun _ hx _ hy hxy => M.toyBondComponentAtoms_closed S c hx hy hxy) hab a.2 b.2)

/-- An actual source component is no-bottom relative to that source. -/
theorem toyBondComponentAtoms_noBottom (M : RawIncidence) (S : Finset M.Atom)
    (c : M.BondComponent S) : M.ToyNoBottomIn S (M.toyBondComponentAtoms S c) :=
  ⟨M.toyBondComponentAtoms_subset S c,
    fun _ ha _ hb hab => M.toyBondComponentAtoms_closed S c ha hb (Or.inl hab)⟩

/-- The marked closure of an entire source component is that same component. -/
theorem toyThreeClosure_component_eq (M : RawIncidence) (S : Finset M.Atom)
    (c : M.BondComponent S) :
    M.toyThreeClosure S (M.toyBondComponentAtoms S c) = M.toyBondComponentAtoms S c := by
  classical
  let A := M.toyBondComponentAtoms S c
  let T := M.toyDegreeThreeAtoms S
  have hTS : T ⊆ S := fun n hn => ((M.mem_toyDegreeThreeAtoms S n).mp hn).1
  apply Finset.Subset.antisymm _ (M.toyThreeClosure_contains S A)
  intro n hn
  rcases Finset.mem_union.mp hn with hn | hn
  · exact hn
  · have hnT := M.toySelectedComponentAtoms_subset _ _ hn
    have hnC := (M.mem_toySelectedComponentAtoms _ _ ⟨n, hnT⟩).mp hn
    obtain ⟨w, hwn, hw⟩ := (Finset.mem_filter.mp hnC).2
    have hwA : w.1 ∈ A := by
      rcases hw with hw | ⟨a, ha, haw⟩
      · exact hw
      · exact M.toyBondComponentAtoms_closed S c ha (hTS w.2) haw
    have hpathT := (M.bondComponentMk_eq_iff T _ _).mp hwn
    have hpathS := toy_sameBondComponent_mono hTS hpathT
    have heq := (M.bondComponentMk_eq_iff S _ _).mpr hpathS
    have hwc := (M.toy_mem_bondComponentAtoms S c ⟨w.1, hTS w.2⟩).mp hwA
    exact (M.toy_mem_bondComponentAtoms S c ⟨n, hTS hnT⟩).mpr (heq.symm.trans hwc)

/-- Removing an entire source component leaves every other atom's actual
degree unchanged. -/
theorem toy_degree_after_remove_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (c : M.BondComponent S) {n : M.Atom}
    (hn : n ∈ S \ M.toyBondComponentAtoms S c) :
    M.degreeIn (S \ M.toyBondComponentAtoms S c) n = M.degreeIn S n := by
  apply M.toy_no_boundary_degree_unchanged hpath hC hn
  rintro ⟨a, ha, han⟩
  exact (Finset.mem_sdiff.mp hn).2
    (M.toyBondComponentAtoms_closed S c ha (Finset.mem_sdiff.mp hn).1 han)

/-- The one-mark component portion of Definition 11.17(5) terminates by an
actual legal sweep and returns to cleanup, removing exactly that component. -/
theorem toyThreeComp_remove_one_component_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (st : ToyThreeCompState M) (hstage : st.stage = .cleanup) (hfocus : st.up.focus = ∅)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining st.up.remaining)
    (hforest : (M.bondSimpleGraph st.up.remaining).IsAcyclic)
    (hdegree : ∀ n ∈ st.up.remaining, M.degreeIn st.up.remaining n = 3 ∨ M.degreeIn st.up.remaining n = 4)
    (c : M.BondComponent st.up.remaining)
    (hone : (M.toyBondComponentAtoms st.up.remaining c ∩ M.toyDegreeThreeAtoms st.up.remaining).card = 1) :
    ∃ steps fin, M.ToyThreeCompRun st steps fin ∧
      fin.up.remaining = st.up.remaining \ M.toyBondComponentAtoms st.up.remaining c ∧
      fin.stage = .cleanup ∧ fin.up.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n = 3 ∨ M.degreeIn fin.up.remaining n = 4) ∧
      (∀ entry ∈ steps, entry.2.Nonempty → M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 := by
  classical
  let S := st.up.remaining
  let A := M.toyBondComponentAtoms S c
  have hAS := M.toyBondComponentAtoms_subset S c
  have hAbottom := M.toyBondComponentAtoms_noBottom S c
  have hAconn := M.toyBondComponentAtoms_preconnected S c
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by change 0 < (M.toyBondComponentAtoms st.up.remaining c ∩ M.toyDegreeThreeAtoms st.up.remaining).card; omega)
  have hwA := (Finset.mem_inter.mp hw).1
  have hw3 := ((M.mem_toyDegreeThreeAtoms S w).mp (Finset.mem_inter.mp hw).2).2
  have hA : A.Nonempty := ⟨w, hwA⟩
  have hnoTwo : ∀ n ∈ S, M.degreeIn S n ≠ 2 := by
    intro n hn
    change M.degreeIn st.up.remaining n ≠ 2
    rcases hdegree n hn with h3 | h4 <;> omega
  let start : ToyThreeCompState M := ⟨⟨S, ∅, ∅⟩, A, .oneMarkSweep⟩
  have huinv : M.UpInvariant start.up :=
    ⟨by simp [start], Or.inl ⟨rfl, rfl⟩,
      fun n hn => False.elim ((Finset.singleton_ne_empty n) hn.symm)⟩
  have hmono : M.MonoProperty start.up := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp [start] at hp
    · simpa only [start, Finset.empty_sdiff, Finset.sdiff_empty] using hnoTop
  have hinv : M.ToyThreeCompSweepInvariant S A start :=
    ⟨Or.inr rfl, rfl, Finset.Subset.refl _, by simp [start], huinv, hmono⟩
  obtain ⟨sweep, mid, hsweep, hupsweep, hmid, hregionEmpty, hfocusAll⟩ :=
    M.toyThreeComp_sweep_exists hpath hacyclic hC htop hbottom hAS hAconn ⟨w, hwA, hw3⟩
      hAbottom start hinv
  have hcomplement : S \ A ⊆ mid.up.remaining := by
    change S \ M.toyBondComponentAtoms S c ⊆ mid.up.remaining
    rw [← M.toyThreeClosure_component_eq S c]
    exact hupsweep.threeComp_complement_survives M hpath hacyclic hC h104 hAS hforest hA hAconn
      hdegree huinv (by
        intro entry he
        obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
        exact hfocusAll old hold) (Finset.Subset.refl _) Finset.sdiff_subset
  have hmidRemain : mid.up.remaining = S \ A := by
    apply Finset.Subset.antisymm _ hcomplement
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hmid.remaining hn, ?_⟩
    intro hnA
    have : n ∈ mid.up.remaining ∩ M.toyBondComponentAtoms S c := Finset.mem_inter.mpr ⟨hn, hnA⟩
    rw [hregionEmpty] at this
    simp at this
  have hmidFocus : mid.up.focus = ∅ := Finset.subset_empty.mp (hregionEmpty ▸ hmid.focus)
  let fin : ToyThreeCompState M := ⟨⟨mid.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩
  have hchoose : M.ToyThreeCompStep st ∅ start :=
    ToyThreeCompStep.chooseOneComponent hstage hfocus hnoTwo hone
  have hfinish : M.ToyThreeCompStep mid ∅ fin :=
    ToyThreeCompStep.finishSweep hmid.stage hmidFocus (hmid.region ▸ hregionEmpty)
  refine ⟨(st, ∅) :: sweep ++ [(mid, ∅)], fin,
    ToyThreeCompRun.cons hchoose (hsweep.append (ToyThreeCompRun.cons hfinish (ToyThreeCompRun.nil fin))),
    hmidRemain, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [fin, hmidFocus, Finset.empty_sdiff, Finset.sdiff_empty] using hmid.mono.2
  · intro n hn
    have hn' : n ∈ S \ A := hmidRemain ▸ hn
    have heq := M.toy_degree_after_remove_component hpath hC S c hn'
    have hd := hdegree n (Finset.mem_sdiff.mp hn').1
    change M.degreeIn mid.up.remaining n = 3 ∨ M.degreeIn mid.up.remaining n = 4
    rwa [hmidRemain, heq]
  · intro entry he hnonempty
    rcases List.mem_cons.mp he with rfl | he
    · exact False.elim (Finset.not_nonempty_empty hnonempty)
    · rcases List.mem_append.mp he with he | he
      · have hm : (entry.1.up, entry.2) ∈ sweep.map (fun e => (e.1.up, e.2)) :=
          List.mem_map.mpr ⟨entry, he, rfl⟩
        exact (hupsweep.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
          htop hbottom h104 huinv hmono _ hm).2.2 hnonempty
      · have heq : entry = (mid, ∅) := List.mem_singleton.mp he
        subst entry
        exact False.elim (Finset.not_nonempty_empty hnonempty)

  · have hno4 := hupsweep.four_count_zero_below_marked_source M hpath hacyclic hC
      htop hbottom hconn ⟨w, hAS hwA, hw3⟩ huinv hmono (Finset.Subset.refl S)
    have hnot4 : ∀ R : Finset M.Atom, ¬ M.PieceIsFour R ∅ := by
      intro R h
      have hc := M.card_eq_one_of_pieceIsFour h
      simp only [Finset.card_empty] at hc
      omega
    simpa [toyUpCount, hnot4] using hno4

end Boltzmann.Molecule.RawIncidence
