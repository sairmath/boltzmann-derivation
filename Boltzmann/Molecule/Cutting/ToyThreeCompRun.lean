module

public import Boltzmann.Molecule.Cutting.ToyThreeCompUp

/-!
# Section 11: existence of the selected-region UP sweep

Locked source: arXiv:2408.07818v3, printed pages 115–117,
Definition 11.17(2)–(4).

The sweep proof uses the existing UP measure. A nonempty surviving part of
the connected selected region always contains a degree-three atom between
phases once degree-two cleanup has finished: either its original marked atom
survives unchanged in the region, or a boundary to an already cut region
atom supplies a non-full survivor. Thus this run cannot get stuck at the
source's restricted anchor choice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A surviving neighbor of a missing atom has degree at most three. -/
theorem toy_degree_le_three_of_missing_neighbor (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S₀ S : Finset M.Atom} {q b : M.Atom}
    (hq₀ : q ∈ S₀) (hb₀ : b ∈ S₀) (hb : b ∉ S)
    (hqb : M.BondAdjacent q b) : M.degreeIn S q ≤ 3 := by
  obtain ⟨p, hp, hsees⟩ := M.toy_neighbor_nonFixed_port hpath hacyclic hC hq₀ hb₀ hqb
  have hpatom := ((M.mem_nonFixedPortsIn S₀ q p).mp hp).1
  exact M.degreeIn_le_three_of_broken hpath htop hbottom hpatom
    (fun hi => hb (hi (M.mem_segmentAtoms_of_seesAtom hsees)))

/-- After any cuts, a nonempty surviving part of a connected marked region
contains a degree-three atom whenever degree-two atoms have been removed.
The old and current states are explicit; no degree is inferred from a sum. -/
theorem toyThreeComp_exists_region_three (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S₀ A : Finset M.Atom} (hAS : A ⊆ S₀)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hmarked : ∃ n ∈ A, M.degreeIn S₀ n = 3)
    (st : UpState M) (hsub : st.remaining ⊆ S₀) (hmono : M.MonoProperty st)
    (hnoTwo : ∀ n ∈ st.remaining, M.degreeIn st.remaining n ≠ 2)
    (hne : (st.remaining ∩ A).Nonempty) :
    ((st.remaining ∩ A).filter fun n => M.degreeIn st.remaining n = 3).Nonempty := by
  classical
  have hreg := M.isRegular_of_isCMolecule hC
  have hconvert (q : M.Atom) (hq : q ∈ st.remaining ∩ A)
      (hqle : M.degreeIn st.remaining q ≤ 3) :
      q ∈ (st.remaining ∩ A).filter fun n => M.degreeIn st.remaining n = 3 := by
    have hqR := (Finset.mem_inter.mp hq).1
    have hlow := M.two_le_degreeIn_of_monoProperty hpath hacyclic hreg htop hbottom hmono hqR
    exact Finset.mem_filter.mpr ⟨hq, by have := hnoTwo q hqR; omega⟩
  by_cases hAsurvive : A ⊆ st.remaining
  · obtain ⟨q, hqA, hq3⟩ := hmarked
    have hqR := hAsurvive hqA
    have hdrop := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg hsub hqR
    exact ⟨q, hconvert q (Finset.mem_inter.mpr ⟨hqR, hqA⟩) (by omega)⟩
  · obtain ⟨a, haA, haR⟩ : ∃ a ∈ A, a ∉ st.remaining := by
      exact Finset.not_subset.mp hAsurvive
    obtain ⟨r, hr⟩ := hne
    obtain ⟨hrR, hrA⟩ := Finset.mem_inter.mp hr
    have hpathA := hAconn ⟨a, haA⟩ ⟨r, hrA⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hpathA
    obtain ⟨q, ⟨b, hb, hbq⟩, _⟩ := M.toy_last_boundary_on_path
      (A := A \ st.remaining) hpathA (Finset.mem_sdiff.mpr ⟨haA, haR⟩)
      (by intro h; exact (Finset.mem_sdiff.mp h).2 hrR)
    have hqA := (Finset.mem_sdiff.mp q.2).1
    have hqR : q.1 ∈ st.remaining := by
      by_contra hq
      exact (Finset.mem_sdiff.mp q.2).2 (Finset.mem_sdiff.mpr ⟨hqA, hq⟩)
    have hle := M.toy_degree_le_three_of_missing_neighbor hpath hacyclic hC htop hbottom
      (hAS hqA) (hAS (Finset.mem_sdiff.mp hb).1) (Finset.mem_sdiff.mp hb).2
      (M.bondAdjacent_symm hbq)
    exact ⟨q.1, hconvert q.1 (Finset.mem_inter.mpr ⟨hqR, hqA⟩) hle⟩

/-- The invariant of a fixed selected-region sweep. -/
structure ToyThreeCompSweepInvariant (M : RawIncidence) (S₀ A : Finset M.Atom)
    (st : ToyThreeCompState M) : Prop where
  stage : st.stage = .twoMarkSweep ∨ st.stage = .oneMarkSweep
  region : st.region = A
  remaining : st.up.remaining ⊆ S₀
  focus : st.up.focus ⊆ st.up.remaining ∩ A
  up : M.UpInvariant st.up
  mono : M.MonoProperty st.up

/-- A legal UP step never adds a surviving atom. -/
theorem toyUpStep_remaining_subset (M : RawIncidence)
    {st st' : UpState M} {cut : Finset M.Atom} (hstep : M.UpStep st cut st') :
    st'.remaining ⊆ st.remaining := by
  cases hstep <;> simp_all [Finset.erase_subset, Finset.sdiff_subset]

/-- A selected-region sweep has another genuine UP transition whenever
some region atom remains. -/
theorem toyThreeComp_sweep_progress (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S₀ A : Finset M.Atom} (hAS : A ⊆ S₀)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hmarked : ∃ n ∈ A, M.degreeIn S₀ n = 3)
    (hAbottom : M.ToyNoBottomIn S₀ A)
    (st : ToyThreeCompState M) (hinv : M.ToyThreeCompSweepInvariant S₀ A st)
    (hne : (st.up.remaining ∩ A).Nonempty) :
    ∃ cut st', M.ToyThreeCompStep st cut st' ∧ M.UpStep st.up cut st'.up ∧
      M.ToyThreeCompSweepInvariant S₀ A st' := by
  classical
  have hreg := M.isRegular_of_isCMolecule hC
  have hmonoNext {cut : Finset M.Atom} {up' : UpState M} (hs : M.UpStep st.up cut up') :=
    M.monoProperty_step hpath hacyclic hreg htop hbottom hs hinv.up hinv.mono
  have hremNext {cut : Finset M.Atom} {up' : UpState M} (hs : M.UpStep st.up cut up') :=
    (M.toyUpStep_remaining_subset hs).trans hinv.remaining
  by_cases hf : st.up.focus = ∅
  · by_cases htwo : ∃ n ∈ st.up.remaining, M.degreeIn st.up.remaining n = 2
    · obtain ⟨n, hn, hd⟩ := htwo
      have hup : M.UpStep st.up {n} ⟨st.up.remaining.erase n, ∅, ∅⟩ :=
        UpStep.degTwo hf hn hd
      exact ⟨{n}, _, ToyThreeCompStep.cutTwo (hinv.stage.elim Or.inl (fun h => Or.inr (Or.inl h))) hf hn hd, hup,
        hinv.stage, hinv.region, hremNext hup, by simp,
        hup.upInvariant hinv.up, hmonoNext hup⟩
    · have hnoTwo : ∀ n ∈ st.up.remaining, M.degreeIn st.up.remaining n ≠ 2 :=
        fun n hn hd => htwo ⟨n, hn, hd⟩
      have hthree := M.toyThreeComp_exists_region_three hpath hacyclic hC htop hbottom
        hAS hAconn hmarked st.up hinv.remaining hinv.mono hnoTwo hne
      obtain ⟨n, hlow⟩ := M.exists_isLowestIn hacyclic hthree
      have hnoTop : M.NoCTopFixedEndIn st.up.remaining st.up.remaining := by
        simpa only [hf, Finset.empty_sdiff, Finset.sdiff_empty] using hinv.mono.2
      have hAbottomNow := hAbottom.shrink M hinv.remaining
      have hup : M.UpStep st.up ∅
          ⟨st.up.remaining, M.descendantsIn st.up.remaining n, {n}⟩ :=
        UpStep.chooseDegThree hf hnoTwo
          (M.toy_region_lowest_three_is_global hC hnoTop hAbottomNow hlow)
      have hfocus : M.descendantsIn st.up.remaining n ⊆ st.up.remaining ∩ A :=
        M.toy_descendantsIn_subset_region hC hnoTop hAbottomNow
          (Finset.mem_filter.mp hlow.1).1
      have hlow' : M.IsLowestIn ((st.up.remaining ∩ st.region).filter fun m =>
          M.degreeIn st.up.remaining m = 3) n := hinv.region ▸ hlow
      exact ⟨∅, _, ToyThreeCompStep.chooseThree hinv.stage hf hnoTwo hlow', hup,
        hinv.stage, hinv.region, hinv.remaining, hfocus,
        hup.upInvariant hinv.up, hmonoNext hup⟩
  · obtain ⟨m, hhigh⟩ := M.exists_isHighestIn hacyclic (Finset.nonempty_iff_ne_empty.mpr hf)
    by_cases hpair : M.degreeIn st.up.remaining m = 3 ∧
        M.HasDegThreeOvNeighbour st.up.remaining m
    · obtain ⟨hmd, k, hk, hkm, hkd, hparent⟩ := hpair
      have hup : M.UpStep st.up {m, k}
          ⟨st.up.remaining \ {m, k}, st.up.focus \ {m, k}, st.up.anchor⟩ :=
        UpStep.cutPair hhigh hmd hk hkm hkd hparent
      refine ⟨{m, k}, _, ToyThreeCompStep.cutActive hinv.stage
        (Finset.nonempty_iff_ne_empty.mpr hf) (by simp) hup, hup,
        hinv.stage, hinv.region, hremNext hup, ?_, hup.upInvariant hinv.up, hmonoNext hup⟩
      intro n hn
      obtain ⟨hnfocus, hncut⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hnR, hnA⟩ := Finset.mem_inter.mp (hinv.focus hnfocus)
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hnR, hncut⟩, hnA⟩
    · have hup : M.UpStep st.up {m}
          ⟨st.up.remaining.erase m, st.up.focus.erase m, st.up.anchor⟩ :=
        UpStep.cutSingle hhigh hpair
      refine ⟨{m}, _, ToyThreeCompStep.cutActive hinv.stage
        (Finset.nonempty_iff_ne_empty.mpr hf) (by simp) hup, hup,
        hinv.stage, hinv.region, hremNext hup, ?_, hup.upInvariant hinv.up, hmonoNext hup⟩
      intro n hn
      obtain ⟨hne, hnfocus⟩ := Finset.mem_erase.mp hn
      obtain ⟨hnR, hnA⟩ := Finset.mem_inter.mp (hinv.focus hnfocus)
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hnR⟩, hnA⟩

/-- Definition 11.17(2)–(4) reaches the end of the selected region by actual
legal cuts, while preserving the established UP invariants. -/
theorem toyThreeComp_sweep_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S₀ A : Finset M.Atom} (hAS : A ⊆ S₀)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hmarked : ∃ n ∈ A, M.degreeIn S₀ n = 3)
    (hAbottom : M.ToyNoBottomIn S₀ A)
    (st : ToyThreeCompState M) (hinv : M.ToyThreeCompSweepInvariant S₀ A st) :
    ∃ steps fin, M.ToyThreeCompRun st steps fin ∧
      M.ToyUpRun st.up (steps.map fun entry => (entry.1.up, entry.2)) fin.up ∧
      M.ToyThreeCompSweepInvariant S₀ A fin ∧ fin.up.remaining ∩ A = ∅ ∧
      ∀ entry ∈ steps, entry.1.up.focus ⊆ A := by
  classical
  generalize hmeasure : M.upMeasure st.up = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hempty : st.up.remaining ∩ A = ∅
      · exact ⟨[], st, ToyThreeCompRun.nil st, ToyUpRun.nil st.up, hinv, hempty, by simp⟩
      · obtain ⟨cut, st', hs, hup, hinv'⟩ := M.toyThreeComp_sweep_progress
          hpath hacyclic hC htop hbottom hAS hAconn hmarked hAbottom st hinv
          (Finset.nonempty_iff_ne_empty.mpr hempty)
        have hlt : M.upMeasure st'.up < fuel := by
          rw [← hmeasure]
          exact hup.upMeasure_lt hinv.up.focus_subset
        obtain ⟨steps, fin, hrun, huprun, hfinInv, hfinEmpty, hfocusAll⟩ :=
          ih _ hlt st' hinv' rfl
        refine ⟨(st, cut) :: steps, fin, ToyThreeCompRun.cons hs hrun,
          ToyUpRun.cons hup huprun, hfinInv, hfinEmpty, ?_⟩
        intro entry hentry
        rcases List.mem_cons.mp hentry with rfl | htail
        · exact hinv.focus.trans Finset.inter_subset_right
        · exact hfocusAll entry htail

/-- Definition 11.17(1)–(4): a selected connected no-bottom set containing
exactly two marked atoms admits a finite source-prescribed sweep, with every
actual piece elementary. The conclusion ends before the separate component
cleanup in step (5). -/
theorem toyThreeComp_selected_region_sweep (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (S A : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hAbottom : M.ToyNoBottomIn S A)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2) :
    ∃ steps fin, M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin ∧
      fin.up.remaining ∩ A = ∅ ∧ fin.up.focus = ∅ ∧
      ∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2 := by
  classical
  let start : ToyThreeCompState M := ⟨⟨S, ∅, ∅⟩, A, .twoMarkSweep⟩
  have hmarked : ∃ n ∈ A, M.degreeIn S n = 3 := by
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
    exact ⟨n, (Finset.mem_inter.mp hn).1,
      ((M.mem_toyDegreeThreeAtoms S n).mp (Finset.mem_inter.mp hn).2).2⟩
  have huinv : M.UpInvariant start.up :=
    ⟨by simp [start], Or.inl ⟨rfl, rfl⟩,
      fun n hn => False.elim ((Finset.singleton_ne_empty n) hn.symm)⟩
  have hmono : M.MonoProperty start.up := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp [start] at hp
    · simpa only [start, Finset.empty_sdiff, Finset.sdiff_empty] using hnoTop
  have hinv : M.ToyThreeCompSweepInvariant S A start :=
    ⟨Or.inl rfl, rfl, Finset.Subset.refl _, by simp [start], huinv, hmono⟩
  obtain ⟨steps, fin, hrun, huprun, hfinInv, hfin, _⟩ := M.toyThreeComp_sweep_exists
    hpath hacyclic hC htop hbottom hAbottom.1 hAconn hmarked hAbottom start hinv
  have hselect : M.ToyThreeCompStep (M.toyThreeCompInitial S) ∅ start :=
    ToyThreeCompStep.select rfl rfl hAbottom hAconn htwo
  refine ⟨(M.toyThreeCompInitial S, ∅) :: steps, fin,
    ToyThreeCompRun.cons hselect hrun, hfin, ?_, ?_⟩
  · exact Finset.subset_empty.mp (hfin ▸ hfinInv.focus)
  · intro entry hentry hnonempty
    rcases List.mem_cons.mp hentry with rfl | htail
    · exact False.elim (Finset.not_nonempty_empty hnonempty)
    · have hmem : (entry.1.up, entry.2) ∈
          steps.map (fun e => (e.1.up, e.2)) := List.mem_map.mpr ⟨entry, htail, rfl⟩
      exact (huprun.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
        htop hbottom h104 huinv hmono _ hmem).2.2 hnonempty

end Boltzmann.Molecule.RawIncidence
