module

public import Boltzmann.Molecule.Cutting.ToyThreeCompSupport

/-!
# Section 11: the exact support of one region sweep and degree-two cleanup

Locked source: arXiv:2408.07818v3, printed pages 115–118,
Definition 11.17(1)–(5), before removal of one-mark components.

The legal sweep is followed by terminating degree-two cleanup. The resulting
state is proved to be exactly `S \ B`, not an abstract state with the desired
counts. Elementarity is inherited along the same recorded UP cuts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every actual UP transition has its recorded set difference effect. -/
theorem toyThreeComp_upStep_remaining {st st' : UpState M}
    {cut : Finset M.Atom} (hstep : M.UpStep st cut st') :
    st'.remaining = st.remaining \ cut := by
  cases hstep <;> simp [Finset.sdiff_singleton_eq_erase]

/-- Along a recorded region sweep, the actual complement of `B` always
survives. The support theorem is applied to each cut before proceeding. -/
theorem ToyUpRun.threeComp_complement_survives (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A)
    (hRS : st.remaining ⊆ S) (hremain : S \ M.toyThreeClosure S A ⊆ st.remaining) :
    S \ M.toyThreeClosure S A ⊆ fin.remaining := by
  induction hrun with
  | nil => exact hremain
  | @cons st st' fin cut steps hstep _ ih =>
      have hcut := M.toyThreeComp_upStep_cut_subset_closure hpath hacyclic hC h104
        hAS hforest hA hAconn hdeg hstep hinv (hfocus _ (List.mem_cons_self ..)) hRS hremain
      have hremain' : S \ M.toyThreeClosure S A ⊆ st'.remaining := by
        rw [toyThreeComp_upStep_remaining hstep]
        intro n hn
        exact Finset.mem_sdiff.mpr ⟨hremain hn, fun hncut =>
          (Finset.mem_sdiff.mp hn).2 (hcut hncut)⟩
      exact ih (hstep.upInvariant hinv)
        (fun entry he => hfocus entry (List.mem_cons_of_mem _ he))
        ((M.toyUpStep_remaining_subset hstep).trans hRS) hremain'

/-- Appending recorded 3COMPUP executions preserves their exact cuts. -/
theorem ToyThreeCompRun.append {st mid fin : ToyThreeCompState M}
    {left right : List (ToyThreeCompState M × Finset M.Atom)}
    (hleft : M.ToyThreeCompRun st left mid) (hright : M.ToyThreeCompRun mid right fin) :
    M.ToyThreeCompRun st (left ++ right) fin := by
  induction hleft with
  | nil => exact hright
  | cons hs _ ih => exact ToyThreeCompRun.cons hs (ih hright)

/-- The invariants of the degree-two portion of Definition 11.17(5). -/
structure ToyThreeCompCleanupInvariant (M : RawIncidence) (S A : Finset M.Atom)
    (st : ToyThreeCompState M) : Prop where
  stage : st.stage = .cleanup
  focus : st.up.focus = ∅
  remaining : st.up.remaining ⊆ S
  complement : S \ M.toyThreeClosure S A ⊆ st.up.remaining
  up : M.UpInvariant st.up
  mono : M.MonoProperty st.up

/-- Degree-two cleanup terminates, cuts only inside `B`, and remains an
actual recorded UP execution on its atom carriers. -/
theorem toyThreeComp_cleanup_twos_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (st : ToyThreeCompState M) (hinv : M.ToyThreeCompCleanupInvariant S A st) :
    ∃ steps fin, M.ToyThreeCompRun st steps fin ∧
      M.ToyUpRun st.up (steps.map fun entry => (entry.1.up, entry.2)) fin.up ∧
      M.ToyThreeCompCleanupInvariant S A fin ∧ fin.up.remaining ⊆ st.up.remaining ∧
      (∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n ≠ 2) ∧
      ∀ entry ∈ steps, entry.1.up.focus = ∅ := by
  classical
  generalize hmeasure : st.up.remaining.card = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases htwo : ∃ n ∈ st.up.remaining, M.degreeIn st.up.remaining n = 2
      · obtain ⟨n, hn, hd⟩ := htwo
        let next : ToyThreeCompState M :=
          ⟨⟨st.up.remaining.erase n, ∅, ∅⟩, st.region, st.stage⟩
        have hup : M.UpStep st.up {n} next.up := UpStep.degTwo hinv.focus hn hd
        have hs : M.ToyThreeCompStep st {n} next :=
          ToyThreeCompStep.cutTwo (Or.inr (Or.inr hinv.stage)) hinv.focus hn hd
        have hcut := M.toyThreeComp_upStep_cut_subset_closure hpath hacyclic hC h104
          hAS hforest hA hAconn hdeg hup hinv.up (by rw [hinv.focus]; simp)
          hinv.remaining hinv.complement
        have hcomp : S \ M.toyThreeClosure S A ⊆ next.up.remaining := by
          intro q hq
          exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hq).2
            (heq ▸ hcut (Finset.mem_singleton_self n)), hinv.complement hq⟩
        have hinv' : M.ToyThreeCompCleanupInvariant S A next :=
          ⟨hinv.stage, rfl, (Finset.erase_subset n st.up.remaining).trans hinv.remaining,
            hcomp, hup.upInvariant hinv.up,
            M.monoProperty_step hpath hacyclic (M.isRegular_of_isCMolecule hC)
              htop hbottom hup hinv.up hinv.mono⟩
        have hlt : next.up.remaining.card < fuel := by
          have hc := Finset.card_erase_lt_of_mem hn
          change (st.up.remaining.erase n).card < fuel
          omega
        obtain ⟨steps, fin, hrun, huprun, hfin, hsub, hnoTwo, hfocusAll⟩ := ih _ hlt next hinv' rfl
        refine ⟨(st, {n}) :: steps, fin, ToyThreeCompRun.cons hs hrun,
          ToyUpRun.cons hup huprun, hfin, hsub.trans (Finset.erase_subset n st.up.remaining), hnoTwo, ?_⟩
        intro entry he
        rcases List.mem_cons.mp he with rfl | he
        · exact hinv.focus
        · exact hfocusAll entry he
      · exact ⟨[], st, ToyThreeCompRun.nil st, ToyUpRun.nil st.up, hinv,
          Finset.Subset.refl _, (fun n hn hd => htwo ⟨n, hn, hd⟩), by simp⟩

/-- The source's exact-`B` assertion is realized by a legal sequence:
select `A`, perform the restricted UP sweep, and finish degree-two cleanup.
Every recorded nonempty cut is elementary, and the resulting carrier is
exactly `S \ B`. Removal of one-mark components is the remaining part of (5). -/
theorem toyThreeComp_cut_exact_closure_phases (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (S A : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    ∃ steps fin, M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin ∧
      fin.up.remaining = S \ M.toyThreeClosure S A ∧ fin.up.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      (∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2) ∧
      fin.stage = .cleanup ∧
      ∃ sweep mid cleanup,
        steps = (M.toyThreeCompInitial S, ∅) :: sweep ++ (mid, ∅) :: cleanup ∧
        M.ToyUpRun ⟨S, ∅, ∅⟩ (sweep.map fun e => (e.1.up, e.2)) mid.up ∧
        M.ToyUpRun ⟨mid.up.remaining, ∅, ∅⟩ (cleanup.map fun e => (e.1.up, e.2)) fin.up ∧
        mid.up.focus = ∅ ∧ (∀ entry ∈ sweep, entry.1.up.focus ⊆ A) ∧
        ∀ entry ∈ cleanup, entry.1.up.focus = ∅ := by
  classical
  have hmarked : ∃ n ∈ A, M.degreeIn S n = 3 := by
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
    exact ⟨n, (Finset.mem_inter.mp hn).1,
      ((M.mem_toyDegreeThreeAtoms S n).mp (Finset.mem_inter.mp hn).2).2⟩
  have hA : A.Nonempty := ⟨hmarked.choose, hmarked.choose_spec.1⟩
  let start : ToyThreeCompState M := ⟨⟨S, ∅, ∅⟩, A, .twoMarkSweep⟩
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
  obtain ⟨sweep, mid, hsweep, hupsweep, hmid, hregionEmpty, hfocusAll⟩ :=
    M.toyThreeComp_sweep_exists hpath hacyclic hC htop hbottom hAbottom.1
      hAconn hmarked hAbottom start hinv
  have hcomp : S \ M.toyThreeClosure S A ⊆ mid.up.remaining :=
    hupsweep.threeComp_complement_survives M hpath hacyclic hC h104 hAbottom.1
      hforest hA hAconn hdeg huinv (by
        intro entry hentry
        obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hentry
        exact hfocusAll old hold) (Finset.Subset.refl _) Finset.sdiff_subset
  have hmidFocus : mid.up.focus = ∅ := Finset.subset_empty.mp (hregionEmpty ▸ hmid.focus)
  let clean : ToyThreeCompState M := ⟨⟨mid.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩
  have hcleanUp : M.UpInvariant clean.up :=
    ⟨by simp [clean], Or.inl ⟨rfl, rfl⟩,
      fun n hn => False.elim ((Finset.singleton_ne_empty n) hn.symm)⟩
  have hcleanMono : M.MonoProperty clean.up := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp [clean] at hp
    · simpa only [clean, hmidFocus, Finset.empty_sdiff, Finset.sdiff_empty] using hmid.mono.2
  have hcleanInv : M.ToyThreeCompCleanupInvariant S A clean :=
    ⟨rfl, rfl, hmid.remaining, hcomp, hcleanUp, hcleanMono⟩
  obtain ⟨cleanup, fin, hcleanup, hupcleanup, hfin, hfinalSub, hnoTwo, hcleanupFocus⟩ :=
    M.toyThreeComp_cleanup_twos_exists hpath hacyclic hC htop hbottom h104 hAbottom.1
      hforest hA hAconn hdeg clean hcleanInv
  have hfinalA : ∀ n ∈ A, n ∉ fin.up.remaining := by
    intro n hnA hnR
    have hnmid := hfinalSub hnR
    exact Finset.notMem_empty n (hregionEmpty ▸ Finset.mem_inter.mpr ⟨hnmid, hnA⟩)
  have hdegreeFinal : ∀ n ∈ fin.up.remaining, 3 ≤ M.degreeIn fin.up.remaining n := by
    intro n hn
    have hlow := M.two_le_degreeIn_of_monoProperty hpath hacyclic (M.isRegular_of_isCMolecule hC)
      htop hbottom hfin.mono hn
    have hne := hnoTwo n hn
    omega
  have hBremoved := M.toyThreeClosure_removed_after_region_and_twos hpath hacyclic hC
    hAbottom.1 hfin.remaining hfinalA hdegreeFinal
  have hstate : fin.up.remaining = S \ M.toyThreeClosure S A := by
    apply Finset.Subset.antisymm _ hfin.complement
    intro n hn
    exact Finset.mem_sdiff.mpr ⟨hfin.remaining hn, fun hnB => hBremoved n hnB hn⟩
  have hselect : M.ToyThreeCompStep (M.toyThreeCompInitial S) ∅ start :=
    ToyThreeCompStep.select rfl rfl hAbottom hAconn htwo
  have hfinish : M.ToyThreeCompStep mid ∅ clean :=
    ToyThreeCompStep.finishSweep hmid.stage hmidFocus (hmid.region ▸ hregionEmpty)
  refine ⟨(M.toyThreeCompInitial S, ∅) :: sweep ++ (mid, ∅) :: cleanup, fin,
    ToyThreeCompRun.cons hselect (hsweep.append (ToyThreeCompRun.cons hfinish hcleanup)),
    hstate, hfin.focus, ?_, ?_, hfin.stage, ?_⟩
  · simpa only [hfin.focus, Finset.empty_sdiff, Finset.sdiff_empty] using hfin.mono.2
  · intro entry hentry hnonempty
    rcases List.mem_cons.mp hentry with rfl | hentry
    · exact False.elim (Finset.not_nonempty_empty hnonempty)
    · rcases List.mem_append.mp hentry with hs | hc
      · have hm : (entry.1.up, entry.2) ∈ sweep.map (fun e => (e.1.up, e.2)) :=
          List.mem_map.mpr ⟨entry, hs, rfl⟩
        exact (hupsweep.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
          htop hbottom h104 huinv hmono _ hm).2.2 hnonempty
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact False.elim (Finset.not_nonempty_empty hnonempty)
        · have hm : (entry.1.up, entry.2) ∈ cleanup.map (fun e => (e.1.up, e.2)) :=
            List.mem_map.mpr ⟨entry, hc, rfl⟩
          exact (hupcleanup.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
            htop hbottom h104 hcleanUp hcleanMono _ hm).2.2 hnonempty

  · exact ⟨sweep, mid, cleanup, rfl, hupsweep, hupcleanup, hmidFocus, hfocusAll, hcleanupFocus⟩

/-- Definition 11.17's selected-region sweep and degree-two cleanup realize
the exact marked closure carrier and elementary cuts. -/
theorem toyThreeComp_cut_exact_closure (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (S A : Finset M.Atom) (hnoTop : M.NoCTopFixedEndIn S S)
    (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    ∃ steps fin, M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin ∧
      fin.up.remaining = S \ M.toyThreeClosure S A ∧ fin.up.focus = ∅ ∧
      M.NoCTopFixedEndIn fin.up.remaining fin.up.remaining ∧
      ∀ entry ∈ steps, entry.2.Nonempty →
        M.PieceIsElementary entry.1.up.remaining entry.2 := by
  obtain ⟨steps, fin, hrun, hrem, hfocus, htopFin, helem, _, _⟩ :=
    M.toyThreeComp_cut_exact_closure_phases hpath hacyclic hC htop hbottom h104 S A
      hnoTop hAbottom hforest hAconn htwo hdeg
  exact ⟨steps, fin, hrun, hrem, hfocus, htopFin, helem⟩

end Boltzmann.Molecule.RawIncidence
