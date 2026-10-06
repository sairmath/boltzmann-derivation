module

public import Boltzmann.Molecule.Cutting.ToyModels

/-!
# Structural phase splitting of actual 3COMPUP traces

These lemmas split the existing finite run and preserve every original
state, empty administrative cut, nonempty cut, and their order. The first
exit from a sweep is its actual `finishSweep`; the first exit from cleanup
and its one-mark sweeps is the actual `finishCleanup`. Later sweeps may
have their own finish steps. No elementarity, gain, or potential statement
is assumed in these structural decompositions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Split an actual run at its first exit from a predicate on existing
stages. The whole preceding trace, including its final source state, stays
inside the predicate. -/
theorem ToyThreeCompRun.split_first_stage_exit
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin) (P : ToyThreeCompStage → Prop)
    (hstart : P st.stage) (hfinal : ¬ P fin.stage) :
    ∃ front before cut after suffix,
      steps = front ++ (before, cut) :: suffix ∧
      M.ToyThreeCompRun st front before ∧
      (∀ entry ∈ front, P entry.1.stage) ∧ P before.stage ∧
      M.ToyThreeCompStep before cut after ∧ ¬ P after.stage ∧
      M.ToyThreeCompRun after suffix fin := by
  classical
  induction hrun with
  | nil => exact False.elim (hfinal hstart)
  | @cons st next fin cut steps hstep htail ih =>
      by_cases hnext : P next.stage
      · obtain ⟨front, before, exitCut, after, suffix, hlist, hprefix,
          hentries, hbefore, hexit, hafter, hsuffix⟩ := ih hnext hfinal
        refine ⟨(st, cut) :: front, before, exitCut, after, suffix, ?_,
          .cons hstep hprefix, ?_, hbefore, hexit, hafter, hsuffix⟩
        · simp only [List.cons_append, hlist]
        · intro entry hentry
          rcases List.mem_cons.mp hentry with rfl | hmem
          · exact hstart
          · exact hentries entry hmem
      · exact ⟨[], st, cut, next, steps, rfl, .nil _, by simp,
          hstart, hstep, hnext, htail⟩

/-- The only step changing a sweep's stage is the literal empty
`finishSweep` transition, with its original termination conditions. -/
theorem ToyThreeCompStep.sweep_exit
    {st next : ToyThreeCompState M} {cut : Finset M.Atom}
    (hstep : M.ToyThreeCompStep st cut next)
    (hsweep : st.stage = .twoMarkSweep ∨ st.stage = .oneMarkSweep)
    (hchange : next.stage ≠ st.stage) :
    cut = ∅ ∧ st.up.focus = ∅ ∧ st.up.remaining ∩ st.region = ∅ ∧
      next = ⟨⟨st.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩ := by
  cases hstep <;> simp_all

/-- The first exit from a sweep retains its exact front and its single
boundary finish step. This does not exclude later sweeps in the suffix. -/
theorem ToyThreeCompRun.split_first_finishSweep
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hsweep : st.stage = .twoMarkSweep ∨ st.stage = .oneMarkSweep)
    (hfinal : fin.stage ≠ st.stage) :
    ∃ front before suffix,
      steps = front ++ (before, ∅) :: suffix ∧
      M.ToyThreeCompRun st front before ∧
      (∀ entry ∈ front, entry.1.stage = st.stage) ∧ before.stage = st.stage ∧
      before.up.focus = ∅ ∧ before.up.remaining ∩ before.region = ∅ ∧
      M.ToyThreeCompStep before ∅ ⟨⟨before.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩ ∧
      M.ToyThreeCompRun ⟨⟨before.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩ suffix fin := by
  obtain ⟨front, before, cut, after, suffix, hlist, hprefix, hentries,
      hbefore, hstep, hafter, hsuffix⟩ :=
    hrun.split_first_stage_exit (fun stage => stage = st.stage) rfl hfinal
  have hbeforeSweep : before.stage = .twoMarkSweep ∨ before.stage = .oneMarkSweep := by
    simpa only [hbefore] using hsweep
  have hchange : after.stage ≠ before.stage := by simpa only [hbefore] using hafter
  obtain ⟨rfl, hfocus, hregion, rfl⟩ := hstep.sweep_exit hbeforeSweep hchange
  exact ⟨front, before, suffix, hlist, hprefix, hentries, hbefore,
    hfocus, hregion, hstep, hsuffix⟩

/-- The only exit from cleanup together with its one-mark sweeps is the
literal empty `finishCleanup` step returning to selection. -/
theorem ToyThreeCompStep.cleanup_exit
    {st next : ToyThreeCompState M} {cut : Finset M.Atom}
    (hstep : M.ToyThreeCompStep st cut next)
    (hcleanup : st.stage = .cleanup ∨ st.stage = .oneMarkSweep)
    (hchange : ¬ (next.stage = .cleanup ∨ next.stage = .oneMarkSweep)) :
    cut = ∅ ∧ st.stage = .cleanup ∧ st.up.focus = ∅ ∧
      (∀ atom ∈ st.up.remaining, M.degreeIn st.up.remaining atom ≠ 2) ∧
      (∀ component : M.BondComponent st.up.remaining,
        (M.toyBondComponentAtoms st.up.remaining component ∩
          M.toyDegreeThreeAtoms st.up.remaining).card ≠ 1) ∧
      next = M.toyThreeCompInitial st.up.remaining := by
  cases hstep <;> simp_all [toyThreeCompInitial]

/-- An actual cleanup-to-selection run splits at its first
`finishCleanup`, including any intervening one-mark component sweeps. -/
theorem ToyThreeCompRun.split_first_finishCleanup
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hcleanup : st.stage = .cleanup) (hfinal : fin.stage = .selectRegion) :
    ∃ front before suffix,
      steps = front ++ (before, ∅) :: suffix ∧
      M.ToyThreeCompRun st front before ∧
      (∀ entry ∈ front,
        entry.1.stage = .cleanup ∨ entry.1.stage = .oneMarkSweep) ∧
      before.stage = .cleanup ∧ before.up.focus = ∅ ∧
      (∀ atom ∈ before.up.remaining, M.degreeIn before.up.remaining atom ≠ 2) ∧
      (∀ component : M.BondComponent before.up.remaining,
        (M.toyBondComponentAtoms before.up.remaining component ∩
          M.toyDegreeThreeAtoms before.up.remaining).card ≠ 1) ∧
      M.ToyThreeCompStep before ∅ (M.toyThreeCompInitial before.up.remaining) ∧
      M.ToyThreeCompRun (M.toyThreeCompInitial before.up.remaining) suffix fin := by
  obtain ⟨front, before, cut, after, suffix, hlist, hprefix, hentries,
      hbefore, hstep, hafter, hsuffix⟩ :=
    hrun.split_first_stage_exit
      (fun stage => stage = .cleanup ∨ stage = .oneMarkSweep)
      (Or.inl hcleanup) (by simp [hfinal])
  obtain ⟨rfl, hstage, hfocus, hnoTwo, hnoOne, rfl⟩ := hstep.cleanup_exit hbefore hafter
  exact ⟨front, before, suffix, hlist, hprefix, hentries, hstage,
    hfocus, hnoTwo, hnoOne, hstep, hsuffix⟩

/-- Any step out of selection carries the actual selected region and
all its original Definition 11.17 selection conditions. -/
theorem ToyThreeCompStep.select_of_stage
    {st next : ToyThreeCompState M} {cut : Finset M.Atom}
    (hstep : M.ToyThreeCompStep st cut next) (hstage : st.stage = .selectRegion) :
    ∃ A, st.up.focus = ∅ ∧ M.ToyNoBottomIn st.up.remaining A ∧
      (M.bondSimpleGraph A).Preconnected ∧
      (A ∩ M.toyDegreeThreeAtoms st.up.remaining).card = 2 ∧
      cut = ∅ ∧ next = ⟨st.up, A, .twoMarkSweep⟩ := by
  cases hstep <;> simp_all

/-- The first complete select/sweep/cleanup round of an arbitrary nonempty
run returning to selection. Every subtrace is extracted from the original
list; no constructed replacement execution is substituted for it. -/
theorem ToyThreeCompRun.split_select_round
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hstart : st.stage = .selectRegion) (hfinal : fin.stage = .selectRegion)
    (hne : steps ≠ []) :
    ∃ A sweep sweepEnd cleanup cleanupEnd suffix,
      steps = (st, ∅) :: (sweep ++ (sweepEnd, ∅) ::
        (cleanup ++ (cleanupEnd, ∅) :: suffix)) ∧
      st.up.focus = ∅ ∧ M.ToyNoBottomIn st.up.remaining A ∧
      (M.bondSimpleGraph A).Preconnected ∧
      (A ∩ M.toyDegreeThreeAtoms st.up.remaining).card = 2 ∧
      M.ToyThreeCompStep st ∅ ⟨st.up, A, .twoMarkSweep⟩ ∧
      M.ToyThreeCompRun ⟨st.up, A, .twoMarkSweep⟩ sweep sweepEnd ∧
      (∀ entry ∈ sweep, entry.1.stage = .twoMarkSweep) ∧
      sweepEnd.stage = .twoMarkSweep ∧
      sweepEnd.up.focus = ∅ ∧ sweepEnd.up.remaining ∩ sweepEnd.region = ∅ ∧
      M.ToyThreeCompStep sweepEnd ∅
        ⟨⟨sweepEnd.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩ ∧
      M.ToyThreeCompRun ⟨⟨sweepEnd.up.remaining, ∅, ∅⟩, ∅, .cleanup⟩ cleanup cleanupEnd ∧
      (∀ entry ∈ cleanup,
        entry.1.stage = .cleanup ∨ entry.1.stage = .oneMarkSweep) ∧
      cleanupEnd.stage = .cleanup ∧
      M.ToyThreeCompStep cleanupEnd ∅ (M.toyThreeCompInitial cleanupEnd.up.remaining) ∧
      M.ToyThreeCompRun (M.toyThreeCompInitial cleanupEnd.up.remaining) suffix fin := by
  cases hrun with
  | nil => exact False.elim (hne rfl)
  | @cons st next fin cut rest hselect hrest =>
      obtain ⟨A, hfocus, hbottom, hconn, hmarks, rfl, rfl⟩ :=
        hselect.select_of_stage hstart
      obtain ⟨sweep, sweepEnd, afterSweep, hsweepList, hsweepRun, hsweepEntries,
          hsweepStage, hsweepFocus, hsweepRegion, hfinishSweep, hafterSweep⟩ :=
        hrest.split_first_finishSweep (Or.inl rfl) (by simp [hfinal])
      obtain ⟨cleanup, cleanupEnd, suffix, hcleanupList, hcleanupRun, hcleanupEntries,
          hcleanupStage, _, _, _, hfinishCleanup, hsuffix⟩ :=
        hafterSweep.split_first_finishCleanup rfl hfinal
      refine ⟨A, sweep, sweepEnd, cleanup, cleanupEnd, suffix, ?_,
        hfocus, hbottom, hconn, hmarks, hselect, hsweepRun, hsweepEntries,
        hsweepStage, hsweepFocus, hsweepRegion, hfinishSweep, hcleanupRun,
        hcleanupEntries, hcleanupStage, hfinishCleanup, hsuffix⟩
      rw [hsweepList, hcleanupList]

end Boltzmann.Molecule.RawIncidence
