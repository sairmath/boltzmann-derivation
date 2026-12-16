module

public import Boltzmann.Molecule.Cutting.ToyThreeCompRun

/-!
# Definition 11.17: every legal fixed-region sweep

The source leaves each lowest atom, highest atom, and eligible partner as a
choice.  Here the supplied step or run is arbitrary.  Its existing sweep
invariant is propagated through that very execution, and its projection is
an actual UP trace on the same pre-cut states and original cut atoms.
No output shape or numerical count is required as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every legal step that stays in a marked-region sweep is an actual UP
step and preserves the existing sweep invariant.  The syntactic
`chooseAnyInOne` fallback is impossible in a valid nonempty marked region. -/
theorem toyThreeComp_sweep_step_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S₀ A : Finset M.Atom} (hAS : A ⊆ S₀)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hmarked : ∃ n ∈ A, M.degreeIn S₀ n = 3)
    (hAbottom : M.ToyNoBottomIn S₀ A)
    {st st' : ToyThreeCompState M} {cut : Finset M.Atom}
    (hinv : M.ToyThreeCompSweepInvariant S₀ A st)
    (hstep : M.ToyThreeCompStep st cut st')
    (hstage' : st'.stage = .twoMarkSweep ∨ st'.stage = .oneMarkSweep) :
    M.UpStep st.up cut st'.up ∧ M.ToyThreeCompSweepInvariant S₀ A st' := by
  have hnext {cut : Finset M.Atom} {next : ToyThreeCompState M}
      (hup : M.UpStep st.up cut next.up)
      (hstage : next.stage = .twoMarkSweep ∨ next.stage = .oneMarkSweep)
      (hregion : next.region = A)
      (hfocus : next.up.focus ⊆ next.up.remaining ∩ A) :
      M.UpStep st.up cut next.up ∧ M.ToyThreeCompSweepInvariant S₀ A next :=
    ⟨hup, hstage, hregion, (M.toyUpStep_remaining_subset hup).trans hinv.remaining,
      hfocus, hup.upInvariant hinv.up,
      M.monoProperty_step hpath hacyclic (M.isRegular_of_isCMolecule hC)
        htop hbottom hup hinv.up hinv.mono⟩
  cases hstep with
  | select hstage _ _ _ _ =>
      rcases hinv.stage with hs | hs <;> simp_all
  | @chooseThree n hstage hfocus hnoTwo hlow =>
      have hnoTop : M.NoCTopFixedEndIn st.up.remaining st.up.remaining := by
        simpa only [hfocus, Finset.empty_sdiff, Finset.sdiff_empty] using hinv.mono.2
      have hlocal : M.ToyNoBottomIn st.up.remaining (st.up.remaining ∩ st.region) := by
        rw [hinv.region]
        exact hAbottom.shrink M hinv.remaining
      have hup := M.toyThreeComp_chooseThree_is_upStep hC hnoTop hlocal hfocus hnoTwo hlow
      apply hnext (next := ⟨_, st.region, st.stage⟩) hup hstage hinv.region
      have hd := M.toy_descendantsIn_subset_region hC hnoTop hlocal
        (Finset.mem_filter.mp hlow.1).1
      simpa only [hinv.region] using hd
  | @chooseAnyInOne n _ _ hnoTwo hnoThree hlow =>
      have hnonempty : (st.up.remaining ∩ A).Nonempty := by
        rw [← hinv.region]
        exact ⟨n, hlow.1⟩
      obtain ⟨m, hm⟩ := M.toyThreeComp_exists_region_three hpath hacyclic hC htop hbottom
        hAS hAconn hmarked st.up hinv.remaining hinv.mono hnoTwo hnonempty
      obtain ⟨hmR, hm3⟩ := Finset.mem_filter.mp hm
      have hmRegion : m ∈ st.up.remaining ∩ st.region := by
        simpa only [hinv.region] using hmR
      exact False.elim (hnoThree m hmRegion hm3)
  | cutActive hstage hactive _ hup =>
      apply hnext (next := ⟨_, st.region, st.stage⟩) hup hstage hinv.region
      cases hup with
      | degTwo => exact Finset.empty_subset _
      | chooseDegThree hf _ _ =>
          exact False.elim ((Finset.nonempty_iff_ne_empty.mp hactive) hf)
      | chooseAny hf _ _ _ =>
          exact False.elim ((Finset.nonempty_iff_ne_empty.mp hactive) hf)
      | cutSingle =>
          intro n hn
          obtain ⟨hne, hnf⟩ := Finset.mem_erase.mp hn
          obtain ⟨hnR, hnA⟩ := Finset.mem_inter.mp (hinv.focus hnf)
          exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hnR⟩, hnA⟩
      | cutPair =>
          intro n hn
          obtain ⟨hnf, hncut⟩ := Finset.mem_sdiff.mp hn
          obtain ⟨hnR, hnA⟩ := Finset.mem_inter.mp (hinv.focus hnf)
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hnR, hncut⟩, hnA⟩
  | cutTwo _ hfocus hn hdegree =>
      exact hnext (next := ⟨_, st.region, st.stage⟩)
        (UpStep.degTwo hfocus hn hdegree) hinv.stage hinv.region
        (Finset.empty_subset _)
  | finishSweep => simp at hstage'
  | chooseOneComponent hstage _ _ _ =>
      rcases hinv.stage with hs | hs <;> simp_all
  | finishCleanup hstage _ _ _ =>
      rcases hinv.stage with hs | hs <;> simp_all

/-- A supplied legal run contained in the two sweep stages projects exactly
to UP.  Every intermediate state and the final state satisfy the existing
invariant for the original fixed region. -/
theorem ToyThreeCompRun.sweep_spec (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S₀ A : Finset M.Atom} (hAS : A ⊆ S₀)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hmarked : ∃ n ∈ A, M.degreeIn S₀ n = 3)
    (hAbottom : M.ToyNoBottomIn S₀ A)
    {st fin : ToyThreeCompState M} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hinv : M.ToyThreeCompSweepInvariant S₀ A st)
    (hstage : ∀ entry ∈ steps,
      entry.1.stage = .twoMarkSweep ∨ entry.1.stage = .oneMarkSweep)
    (hfinStage : fin.stage = .twoMarkSweep ∨ fin.stage = .oneMarkSweep) :
    M.ToyUpRun st.up (steps.map fun e => (e.1.up, e.2)) fin.up ∧
      M.ToyThreeCompSweepInvariant S₀ A fin ∧
      ∀ entry ∈ steps, M.ToyThreeCompSweepInvariant S₀ A entry.1 := by
  induction hrun with
  | nil => exact ⟨ToyUpRun.nil _, hinv, by simp⟩
  | @cons st next fin cut rest hstep hrest ih =>
      have hnextStage : next.stage = .twoMarkSweep ∨ next.stage = .oneMarkSweep := by
        cases hrest with
        | nil => exact hfinStage
        | cons => exact hstage _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      obtain ⟨hup, hnext⟩ := M.toyThreeComp_sweep_step_spec hpath hacyclic hC htop hbottom
        hAS hAconn hmarked hAbottom hinv hstep hnextStage
      obtain ⟨hraw, hfinal, hentries⟩ := ih hnext
        (fun entry he => hstage entry (List.mem_cons_of_mem _ he)) hfinStage
      refine ⟨ToyUpRun.cons hup hraw, hfinal, ?_⟩
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact hinv
      · exact hentries entry he

/-- Elementarity holds for every nonempty output of an arbitrary legal
fixed-region sweep, on the literal pre-cut remaining carrier. -/
theorem ToyThreeCompRun.sweep_elementary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {S₀ A : Finset M.Atom} (hAS : A ⊆ S₀)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hmarked : ∃ n ∈ A, M.degreeIn S₀ n = 3)
    (hAbottom : M.ToyNoBottomIn S₀ A)
    {st fin : ToyThreeCompState M} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hinv : M.ToyThreeCompSweepInvariant S₀ A st)
    (hstage : ∀ entry ∈ steps,
      entry.1.stage = .twoMarkSweep ∨ entry.1.stage = .oneMarkSweep)
    (hfinStage : fin.stage = .twoMarkSweep ∨ fin.stage = .oneMarkSweep) :
    ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsElementary entry.1.up.remaining entry.2 := by
  obtain ⟨hraw, _, _⟩ := hrun.sweep_spec M hpath hacyclic hC htop hbottom
    hAS hAconn hmarked hAbottom hinv hstage hfinStage
  intro entry he hne
  exact (hraw.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
    htop hbottom h104 hinv.up hinv.mono _ (List.mem_map.mpr ⟨entry, he, rfl⟩)).2.2 hne

end Boltzmann.Molecule.RawIncidence
