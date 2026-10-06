module

public import Boltzmann.Molecule.Cutting.ToyModels

/-!
# Actual execution carriers for Definition 11.21

The lower phase cuts at most one lower atom at a time, even when its output
is a pair. All output identities and their chronological order are retained
in the existing `ToyTwoConnRun`. The proofs below make no elementary-output
or numerical gain assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Carrier bookkeeping for the two actual phases. This records surviving
sets and focused atoms, without assuming degrees or elementary outputs. -/
structure ToyTwoConnCarrierInvariant (M : RawIncidence) (U D : Finset M.Atom)
    (st : ToyTwoConnState M) : Prop where
  remaining : st.up.remaining ⊆ U ∪ D
  focus : st.up.focus ⊆ st.up.remaining
  lowerFocus : st.stage = .lower → st.up.focus ⊆ D
  upperRemaining : st.stage = .upper → st.up.remaining ⊆ U

/-- The initial carrier invariant follows from the original layer cover. -/
theorem toyTwoConn_initial_carrierInvariant (M : RawIncidence)
    (U D : Finset M.Atom) (hcover : U ∪ D = Finset.univ) :
    M.ToyTwoConnCarrierInvariant U D M.toyTwoConnInitial := by
  constructor
  · simpa only [toyTwoConnInitial, initialUpState, hcover] using (Finset.Subset.refl (Finset.univ : Finset M.Atom))
  · exact Finset.empty_subset _
  · intro _; exact Finset.empty_subset _
  · intro h; cases h

/-- No transition introduces a surviving atom. -/
theorem ToyTwoConnStep.remaining_subset {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') : st'.up.remaining ⊆ st.up.remaining := by
  rw [step.remaining_eq]
  exact Finset.sdiff_subset

/-- Every transition removes only currently surviving atoms. -/
theorem ToyTwoConnStep.atoms_subset {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st) : A ⊆ st.up.remaining := by
  cases step with
  | lowerTwo _ _ hn _ => exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hn).1
  | lowerChooseThree => exact Finset.empty_subset _
  | lowerChooseAny => exact Finset.empty_subset _
  | lowerSingle _ hlow _ => exact Finset.singleton_subset_iff.mpr (hinv.focus hlow.1)
  | lowerPair _ hlow _ hp _ _ =>
      exact Finset.insert_subset_iff.mpr ⟨hinv.focus hlow.1,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hp).1⟩
  | finishLower => exact Finset.empty_subset _
  | upper _ hs =>
      cases hs with
      | degTwo _ hn _ => exact Finset.singleton_subset_iff.mpr hn
      | chooseDegThree => exact Finset.empty_subset _
      | chooseAny => exact Finset.empty_subset _
      | cutSingle hhigh _ => exact Finset.singleton_subset_iff.mpr (hinv.focus hhigh.1)
      | cutPair hhigh _ hk _ _ _ =>
          exact Finset.insert_subset_iff.mpr
            ⟨hinv.focus hhigh.1, Finset.singleton_subset_iff.mpr hk⟩

/-- The selected ancestor focus stays in the lower layer until the upper
phase starts; the upper phase has no lower survivor. -/
theorem ToyTwoConnStep.carrierInvariant {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st) :
    M.ToyTwoConnCarrierInvariant U D st' := by
  have hremaining := step.remaining_subset.trans hinv.remaining
  cases step with
  | lowerTwo => exact ⟨hremaining, Finset.empty_subset _, fun _ => Finset.empty_subset _, by intro h; cases h⟩
  | lowerChooseThree =>
      exact ⟨hremaining, (Finset.inter_subset_left.trans Finset.inter_subset_left),
        fun _ => Finset.inter_subset_left.trans Finset.inter_subset_right, by intro h; cases h⟩
  | lowerChooseAny =>
      exact ⟨hremaining, (Finset.inter_subset_left.trans Finset.inter_subset_left),
        fun _ => Finset.inter_subset_left.trans Finset.inter_subset_right, by intro h; cases h⟩
  | lowerSingle hstage _ _ =>
      exact ⟨hremaining, Finset.erase_subset_erase _ hinv.focus,
        fun _ => (Finset.erase_subset _ _).trans (hinv.lowerFocus hstage), by intro h; cases h⟩
  | lowerPair hstage _ _ _ _ _ =>
      exact ⟨hremaining, Finset.sdiff_subset_sdiff hinv.focus (Finset.Subset.refl _),
        fun _ => Finset.sdiff_subset.trans (hinv.lowerFocus hstage), by intro h; cases h⟩
  | finishLower _ _ hD =>
      refine ⟨hremaining, Finset.empty_subset _, (by intro h; cases h), ?_⟩
      intro _ a ha
      rcases Finset.mem_union.mp (hinv.remaining ha) with hU | hDmem
      · exact hU
      · have hmem := Finset.mem_inter.mpr ⟨ha, hDmem⟩
        rw [hD] at hmem
        exact False.elim (Finset.notMem_empty _ hmem)
  | @upper A up' hstage hs =>
      have hU := hs
      have hsub : up'.remaining ⊆ st.up.remaining := by
        cases hU <;> simp_all [Finset.erase_subset, Finset.sdiff_subset]
      refine ⟨hremaining, ?_, (by intro h; cases h), fun _ => hsub.trans (hinv.upperRemaining hstage)⟩
      cases hs with
      | degTwo => exact Finset.empty_subset _
      | chooseDegThree => exact M.descendantsIn_subset _ _
      | chooseAny => exact M.descendantsIn_subset _ _
      | cutSingle => exact Finset.erase_subset_erase _ hinv.focus
      | cutPair => exact Finset.sdiff_subset_sdiff hinv.focus (Finset.Subset.refl _)

/-- A lower-phase pair contains exactly one lower atom. Later upper cuts
contain none. Thus two distinct lower atoms never occur in a single cut. -/
theorem ToyTwoConnStep.lower_atoms_equal {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') (hdisjoint : Disjoint U D)
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    {first second : M.Atom} (hf : first ∈ A) (hs : second ∈ A)
    (hfD : first ∈ D) (hsD : second ∈ D) : first = second := by
  have upperImpossible (hstage : st.stage = .upper) : False :=
    Finset.disjoint_left.mp hdisjoint
      (hinv.upperRemaining hstage (step.atoms_subset hinv hf)) hfD
  cases step with
  | lowerTwo => exact (Finset.mem_singleton.mp hf).trans (Finset.mem_singleton.mp hs).symm
  | lowerChooseThree => exact False.elim (Finset.notMem_empty _ hf)
  | lowerChooseAny => exact False.elim (Finset.notMem_empty _ hf)
  | lowerSingle => exact (Finset.mem_singleton.mp hf).trans (Finset.mem_singleton.mp hs).symm
  | @lowerPair m p _ _ _ hp _ _ =>
      have hfp : first ≠ p := fun heq =>
        Finset.disjoint_left.mp hdisjoint (Finset.mem_inter.mp hp).2 (heq ▸ hfD)
      have hsp : second ≠ p := fun heq =>
        Finset.disjoint_left.mp hdisjoint (Finset.mem_inter.mp hp).2 (heq ▸ hsD)
      have hfm : first = m := by simpa only [Finset.mem_insert, Finset.mem_singleton, hfp, or_false] using hf
      have hsm : second = m := by simpa only [Finset.mem_insert, Finset.mem_singleton, hsp, or_false] using hs
      exact hfm.trans hsm.symm
  | finishLower => exact False.elim (Finset.notMem_empty _ hf)
  | upper hstage _ => exact False.elim (upperImpossible hstage)

/-- All cuts in a run use atoms of the initial surviving carrier. -/
theorem ToyTwoConnRun.entry_atoms_subset {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnCarrierInvariant U D st) :
    ∀ entry ∈ steps, entry.2 ⊆ st.up.remaining := by
  induction run with
  | nil => simp
  | cons step run ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with rfl | htail
      · exact step.atoms_subset hinv
      · exact (ih (step.carrierInvariant hinv) entry htail).trans step.remaining_subset

/-- Every lower atom belongs to at most one position in the chronological
cut list; this stronger carrier statement applies to every atom. -/
theorem ToyTwoConnRun.pairwise_disjoint_cuts {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnCarrierInvariant U D st) :
    (steps.map Prod.snd).Pairwise Disjoint := by
  induction run with
  | nil => simp
  | @cons st st' fin A steps step run ih =>
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih (step.carrierInvariant hinv)⟩
      intro B hB
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hB
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have hafter := run.entry_atoms_subset (step.carrierInvariant hinv) entry hentry hb
      rw [step.remaining_eq] at hafter
      exact (Finset.mem_sdiff.mp hafter).2 ha

/-- Any atom absent from the final state occurs in an actual recorded cut. -/
theorem ToyTwoConnRun.mem_cut_of_missing {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) {atom : M.Atom}
    (hstart : atom ∈ st.up.remaining) (hfinal : atom ∉ fin.up.remaining) :
    ∃ entry ∈ steps, atom ∈ entry.2 := by
  induction run with
  | nil => exact False.elim (hfinal hstart)
  | @cons st st' fin A steps step run ih =>
      by_cases hA : atom ∈ A
      · exact ⟨(st, A), by simp, hA⟩
      · have hafter : atom ∈ st'.up.remaining := by
          rw [step.remaining_eq]
          exact Finset.mem_sdiff.mpr ⟨hstart, hA⟩
        obtain ⟨entry, hentry, hatom⟩ := ih hafter hfinal
        exact ⟨entry, List.mem_cons_of_mem _ hentry, hatom⟩

/-- Definition 11.21 never cuts two different lower atoms together, at any
position of the actual run. -/
theorem ToyTwoConnRun.lower_atoms_equal {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) (hdisjoint : Disjoint U D)
    (hinv : M.ToyTwoConnCarrierInvariant U D st) :
    ∀ entry ∈ steps, ∀ first ∈ entry.2, ∀ second ∈ entry.2,
      first ∈ D → second ∈ D → first = second := by
  induction run with
  | nil => simp
  | cons step run ih =>
      intro entry hentry first hf second hs hfD hsD
      rcases List.mem_cons.mp hentry with rfl | htail
      · exact step.lower_atoms_equal hdisjoint hinv hf hs hfD hsD
      · exact ih (step.carrierInvariant hinv) entry htail first hf second hs hfD hsD

end Boltzmann.Molecule.RawIncidence
