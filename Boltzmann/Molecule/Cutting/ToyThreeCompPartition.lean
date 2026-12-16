module

public import Boltzmann.Molecule.Cutting.ToyThreeCompLoop

/-!
# Section 11: exact chronological cut partition for 3COMPUP

The proof follows the actual remaining-set effect of each source transition.
In particular, disjointness is established between list positions, and the
complete-cut conclusion covers precisely the original atom carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every 3COMPUP transition preserves inclusion of the focus in the survivors. -/
theorem ToyThreeCompStep.focus_subset {st st' : ToyThreeCompState M} {A : Finset M.Atom}
    (step : M.ToyThreeCompStep st A st') (hfocus : st.up.focus ⊆ st.up.remaining) :
    st'.up.focus ⊆ st'.up.remaining := by
  cases step with
  | select => exact hfocus
  | chooseThree => exact M.descendantsIn_subset _ _
  | chooseAnyInOne => exact M.descendantsIn_subset _ _
  | cutActive _ _ _ hs =>
      cases hs with
      | degTwo => exact Finset.empty_subset _
      | chooseDegThree => exact M.descendantsIn_subset _ _
      | chooseAny => exact M.descendantsIn_subset _ _
      | cutSingle => exact Finset.erase_subset_erase _ hfocus
      | cutPair => exact Finset.sdiff_subset_sdiff hfocus (Finset.Subset.refl _)
  | cutTwo => exact Finset.empty_subset _
  | finishSweep => exact Finset.empty_subset _
  | chooseOneComponent => exact Finset.empty_subset _
  | finishCleanup => exact Finset.empty_subset _

/-- A recorded cut uses only atoms currently present, with focus inclusion
as its literal carrier prerequisite. -/
theorem ToyThreeCompStep.atoms_subset {st st' : ToyThreeCompState M} {A : Finset M.Atom}
    (step : M.ToyThreeCompStep st A st') (hfocus : st.up.focus ⊆ st.up.remaining) :
    A ⊆ st.up.remaining := by
  cases step with
  | select => exact Finset.empty_subset _
  | chooseThree => exact Finset.empty_subset _
  | chooseAnyInOne => exact Finset.empty_subset _
  | cutActive _ _ _ hs =>
      cases hs with
      | degTwo _ hn _ => exact Finset.singleton_subset_iff.mpr hn
      | chooseDegThree => exact Finset.empty_subset _
      | chooseAny => exact Finset.empty_subset _
      | cutSingle hhigh _ => exact Finset.singleton_subset_iff.mpr (hfocus hhigh.1)
      | cutPair hhigh _ hk _ _ _ =>
          exact Finset.insert_subset_iff.mpr ⟨hfocus hhigh.1, Finset.singleton_subset_iff.mpr hk⟩
  | cutTwo _ _ hn _ => exact Finset.singleton_subset_iff.mpr hn
  | finishSweep => exact Finset.empty_subset _
  | chooseOneComponent => exact Finset.empty_subset _
  | finishCleanup => exact Finset.empty_subset _

/-- Each transition decreases the remaining atom carrier by inclusion. -/
theorem ToyThreeCompStep.remaining_subset {st st' : ToyThreeCompState M} {A : Finset M.Atom}
    (step : M.ToyThreeCompStep st A st') : st'.up.remaining ⊆ st.up.remaining := by
  rw [step.remaining_eq]
  exact Finset.sdiff_subset

/-- The endpoint survivor set stays inside the original surviving carrier. -/
theorem ToyThreeCompRun.remaining_subset {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) : fin.up.remaining ⊆ st.up.remaining := by
  induction run with
  | nil => exact Finset.Subset.refl _
  | cons hs _ ih => exact ih.trans hs.remaining_subset

/-- Every recorded cut belongs to the original carrier. -/
theorem ToyThreeCompRun.entry_atoms_subset {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) (hfocus : st.up.focus ⊆ st.up.remaining) :
    ∀ entry ∈ steps, entry.2 ⊆ st.up.remaining := by
  induction run with
  | nil => simp
  | cons hs _ ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact hs.atoms_subset hfocus
      · exact (ih (hs.focus_subset hfocus) entry he).trans hs.remaining_subset

/-- The chronological cuts are pairwise disjoint as actual atom sets. -/
theorem ToyThreeCompRun.pairwise_disjoint_cuts {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) (hfocus : st.up.focus ⊆ st.up.remaining) :
    (steps.map Prod.snd).Pairwise Disjoint := by
  induction run with
  | nil => simp
  | @cons st st' fin A steps hs rest ih =>
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih (hs.focus_subset hfocus)⟩
      intro B hB
      obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hB
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have hafter := rest.entry_atoms_subset (hs.focus_subset hfocus) entry he hb
      rw [hs.remaining_eq] at hafter
      exact (Finset.mem_sdiff.mp hafter).2 ha

/-- Every atom lost from the survivors occurs in an actual chronological cut. -/
theorem ToyThreeCompRun.mem_cut_of_missing {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) {atom : M.Atom}
    (hstart : atom ∈ st.up.remaining) (hfinal : atom ∉ fin.up.remaining) :
    ∃ entry ∈ steps, atom ∈ entry.2 := by
  induction run with
  | nil => exact False.elim (hfinal hstart)
  | @cons st st' fin A steps hs _ ih =>
      by_cases hA : atom ∈ A
      · exact ⟨(st, A), List.mem_cons_self .., hA⟩
      · have hafter : atom ∈ st'.up.remaining := by
          rw [hs.remaining_eq]
          exact Finset.mem_sdiff.mpr ⟨hstart, hA⟩
        obtain ⟨entry, he, ha⟩ := ih hafter hfinal
        exact ⟨entry, List.mem_cons_of_mem _ he, ha⟩

/-- A complete execution cuts exactly the initial carrier, with no omitted
or additional atoms. -/
theorem ToyThreeCompRun.cut_cover_iff {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (run : M.ToyThreeCompRun st steps fin) (hfocus : st.up.focus ⊆ st.up.remaining)
    (hfin : fin.up.remaining = ∅) (atom : M.Atom) :
    (∃ entry ∈ steps, atom ∈ entry.2) ↔ atom ∈ st.up.remaining := by
  constructor
  · rintro ⟨entry, he, ha⟩
    exact run.entry_atoms_subset hfocus entry he ha
  · intro ha
    exact run.mem_cut_of_missing ha (by simp [hfin])

end Boltzmann.Molecule.RawIncidence
