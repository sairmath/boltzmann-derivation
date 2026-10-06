module

public import Boltzmann.Molecule.Cutting.ToyMain
public import Boltzmann.Molecule.Cutting.ToyLowest

/-!
# Carrier invariants of the main toy algorithms

Locked source: arXiv:2408.07818v3, Definitions 11.4 and 11.13.
The actual upper focus stays within the surviving upper atoms even while
lower greedy cuts intervene. This supports exact output-carrier accounting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Every main step removes only atoms that currently survive. -/
theorem ToyMainStep.atoms_subset {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st')
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) : op.atoms ⊆ st.up.remaining := by
  cases h with
  | chooseI => exact Finset.empty_subset _
  | cutTwoPlus _ _ _ hn _ =>
      exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hn).1
  | choosePlus => exact Finset.empty_subset _
  | choosePlusAny => exact Finset.empty_subset _
  | upperSingle _ hn _ =>
      exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (hf hn.1)).1
  | upperPair _ hn hm _ _ _ =>
      exact Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_inter.mp (hf hn.1)).1,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hm).1⟩
  | upperSplitPair _ hn hm _ _ _ =>
      exact Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_inter.mp (hf hn.1)).1,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hm).1⟩
  | greedy _ hop => exact fun _ ha => (Finset.mem_inter.mp (hop.atoms_subset ha)).1
  | resumeUpper => exact Finset.empty_subset _
  | nextAnchor => exact Finset.empty_subset _
  | beginFinalLower => exact Finset.empty_subset _
  | finalLowerSingle _ _ _ _ hn _ =>
      exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hn).1

/-- The surviving focus is always an upper carrier; lower normalization
preserves it because the original layers are disjoint. -/
theorem ToyMainStep.focus_subset {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    st'.up.focus ⊆ st'.up.remaining ∩ U := by
  cases h with
  | chooseI _ _ _ hn => exact Finset.singleton_subset_iff.mpr hn.1
  | cutTwoPlus => exact Finset.empty_subset _
  | choosePlus => exact M.descendantsIn_subset _ _
  | choosePlusAny => exact M.descendantsIn_subset _ _
  | upperSingle =>
      intro a ha
      obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
      obtain ⟨haS, haU⟩ := Finset.mem_inter.mp (hf ha)
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hne, haS⟩, haU⟩
  | upperPair =>
      intro a ha
      obtain ⟨ha, hnot⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨haS, haU⟩ := Finset.mem_inter.mp (hf ha)
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨haS, hnot⟩, haU⟩
  | upperSplitPair =>
      intro a ha
      obtain ⟨ha, hnot⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨haS, haU⟩ := Finset.mem_inter.mp (hf ha)
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨haS, hnot⟩, haU⟩
  | greedy _ hop =>
      intro a ha
      obtain ⟨haS, haU⟩ := Finset.mem_inter.mp (hf ha)
      refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨haS, ?_⟩, haU⟩
      intro haop
      exact Finset.disjoint_left.mp hdis haU (Finset.mem_inter.mp (hop.atoms_subset haop)).2
  | resumeUpper => exact hf
  | nextAnchor => exact Finset.empty_subset _
  | beginFinalLower => exact hf
  | finalLowerSingle => exact Finset.empty_subset _

/-- Remaining carriers decrease in every main transition. -/
theorem ToyMainStep.remaining_subset {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') : st'.up.remaining ⊆ st.up.remaining := by
  rw [h.remaining_eq]
  exact Finset.sdiff_subset

/-- The focus invariant is preserved over every finite main execution. -/
theorem ToyMainRun.focus_subset {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) : fin.up.focus ⊆ fin.up.remaining ∩ U := by
  induction run with
  | nil => exact hf
  | cons hstep _ ih => exact ih (hstep.focus_subset hdis hf)

/-- The exact final carrier is contained in the starting carrier. -/
theorem ToyMainRun.remaining_subset {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) : fin.up.remaining ⊆ st.up.remaining := by
  induction run with
  | nil => exact Finset.Subset.refl _
  | cons hstep _ ih => exact ih.trans hstep.remaining_subset


/-- In model I every focused atom remains lowest in the surviving upper
carrier. The focus is originally a singleton and lower cuts cannot introduce
new upper descendants. -/
theorem ToyMainStep.lowest_modelI {M : RawIncidence}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep .modelI U D X st op st') (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hlow : ∀ n ∈ st.up.focus, M.IsLowestIn (st.up.remaining ∩ U) n) :
    ∀ n ∈ st'.up.focus, M.IsLowestIn (st'.up.remaining ∩ U) n := by
  have hf' := h.focus_subset hdis hf
  have hSS := h.remaining_subset
  have restrict {n : M.Atom} (hn : n ∈ st.up.focus) (hn' : n ∈ st'.up.focus) :
      M.IsLowestIn (st'.up.remaining ∩ U) n := by
    refine ⟨hf' hn', ?_⟩
    intro c hc hcn
    exact (hlow n hn).2 c
      (Finset.mem_inter.mpr ⟨hSS (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩) hcn
  cases h with
  | chooseI _ _ _ hn =>
      intro n hnmem
      have heq := Finset.mem_singleton.mp hnmem
      subst n
      exact hn
  | cutTwoPlus hkind => cases hkind
  | choosePlus hkind => cases hkind
  | choosePlusAny hkind => cases hkind
  | upperSingle => exact fun _ hn => restrict (Finset.mem_of_mem_erase hn) hn
  | upperPair => exact fun _ hn => restrict (Finset.mem_sdiff.mp hn).1 hn
  | upperSplitPair => exact fun _ hn => restrict (Finset.mem_sdiff.mp hn).1 hn
  | greedy => exact fun _ hn => restrict hn hn
  | resumeUpper => exact hlow
  | nextAnchor => simp
  | beginFinalLower => exact hlow
  | finalLowerSingle => simp

/-- Every recorded model-I pre-state retains the carrier and lowest-choice
invariants. The conclusion is indexed by actual entries in the execution. -/
theorem ToyMainRun.modelI_entry_invariant {M : RawIncidence}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hlow : ∀ n ∈ st.up.focus, M.IsLowestIn (st.up.remaining ∩ U) n) :
    ∀ entry ∈ steps, entry.1.up.focus ⊆ entry.1.up.remaining ∩ U ∧
      (∀ n ∈ entry.1.up.focus, M.IsLowestIn (entry.1.up.remaining ∩ U) n) := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep tail ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        exact ⟨hf, hlow⟩
      · exact ih (hstep.focus_subset hdis hf)
          (hstep.lowest_modelI hdis hf hlow) entry htail

/-- Macro atom counts telescope along actual executions, since every cut
carrier is a subset of the state it is removed from. -/
theorem ToyMainRun.atom_accounting {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    (steps.map fun e => e.2.atoms.card).sum + fin.up.remaining.card = st.up.remaining.card := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep tail ih =>
      have hcard := Finset.card_sdiff_add_card_eq_card (hstep.atoms_subset hf)
      rw [← hstep.remaining_eq] at hcard
      have htail := ih (hstep.focus_subset hdis hf)
      simp only [List.map_cons, List.sum_cons]
      omega


/-- Every recorded entry retains its actual outgoing legal transition. -/
theorem ToyMainRun.entry_step {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) :
    ∀ entry ∈ steps, ∃ next, M.ToyMainStep kind U D X entry.1 entry.2 next := by
  induction run with
  | nil => simp
  | cons hstep _ ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        exact ⟨_, hstep⟩
      · exact ih entry htail

end Boltzmann.Molecule.RawIncidence
