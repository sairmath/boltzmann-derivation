module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPartition
public import Boltzmann.Molecule.Cutting.ToyMainCount

/-!
# Empty-survivor terminal states of the actual 3COMPUP execution

A run may have removed every atom before its remaining administrative
finish steps. From any such state reachable from `toyThreeCompInitial`, at
most two actual empty-cut steps return to `toyThreeCompInitial empty`.
The original trace remains a prefix of the extended run.

The proof uses only the existing state and transition rules. It does not
assume elementarity, a graph invariant, a gain estimate, or a particular
choice of cuts. Empty suffixes preserve any existing piece count whose
predicate is false on empty cuts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Focus inclusion propagates along every recorded 3COMPUP run. -/
theorem ToyThreeCompRun.focus_subset
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hfocus : st.up.focus ⊆ st.up.remaining) :
    fin.up.focus ⊆ fin.up.remaining := by
  induction hrun with
  | nil => exact hfocus
  | cons hstep _ ih => exact ih (hstep.focus_subset hfocus)

private theorem selection_after_step
    {st next : ToyThreeCompState M} {cut : Finset M.Atom}
    (hstep : M.ToyThreeCompStep st cut next)
    (hstage : next.stage = .selectRegion) :
    next = M.toyThreeCompInitial next.up.remaining := by
  cases hstep <;> simp_all [toyThreeCompInitial]

private theorem selection_after_run
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin)
    (hstart : st.stage = .selectRegion → st = M.toyThreeCompInitial st.up.remaining)
    (hfinal : fin.stage = .selectRegion) :
    fin = M.toyThreeCompInitial fin.up.remaining := by
  induction hrun with
  | nil => exact hstart hfinal
  | cons hstep _ ih => exact ih (selection_after_step hstep) hfinal

private theorem finish_empty_cleanup
    (st : ToyThreeCompState M) (hstage : st.stage = .cleanup)
    (hfocus : st.up.focus = ∅) (hremaining : st.up.remaining = ∅) :
    M.ToyThreeCompStep st ∅ (M.toyThreeCompInitial ∅) := by
  classical
  have hnoTwo : ∀ atom ∈ st.up.remaining, M.degreeIn st.up.remaining atom ≠ 2 := by
    simp [hremaining]
  have hmarks : M.toyDegreeThreeAtoms st.up.remaining = ∅ := by
    simp [hremaining, toyDegreeThreeAtoms]
  have hnoOne : ∀ component : M.BondComponent st.up.remaining,
      (M.toyBondComponentAtoms st.up.remaining component ∩
        M.toyDegreeThreeAtoms st.up.remaining).card ≠ 1 := by
    intro component
    simp [hmarks]
  simpa only [hremaining, toyThreeCompInitial] using
    (ToyThreeCompStep.finishCleanup hstage hfocus hnoTwo hnoOne)

/-- Any actual run from the initial state that has removed every atom
extends to the canonical empty initial state by at most two empty cuts.
The appended execution retains every original state and cut in order. -/
theorem ToyThreeCompRun.append_empty_terminal
    {S : Finset M.Atom} {fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun (M.toyThreeCompInitial S) steps fin)
    (hremaining : fin.up.remaining = ∅) :
    ∃ suffix : List (ToyThreeCompState M × Finset M.Atom),
      suffix.length ≤ 2 ∧ (∀ entry ∈ suffix, entry.2 = ∅) ∧
      M.ToyThreeCompRun fin suffix (M.toyThreeCompInitial ∅) ∧
      M.ToyThreeCompRun (M.toyThreeCompInitial S) (steps ++ suffix)
        (M.toyThreeCompInitial ∅) := by
  have hfocusSubset := hrun.focus_subset (Finset.empty_subset _)
  have hfocus : fin.up.focus = ∅ :=
    Finset.subset_empty.mp (hremaining ▸ hfocusSubset)
  have hsweep (hstage : fin.stage = .twoMarkSweep ∨ fin.stage = .oneMarkSweep) :
      ∃ suffix : List (ToyThreeCompState M × Finset M.Atom),
        suffix.length ≤ 2 ∧ (∀ entry ∈ suffix, entry.2 = ∅) ∧
        M.ToyThreeCompRun fin suffix (M.toyThreeCompInitial ∅) := by
    let cleanup : ToyThreeCompState M := ⟨⟨∅, ∅, ∅⟩, ∅, .cleanup⟩
    have hfinish : M.ToyThreeCompStep fin ∅ cleanup := by
      simpa only [hremaining, cleanup] using
        (ToyThreeCompStep.finishSweep hstage hfocus
          (by simp [hremaining] : fin.up.remaining ∩ fin.region = ∅))
    refine ⟨[(fin, ∅), (cleanup, ∅)], by simp, ?_,
      .cons hfinish (.cons (finish_empty_cleanup cleanup rfl rfl rfl) (.nil _))⟩
    simp
  have hsuffix : ∃ suffix : List (ToyThreeCompState M × Finset M.Atom),
      suffix.length ≤ 2 ∧ (∀ entry ∈ suffix, entry.2 = ∅) ∧
      M.ToyThreeCompRun fin suffix (M.toyThreeCompInitial ∅) := by
    cases hstage : fin.stage with
    | selectRegion =>
        have hcanonical := selection_after_run hrun (fun _ => rfl) hstage
        rw [hremaining] at hcanonical
        exact ⟨[], by simp, by simp, hcanonical ▸ .nil _⟩
    | twoMarkSweep => exact hsweep (Or.inl hstage)
    | cleanup =>
        exact ⟨[(fin, ∅)], by simp, by simp,
          .cons (finish_empty_cleanup fin hstage hfocus hremaining) (.nil _)⟩
    | oneMarkSweep => exact hsweep (Or.inr hstage)
  obtain ⟨suffix, hlength, hempty, hsuffix⟩ := hsuffix
  exact ⟨suffix, hlength, hempty, hsuffix, hrun.append hsuffix⟩

/-- Appending actual empty cuts preserves an existing piece counter
precisely under its explicit empty-cut exclusion. No nonempty predicate
is inferred from a count identity. -/
theorem toyThreeComp_count_append_empty (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (hP : ∀ S, ¬ P S ∅)
    (steps suffix : List (ToyThreeCompState M × Finset M.Atom))
    (hempty : ∀ entry ∈ suffix, entry.2 = ∅) :
    M.toyUpCount P ((steps ++ suffix).map fun entry => (entry.1.up, entry.2)) =
      M.toyUpCount P (steps.map fun entry => (entry.1.up, entry.2)) := by
  have hzero : M.toyUpCount P (suffix.map fun entry => (entry.1.up, entry.2)) = 0 := by
    apply (M.toyUpCount_eq_zero_iff P _).mpr
    intro entry hentry
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hentry
    simpa only [hempty source hsource] using hP source.1.up.remaining
  rw [List.map_append, M.toyUpCount_append, hzero, Nat.add_zero]

end Boltzmann.Molecule.RawIncidence
