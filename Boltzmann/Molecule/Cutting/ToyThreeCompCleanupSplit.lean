module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPhaseSplit

/-!
# The initial degree-two cleanup prefix of an actual cleanup trace

The split follows the given transitions until the first exit from the
cleanup stage. That actual component-selection step supplies the absence
of degree-two atoms at its source. If no exit occurs, the whole given trace
is the prefix and its supplied terminal stopping condition is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem cleanup_exit_noTwo
    {st next : ToyThreeCompState M} {cut : Finset M.Atom}
    (hstep : M.ToyThreeCompStep st cut next) (hstart : st.stage = .cleanup)
    (hnext : next.stage ≠ .cleanup)
    (hallowed : next.stage = .cleanup ∨ next.stage = .oneMarkSweep) :
    ∀ n ∈ st.up.remaining, M.degreeIn st.up.remaining n ≠ 2 := by
  cases hstep <;> simp_all

/-- Split the supplied cleanup/one-mark execution at the end of its
initial pure cleanup prefix. The suffix includes the original first
component-selection step, if there is one. No cut or state is replaced. -/
theorem ToyThreeCompRun.split_initial_cleanup
    {st fin : ToyThreeCompState M}
    {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin) (hstart : st.stage = .cleanup)
    (hentries : ∀ entry ∈ steps,
      entry.1.stage = .cleanup ∨ entry.1.stage = .oneMarkSweep)
    (hfinal : fin.stage = .cleanup)
    (hnoTwo : ∀ n ∈ fin.up.remaining, M.degreeIn fin.up.remaining n ≠ 2) :
    ∃ front mid suffix,
      steps = front ++ suffix ∧
      M.ToyThreeCompRun st front mid ∧
      (∀ entry ∈ front, entry.1.stage = .cleanup) ∧
      mid.stage = .cleanup ∧
      (∀ n ∈ mid.up.remaining, M.degreeIn mid.up.remaining n ≠ 2) ∧
      M.ToyThreeCompRun mid suffix fin ∧
      ∀ entry ∈ suffix,
        entry.1.stage = .cleanup ∨ entry.1.stage = .oneMarkSweep := by
  classical
  induction hrun with
  | nil current =>
      exact ⟨[], current, [], rfl, .nil _, by simp, hstart, hnoTwo, .nil _, by simp⟩
  | @cons st next fin cut rest hstep hrest ih =>
      by_cases hnext : next.stage = .cleanup
      · obtain ⟨front, mid, suffix, hlist, hprefix, hpure, hmid, hmidTwo,
            hsuffix, hsuffixStages⟩ :=
          ih hnext (fun entry he => hentries entry (List.mem_cons_of_mem _ he)) hfinal hnoTwo
        refine ⟨(st, cut) :: front, mid, suffix, ?_, .cons hstep hprefix,
          ?_, hmid, hmidTwo, hsuffix, hsuffixStages⟩
        · simp only [List.cons_append, hlist]
        · intro entry he
          rcases List.mem_cons.mp he with rfl | he
          · exact hstart
          · exact hpure entry he
      · have hallowed : next.stage = .cleanup ∨ next.stage = .oneMarkSweep := by
          cases hrest with
          | nil => exact Or.inl hfinal
          | cons => exact hentries _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨[], st, (st, cut) :: rest, rfl, .nil _, by simp, hstart,
          cleanup_exit_noTwo hstep hstart hnext hallowed, .cons hstep hrest, hentries⟩

end Boltzmann.Molecule.RawIncidence
