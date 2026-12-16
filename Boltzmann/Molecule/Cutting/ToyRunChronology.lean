module

public import Boltzmann.Molecule.Cutting.ToyMainCount
public import Boltzmann.Molecule.Cutting.ToyUpSigma

/-!
# Actual UP chronology and the existing refinement record

An actual run removes exactly its successive recorded cuts. Its list of
pre-cut remaining sets and cuts agrees with the existing refinement list.
Only that projection is identified: refinement retains its initial focus
and anchor, while a legal run may change those bookkeeping fields.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Folding the actual chronological cuts gives the actual final survivors.
This holds for every supplied run, including partial and administrative
steps, without an initial invariant or a terminal-state hypothesis. -/
theorem ToyUpRun.toy_fold_cuts_remaining {st fin : M.UpState}
    {steps : List (M.UpState × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin) :
    (steps.map Prod.snd).foldl (fun R cut => R \ cut) st.remaining = fin.remaining := by
  induction hrun with
  | nil => rfl
  | @cons st st' fin cut steps hstep _ ih =>
      rw [List.map_cons, List.foldl_cons, ← toyUpStep_remaining_eq_sdiff hstep]
      exact ih

private theorem refinement_projection_congr {st next : M.UpState}
    (hremaining : st.remaining = next.remaining) (cuts : List (Finset M.Atom)) :
    (toyRefinementEntries st cuts).map (fun entry => (entry.1.remaining, entry.2)) =
      (toyRefinementEntries next cuts).map (fun entry => (entry.1.remaining, entry.2)) := by
  induction cuts generalizing st next with
  | nil => rfl
  | cons cut rest ih =>
      simp only [toyRefinementEntries, List.map_cons]
      apply congrArg₂ List.cons
      · exact congrArg (fun R => (R, cut)) hremaining
      · apply ih
        exact congrArg (fun R => R \ cut) hremaining

/-- The supplied run and the existing refinement recording have exactly
the same ordered pre-cut survivors and cuts. This does not equate focus or
anchor fields and does not assert that the refinement states form a legal
replacement run. -/
theorem ToyUpRun.toy_refinement_remaining_cut_projection {st fin : M.UpState}
    {steps : List (M.UpState × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin) :
    steps.map (fun entry => (entry.1.remaining, entry.2)) =
      (toyRefinementEntries st (steps.map Prod.snd)).map
        (fun entry => (entry.1.remaining, entry.2)) := by
  induction hrun with
  | nil => rfl
  | @cons st st' fin cut steps hstep _ ih =>
      simp only [List.map_cons, toyRefinementEntries]
      apply congrArg (List.cons (st.remaining, cut))
      exact ih.trans (refinement_projection_congr
        (toyUpStep_remaining_eq_sdiff hstep) (steps.map Prod.snd))

end Boltzmann.Molecule.RawIncidence
