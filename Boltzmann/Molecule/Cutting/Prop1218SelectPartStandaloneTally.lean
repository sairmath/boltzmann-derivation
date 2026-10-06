module

public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneDown

/-!
# Exact elementary tally from the actual standalone SELECT-part run

Serialize the same native DOWN trace, omitting only empty bookkeeping
steps. Every emitted piece retains its actual current native state. The
complete tally preserves the exact Four count of that execution and has
zero ThirtyThreeB and FortyFour counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Serialize the supplied native trace using its proved reachable-state invariants and shapes. -/
theorem p1218_downTrace_elementary_run {M : RawIncidence} (initial : DownState M)
    (invariant : ∀ st, M.DownReaches initial st → M.DownInvariant st)
    (shape : ∀ st next B, M.DownReaches initial st → M.DownStep st B next → B.Nonempty →
      M.PieceIsElementary st.remaining B ∧ ¬ M.PieceIsFortyFour st.remaining B ∧
      ¬ M.PieceIsThirtyThreeB st.remaining B)
    {st fin : DownState M} {f : ℕ} (trace : M.DownTrace st fin f)
    (reach : M.DownReaches initial st) :
    ∃ R : M.proposition1217Run,
      R.start = st.remaining ∧ R.remaining = fin.remaining ∧ R.fourCount = f ∧
      (∀ sa ∈ R.steps, ¬ M.PieceIsFortyFour sa.1 sa.2 ∧ ¬ M.PieceIsThirtyThreeB sa.1 sa.2) := by
  classical
  have remaining {st next : DownState M} {B : Finset M.Atom} (step : M.DownStep st B next) :
      next.remaining = st.remaining \ B := by
    cases step <;> ext a <;>
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.notMem_empty, not_false_eq_true, and_true] <;> tauto
  have prepend {st next : DownState M} {B : Finset M.Atom}
      (reached : M.DownReaches initial st) (step : M.DownStep st B next)
      (nonempty : B.Nonempty) (R : M.proposition1217Run) (start : R.start = next.remaining)
      (excluded : ∀ sa ∈ R.steps,
        ¬ M.PieceIsFortyFour sa.1 sa.2 ∧ ¬ M.PieceIsThirtyThreeB sa.1 sa.2) :
      ∃ Q : M.proposition1217Run,
        Q.start = st.remaining ∧ Q.remaining = R.remaining ∧
        Q.fourCount = R.fourCount + (if decide (M.PieceIsFour st.remaining B) then 1 else 0) ∧
        (∀ sa ∈ Q.steps, ¬ M.PieceIsFortyFour sa.1 sa.2 ∧ ¬ M.PieceIsThirtyThreeB sa.1 sa.2) := by
    have facts := shape st next B reached step nonempty
    have subset : B ⊆ st.remaining := fun _ member =>
      M.downMem_remaining_of_mem_cut step (invariant st reached) member
    let Q := M.p1218_upPrependPiece st.remaining B R
      (start.trans (remaining step)) subset facts.1
    refine ⟨Q, rfl, p1218_upPrependPiece_remaining _ _ _ _ _ _, ?_, ?_⟩
    · change List.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2))
        ((st.remaining, B) :: R.steps) = _
      rw [List.countP_cons]
      rfl
    · intro sa member
      change sa ∈ (st.remaining, B) :: R.steps at member
      rcases List.mem_cons.mp member with equal | member
      · subst sa
        exact facts.2
      · exact excluded sa member
  induction trace with
  | nil st =>
      refine ⟨M.p1218_emptyRun st.remaining, rfl, rfl, rfl, ?_⟩
      intro sa member
      exact False.elim (List.not_mem_nil member)
  | @consFour st next fin B f step four tail ih =>
      obtain ⟨R, start, finish, count, excluded⟩ := ih (reach.tail ⟨B, step⟩)
      have nonempty : B.Nonempty := M.proposition1217_pieceIsElementary_nonempty
        (M.pieceIsElementary_of_pieceIsFour four)
      obtain ⟨Q, qStart, qFinish, qCount, qExcluded⟩ := prepend reach step nonempty R start excluded
      refine ⟨Q, qStart, qFinish.trans finish, ?_, qExcluded⟩
      rw [qCount, count]
      simp only [four, decide_true, ite_true]
  | @consOther st next fin B f step notFour tail ih =>
      obtain ⟨R, start, finish, count, excluded⟩ := ih (reach.tail ⟨B, step⟩)
      by_cases empty : B = ∅
      · have unchanged : next.remaining = st.remaining := by
          simpa only [empty, Finset.sdiff_empty] using remaining step
        exact ⟨R, start.trans unchanged, finish, count, excluded⟩
      · obtain ⟨Q, qStart, qFinish, qCount, qExcluded⟩ :=
          prepend reach step (Finset.nonempty_iff_ne_empty.mpr empty) R start excluded
        refine ⟨Q, qStart, qFinish.trans finish, ?_, qExcluded⟩
        rw [qCount, count]
        simp only [notFour, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]

/-- The original canonical SELECT part yields a complete elementary tally
on its actual standalone output, with the exact Four counter of the same
native counted DOWN execution and no ThirtyThreeB or FortyFour pieces. -/
theorem p1218_selectPart_standalone_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    {Y : Finset data.incidence.Atom} {family : Finset (Finset data.incidence.Atom)} {n : ℕ}
    (output : data.incidence.proposition1218StageThreeSelectOutput U Y family n)
    {A : Finset data.incidence.Atom} (part : A ∈ family) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let st0 : DownState G.incidence := ⟨Finset.univ, ∅, ∅⟩
    ∃ (fin : DownState G.incidence) (t f p : ℕ) (tally : G.incidence.proposition1217Tally),
      G.incidence.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.fourCount = f ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 := by
  classical
  let F := generalCutOutputData data wf U.stateᶜ false
  let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
  let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
  let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
  let G := generalCutOutputData F wfF T true
  let st0 : DownState G.incidence := ⟨Finset.univ, ∅, ∅⟩
  obtain ⟨_, fin, t, f, p, run, trace, empty, allStates, shapes⟩ :=
    p1218_selectPart_standalone_countedRun data wf regular noTwo canonical output part
  obtain ⟨R, start, finish, count, excluded⟩ := p1218_downTrace_elementary_run st0
    (fun st reach => (allStates st reach).1) shapes trace Relation.ReflTransGen.refl
  let tally : G.incidence.proposition1217Tally :=
    { toproposition1217Run := R
      complete := finish.trans empty }
  refine ⟨fin, t, f, p, tally, run, empty, start, count, ?_, ?_⟩
  · change R.steps.countP (fun sa => decide (G.incidence.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).2
  · change R.steps.countP (fun sa => decide (G.incidence.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).1

end Boltzmann.Molecule.RawIncidence
