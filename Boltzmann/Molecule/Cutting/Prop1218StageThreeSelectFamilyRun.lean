module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeOriginalRunRebase
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeOriginalRun

/-!
# Stage 3: an original execution for the whole SELECT family

Source: arXiv:2408.07818v3, Section 13.5, Stage 3. Choose each selected
part's native execution and corresponding original run together, once.
Rebase that same original run after the already processed parts and append
it to the existing chronological record. The final original Four counter
is the sum of those same native counters; their numerical bound is a later
obligation. Empty families are covered by the existing empty run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath

variable {M : RawIncidence}

/-- Rebase and concatenate the supplied original part runs, retaining their exact counters. -/
theorem p1218_selectFamily_assemble_original_runs
    (hpath : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    (Q : Finset M.Atom → M.proposition1217Run) (f : Finset M.Atom → Nat)
    (parts : ∀ A ∈ G,
      (Q A).start = S ∧ (Q A).remaining = S \ A ∧
      (Q A).fourCount = f A ∧
      (∀ sa ∈ (Q A).steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2))
    (K : Finset (Finset M.Atom)) (inside : K ⊆ G) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining = S \ K.biUnion id ∧
      R.fourCount = K.sum f ∧
      (∀ sa ∈ R.steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
  classical
  revert inside
  induction K using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨M.p1218_emptyRun S, rfl, ?_, ?_, ?_⟩
      · simp [p1218_emptyRun, proposition1217Run.remaining,
          proposition1217Remaining]
      · simp [p1218_emptyRun, proposition1217Run.fourCount]
      · intro sa member
        simp only [p1218_emptyRun, List.not_mem_nil] at member
  | @insert A K fresh ih =>
      intro inside
      have part : A ∈ G := inside (Finset.mem_insert_self A K)
      have restInside : K ⊆ G := fun _ member =>
        inside (Finset.mem_insert_of_mem member)
      obtain ⟨P, pstart, premaining, pfour, pshapes⟩ := ih restInside
      have removed : K.biUnion id ⊆ (G.erase A).biUnion id := by
        intro a member
        obtain ⟨B, inK, inB⟩ := Finset.mem_biUnion.mp member
        have different : B ≠ A := by
          intro same
          exact fresh (same ▸ inK)
        exact Finset.mem_biUnion.mpr
          ⟨B, Finset.mem_erase.mpr ⟨different, restInside inK⟩, inB⟩
      obtain ⟨qstart, qremaining, qfour, qshapes⟩ := parts A part
      obtain ⟨Q', start, remaining, steps, four, shapes⟩ :=
        p1218_selectTerminal_original_run_rebase hpath family terminal
          part removed (Q A) qstart qremaining
      have middle : Q'.start = P.remaining := start.trans premaining.symm
      refine ⟨P.appendRun Q' middle, ?_, ?_, ?_, ?_⟩
      · exact (P.appendRun_start Q' middle).trans pstart
      · rw [P.appendRun_remaining Q' middle, remaining, Finset.biUnion_insert]
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      · rw [P.appendRun_fourCount Q' middle, pfour, four, qfour,
          Finset.sum_insert fresh, Nat.add_comm]
      · intro sa member
        change sa ∈ P.steps ++ Q'.steps at member
        rcases List.mem_append.mp member with old | rebased
        · exact pshapes sa old
        · rw [steps] at rebased
          obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp rebased
          exact (shapes old oldMember).mpr (qshapes old oldMember)

/-- Construct one original chronological run for the actual SELECT family.
Its own Four count is exactly the sum of the once-chosen native counters,
and those same native executions remain available to later count bounds. -/
theorem p1218_selectFamily_original_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : Nat}
    (output : M.proposition1218StageThreeSelectOutput U Y G n) :
    ∃ (R : M.proposition1217Run) (f : Finset M.Atom → Nat),
      R.start = U.state ∧
      R.remaining = U.state \ G.biUnion id ∧
      R.fourCount = G.sum f ∧
      (∀ sa ∈ R.steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ A ∈ G,
        let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
        let path0 : N0.LinePathWellFormed :=
          generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
        let acyclic0 : N0.ParentAcyclic :=
          generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
        let N1 := generalCutIncidence path0 acyclic0 A
        let st0 : DownState N1 := ⟨A, ∅, ∅⟩
        ∃ (fin : DownState N1) (t p : Nat),
          N1.DownCountedRun st0 fin t (f A) p ∧ fin.remaining = ∅) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
  let path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
  let acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
  let Native (A : Finset M.Atom) (k : Nat) : Prop :=
    let N1 := generalCutIncidence path0 acyclic0 A
    let st0 : DownState N1 := ⟨A, ∅, ∅⟩
    ∃ (fin : DownState N1) (t p : Nat),
      N1.DownCountedRun st0 fin t k p ∧ fin.remaining = ∅
  have pieces : ∀ A : Finset M.Atom,
      ∃ (k : Nat) (Q : M.proposition1217Run), A ∈ G →
        Q.start = U.state ∧ Q.remaining = U.state \ A ∧
        Q.fourCount = k ∧
        (∀ sa ∈ Q.steps,
          M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        Native A k := by
    intro A
    by_cases part : A ∈ G
    · obtain ⟨fin, t, k, p, Q, native, finished, start, remaining, four, shapes⟩ :=
        p1218_selectPart_original_run hpath hacyclic hreg htop hbottom hNoTwo
          canonical output part
      exact ⟨k, Q, fun _ =>
        ⟨start, remaining, four, shapes, fin, t, p, native, finished⟩⟩
    · exact ⟨0, M.p1218_emptyRun U.state, fun member => False.elim (part member)⟩
  choose f Q chosen using pieces
  obtain ⟨_, _, _, _, _, family, terminal, _⟩ := output
  have parts : ∀ A ∈ G,
      (Q A).start = U.state ∧ (Q A).remaining = U.state \ A ∧
      (Q A).fourCount = f A ∧
      (∀ sa ∈ (Q A).steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
    intro A part
    exact ⟨(chosen A part).1, (chosen A part).2.1,
      (chosen A part).2.2.1, (chosen A part).2.2.2.1⟩
  obtain ⟨R, start, remaining, four, shapes⟩ :=
    p1218_selectFamily_assemble_original_runs hpath family terminal Q f parts G
      (fun _ member => member)
  refine ⟨R, f, start, remaining, four, shapes, ?_⟩
  intro A part
  exact (chosen A part).2.2.2.2

end Boltzmann.Molecule.RawIncidence
