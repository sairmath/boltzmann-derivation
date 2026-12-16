module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneRun
public import Boltzmann.Molecule.Cutting.UpSigma

/-!
# Section 13: recording a genuine general UP execution

Source: Definition 12.1 and Proposition 12.2, used in the finishing steps
of Section 13.5. The existing `ToyUpRun` is a recording of the general
`UpStep` relation, despite its historical name. Its replay below assumes
regularity, not that every atom is a C-atom.

Empty phase-selection transitions are omitted from the elementary cutting
list. Every nonempty cut keeps its original pre-cut state and atom set.
The resulting original `proposition1217Run` has exactly the original final
carrier, and its counters agree with the counters of that same UP trace.
Finite termination constructs a complete tally from any no-C-top carrier;
no terminal-state, elementary-output or numerical certificate is required.

This is an UP execution bridge. It does not assert the 3COMPUP gain of
Proposition 13.7 or the completion of Stage 2's large-component branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- The actual elementary-cut positions of a recorded UP trace. Only its
empty phase transitions are removed. -/
noncomputable def proposition1218UpCutSteps (M : RawIncidence)
    (steps : List (UpState M × Finset M.Atom)) :
    List (Finset M.Atom × Finset M.Atom) := by
  classical
  exact (steps.filter fun entry => decide (entry.2 ≠ ∅)).map
    (fun entry => (entry.1.remaining, entry.2))

theorem p1218_upCutSteps_cons_empty (st : UpState M)
    (steps : List (UpState M × Finset M.Atom)) :
    M.proposition1218UpCutSteps ((st, ∅) :: steps) =
      M.proposition1218UpCutSteps steps := by
  classical
  simp [proposition1218UpCutSteps]

theorem p1218_upCutSteps_cons_nonempty (st : UpState M)
    {A : Finset M.Atom} (hne : A ≠ ∅)
    (steps : List (UpState M × Finset M.Atom)) :
    M.proposition1218UpCutSteps ((st, A) :: steps) =
      (st.remaining, A) :: M.proposition1218UpCutSteps steps := by
  classical
  simp [proposition1218UpCutSteps, hne]

/-- Prepend one elementary piece at its actual current state. The tail
starts at exactly the complement of that piece. -/
def p1218_upPrependPiece (M : RawIncidence)
    (S A : Finset M.Atom) (R : M.proposition1217Run)
    (next : R.start = S \ A) (subset : A ⊆ S)
    (elementary : M.PieceIsElementary S A) : M.proposition1217Run where
  start := S
  steps := (S, A) :: R.steps
  piece_subset := by
    intro sa member
    rcases List.mem_cons.mp member with rfl | member
    · exact subset
    · exact R.piece_subset sa member
  elementary := by
    intro sa member
    rcases List.mem_cons.mp member with rfl | member
    · exact elementary
    · exact R.elementary sa member
  chain := List.isChain_cons.mpr
    ⟨fun sa member => (R.head sa member).trans next, R.chain⟩
  head := by
    intro sa member
    have equal : (S, A) = sa := Option.mem_some_iff.mp member
    exact congrArg Prod.fst equal.symm

theorem p1218_upPrependPiece_remaining
    (S A : Finset M.Atom) (R : M.proposition1217Run)
    (next : R.start = S \ A) (subset : A ⊆ S)
    (elementary : M.PieceIsElementary S A) :
    (M.p1218_upPrependPiece S A R next subset elementary).remaining = R.remaining := by
  change M.proposition1217Remaining (S \ A) R.steps =
    M.proposition1217Remaining R.start R.steps
  rw [next]

/-- Replay a recorded general UP trace in the original partial-run
interface. The exact projected list identifies every counted cut. -/
theorem proposition1218_upRun_exists_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (trace : M.ToyUpRun st steps fin) :
    M.UpInvariant st → M.MonoProperty st →
      ∃ R : M.proposition1217Run, R.start = st.remaining ∧
        R.remaining = fin.remaining ∧ R.steps = M.proposition1218UpCutSteps steps := by
  classical
  induction trace with
  | nil st =>
      intro _ _
      exact ⟨M.p1218_emptyRun st.remaining, rfl, rfl, rfl⟩
  | @cons st next fin A steps step tail ih =>
      intro inv mono
      obtain ⟨R, start, remaining, recorded⟩ :=
        ih (step.upInvariant inv)
          (M.monoProperty_step hpath hacyclic hreg htop hbottom step inv mono)
      by_cases empty : A = ∅
      · subst A
        have unchanged : next.remaining = st.remaining := by
          simpa only [Finset.sdiff_empty] using step.remaining_eq_sdiff
        exact ⟨R, start.trans unchanged, remaining,
          recorded.trans (p1218_upCutSteps_cons_empty st steps).symm⟩
      · have elementary := M.upStep_pieceIsElementary hpath hacyclic hreg htop
          hbottom hnoTwo step inv mono (Finset.nonempty_iff_ne_empty.mpr empty)
        have nextStart : R.start = st.remaining \ A := start.trans step.remaining_eq_sdiff
        let Q := M.p1218_upPrependPiece st.remaining A R nextStart
          (step.cut_subset inv) elementary
        refine ⟨Q, rfl, ?_, ?_⟩
        · exact (p1218_upPrependPiece_remaining st.remaining A R nextStart
            (step.cut_subset inv) elementary).trans remaining
        · change (st.remaining, A) :: R.steps = _
          rw [recorded, p1218_upCutSteps_cons_nonempty st empty steps]

/-- Removing empty controls preserves every piece counter whose predicate
does not accept the empty piece. This applies to the original Four and Good
predicates and does not introduce a separate tally of outputs. -/
theorem proposition1218_upCutSteps_count_eq
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (empty : ∀ S : Finset M.Atom, ¬ P S ∅)
    (steps : List (UpState M × Finset M.Atom)) :
    (M.proposition1218UpCutSteps steps).countP (fun sa => decide (P sa.1 sa.2)) =
      M.toyUpCount P steps := by
  classical
  change _ = (steps.filter fun entry => decide (P entry.1.remaining entry.2)).length
  rw [← List.countP_eq_length_filter]
  induction steps with
  | nil => simp [proposition1218UpCutSteps]
  | cons entry steps ih =>
      obtain ⟨st, A⟩ := entry
      by_cases hA : A = ∅
      · subst A
        rw [p1218_upCutSteps_cons_empty, List.countP_cons, ih]
        simp [empty]
      · rw [p1218_upCutSteps_cons_nonempty st hA, List.countP_cons, List.countP_cons, ih]

/-- The replay's Four counter is exactly the Four counter of the supplied
trace, evaluated at the same original pre-cut states. -/
theorem proposition1218_upRun_fourCount_eq
    {R : M.proposition1217Run} {steps : List (UpState M × Finset M.Atom)}
    (recorded : R.steps = M.proposition1218UpCutSteps steps) :
    R.fourCount = M.toyUpCount M.PieceIsFour steps := by
  classical
  unfold proposition1217Run.fourCount
  rw [recorded]
  apply proposition1218_upCutSteps_count_eq
  intro S four
  obtain ⟨n, equal, _⟩ := four
  exact (Finset.singleton_ne_empty n) equal.symm

/-- The same replay also retains the original Definition 9.4 Good count;
no goodness hypothesis is needed for this equality of counters. -/
theorem proposition1218_upRun_goodCount_eq
    {R : M.proposition1217Run} {steps : List (UpState M × Finset M.Atom)}
    (recorded : R.steps = M.proposition1218UpCutSteps steps)
    {d : ℕ} (D : M.SplittingData d) :
    R.goodCount D = M.toyUpCount (fun S A => M.IsGoodPiece S A D) steps := by
  classical
  unfold proposition1217Run.goodCount
  rw [recorded]
  apply proposition1218_upCutSteps_count_eq (M := M) (fun S A => M.IsGoodPiece S A D)
  intro S good
  exact Finset.not_nonempty_empty
    (proposition1217_pieceIsElementary_nonempty (pieceIsElementary_of_isGoodPiece good))

/-- If a genuine UP trace terminates, its exact replay is a complete
original tally, with both original counters transported from the same trace. -/
theorem proposition1218_upRun_exists_tally
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (trace : M.ToyUpRun st steps fin) (inv : M.UpInvariant st)
    (mono : M.MonoProperty st) (terminal : fin.remaining = ∅) :
    ∃ T : M.proposition1217Tally, T.start = st.remaining ∧
      T.steps = M.proposition1218UpCutSteps steps ∧
      T.fourCount = M.toyUpCount M.PieceIsFour steps ∧
      ∀ (d : ℕ) (D : M.SplittingData d),
        T.goodCount D = M.toyUpCount (fun S A => M.IsGoodPiece S A D) steps := by
  obtain ⟨R, start, remaining, recorded⟩ :=
    proposition1218_upRun_exists_run hpath hacyclic hreg htop hbottom hnoTwo trace inv mono
  let T : M.proposition1217Tally := {
    toproposition1217Run := R
    complete := remaining.trans terminal }
  refine ⟨T, start, recorded, proposition1218_upRun_fourCount_eq recorded, ?_⟩
  intro d D
  exact proposition1218_upRun_goodCount_eq recorded D

/-- UP on any actual carrier with no C-top fixed end constructs a complete
elementary tally. Its terminating trace and exact counters are conclusions,
and O-atoms are allowed throughout. -/
theorem proposition1218_up_exists_complete_tally
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (S : Finset M.Atom) (noTop : M.NoCTopFixedEndIn S S) :
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M)
      (T : M.proposition1217Tally),
      M.ToyUpRun (⟨S, ∅, ∅⟩ : UpState M) steps fin ∧ fin.remaining = ∅ ∧
      T.start = S ∧ T.steps = M.proposition1218UpCutSteps steps ∧
      T.fourCount = M.toyUpCount M.PieceIsFour steps ∧
      ∀ (d : ℕ) (D : M.SplittingData d),
        T.goodCount D = M.toyUpCount (fun Q A => M.IsGoodPiece Q A D) steps := by
  classical
  let st : UpState M := ⟨S, ∅, ∅⟩
  have inv : M.UpInvariant st :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono : M.MonoProperty st := by
    constructor
    · intro p member
      simp only [st, Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [st, Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  obtain ⟨fin, reach, terminal⟩ := M.exists_terminal_upRun hacyclic st inv
  obtain ⟨steps, trace⟩ := M.toyUpRun_of_upReaches reach
  obtain ⟨T, start, recorded, four, good⟩ :=
    proposition1218_upRun_exists_tally hpath hacyclic hreg htop hbottom hnoTwo
      trace inv mono terminal
  exact ⟨steps, fin, T, trace, terminal, start, recorded, four, good⟩

end Boltzmann.Molecule.RawIncidence
