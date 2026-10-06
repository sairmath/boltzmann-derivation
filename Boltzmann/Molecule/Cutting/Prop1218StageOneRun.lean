module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneSeeds
public import Boltzmann.Molecule.Cutting.PieceShape

/-!
# Section 13, Stage 1: an elementary singleton seed execution

Source: arXiv:2408.07818v3, printed pages 166--167. Each original upper
2-connection is cut as a singleton, followed later by degree-two cleanup.
Every intermediate prefix is a subset of the original selected set, so the
proved seed invariant supplies (MONO) at that actual current state. The
singleton shape theorem then proves elementary output internally.

This module constructs an original `proposition1217Run`, with exactly one
recorded step per original seed. In particular its Four count is at most
the seed count. Neither an elementary-output certificate nor a counting
certificate is part of the input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The two fixed-end clauses of the stage invariant are exactly (MONO) on
an auxiliary UP state. No UP execution invariant is needed for local shape. -/
theorem proposition1218StageOneInvariant.monoProperty
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U) :
    M.MonoProperty (⟨U.state, U.lower, ∅⟩ : UpState M) := by
  classical
  have complement : U.state \ U.lower = U.upper := by
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨ha, hnot⟩
      have parts : a ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ ha
      exact (Finset.mem_union.mp parts).elim id (fun h => False.elim (hnot h))
    · intro ha
      exact ⟨proposition1217_upper_subset_state U ha,
        fun hl => Finset.disjoint_left.mp U.disjoint_parts ha hl⟩
  change M.NoCBottomFixedEndIn U.state (U.lower \ ∅) ∧
    M.NoCTopFixedEndIn U.state (U.state \ (U.lower \ ∅))
  simpa only [Finset.sdiff_empty, complement] using And.intro inv.noBottom inv.noTop

/-- A surviving singleton is elementary in every actual intermediate state
carrying the stage invariant, including states that already have degree two. -/
theorem proposition1218StageOneInvariant.singleton_elementary
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {n : M.Atom} (hn : n ∈ U.state) : M.PieceIsElementary U.state {n} := by
  rcases M.pieceShape_singleton hpath hacyclic hreg htop hbottom
      inv.monoProperty hn with two | three | four
  · exact M.pieceIsElementary_of_pieceIsTwo two
  · exact M.pieceIsElementary_of_pieceIsThree three
  · exact M.pieceIsElementary_of_pieceIsFour four

/-- The empty trace is a run on its own exact starting state. -/
def p1218_emptyRun (M : RawIncidence) (S : Finset M.Atom) :
    M.proposition1217Run where
  start := S
  steps := []
  piece_subset := by simp
  elementary := by simp
  chain := by simp
  head := by simp

/-- Prepend one proved elementary singleton to a run that starts from its
exact remainder. This is only the trace constructor; the seed producer below
proves both local premises from the original stage invariant. -/
noncomputable def p1218_prependSingleton (M : RawIncidence)
    (S : Finset M.Atom) (n : M.Atom) (R : M.proposition1217Run)
    (next : R.start = S \ {n}) (member : n ∈ S)
    (elementary : M.PieceIsElementary S {n}) : M.proposition1217Run := by
  classical
  exact {
    start := S
    steps := (S, {n}) :: R.steps
    piece_subset := by
      intro sa hsa
      rcases List.mem_cons.mp hsa with rfl | hsa
      · exact Finset.singleton_subset_iff.mpr member
      · exact R.piece_subset sa hsa
    elementary := by
      intro sa hsa
      rcases List.mem_cons.mp hsa with rfl | hsa
      · exact elementary
      · exact R.elementary sa hsa
    chain := List.isChain_cons.mpr
      ⟨fun sa hsa => (R.head sa hsa).trans next, R.chain⟩
    head := by
      intro sa hsa
      have equal : (S, {n}) = sa := Option.mem_some_iff.mp hsa
      exact congrArg Prod.fst equal.symm }

/-- Prepending the recorded singleton has precisely the same eventual
remainder as its tail run. -/
theorem p1218_prependSingleton_remaining
    (S : Finset M.Atom) (n : M.Atom) (R : M.proposition1217Run)
    (next : R.start = S \ {n}) (member : n ∈ S)
    (elementary : M.PieceIsElementary S {n}) :
    (M.p1218_prependSingleton S n R next member elementary).remaining = R.remaining := by
  change M.proposition1217Remaining (S \ {n}) R.steps =
    M.proposition1217Remaining R.start R.steps
  rw [next]

/-- The original `#{4}` counter never exceeds the number of recorded cuts. -/
theorem p1218_run_fourCount_le_length (R : M.proposition1217Run) :
    R.fourCount ≤ R.steps.length := by
  classical
  exact List.countP_le_length

/-- Starting after any already executed original seed prefix, cut each atom
of a disjoint remaining original seed set exactly once. Every new singleton
is elementary in its actual pre-cut state, produced by the seed invariant. -/
theorem proposition1218_stageOneSeedRun_from_prefix
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U)
    (todo : Finset M.Atom) :
    ∀ done : Finset M.Atom, done ⊆ M.proposition1218UpperTwoConnections U →
      todo ⊆ M.proposition1218UpperTwoConnections U → Disjoint done todo →
      ∃ R : M.proposition1217Run,
        R.start = U.state \ done ∧ R.remaining = U.state \ (done ∪ todo) ∧
        R.steps.length = todo.card ∧
        ∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n} := by
  classical
  induction todo using Finset.induction_on with
  | empty =>
      intro done _ _ _
      refine ⟨M.p1218_emptyRun (U.state \ done), rfl, ?_, rfl, ?_⟩
      · simp [p1218_emptyRun, proposition1217Run.remaining, proposition1217Remaining]
      · simp [p1218_emptyRun]
  | @insert n todo hn ih =>
      intro done hdone htodo hdisjoint
      have hnSeed : n ∈ M.proposition1218UpperTwoConnections U :=
        htodo (Finset.mem_insert_self n todo)
      have hnNotDone : n ∉ done := by
        intro hnDone
        exact Finset.disjoint_left.mp hdisjoint hnDone (Finset.mem_insert_self n todo)
      have hnState : n ∈ U.state := proposition1217_upper_subset_state U
        (p1218_upperTwoConnections_subset U hnSeed)
      have hnCurrent : n ∈ U.state \ done := Finset.mem_sdiff.mpr ⟨hnState, hnNotDone⟩
      have doneNext : insert n done ⊆ M.proposition1218UpperTwoConnections U := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hnSeed
        · exact hdone ha
      have todoNext : todo ⊆ M.proposition1218UpperTwoConnections U :=
        fun a ha => htodo (Finset.mem_insert_of_mem ha)
      have disjointNext : Disjoint (insert n done) todo := by
        apply Finset.disjoint_left.mpr
        intro a ha hatodo
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hn hatodo
        · exact Finset.disjoint_left.mp hdisjoint ha (Finset.mem_insert_of_mem hatodo)
      obtain ⟨tail, tailStart, tailRemaining, tailLength, tailSingletons⟩ :=
        ih (insert n done) doneNext todoNext disjointNext
      have stateNext : (U.state \ done) \ {n} = U.state \ insert n done := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
        tauto
      have next : tail.start = (U.state \ done) \ {n} := tailStart.trans stateNext.symm
      have currentInv : M.proposition1218StageOneInvariant hbond (U.afterFreeCut done) :=
        inv.afterFreeCutSeeds hpath hbottom hdone
      have elementary : M.PieceIsElementary (U.state \ done) {n} :=
        currentInv.singleton_elementary hpath hacyclic hreg htop hbottom hnCurrent
      let run := M.p1218_prependSingleton (U.state \ done) n tail next hnCurrent elementary
      refine ⟨run, rfl, ?_, ?_, ?_⟩
      · have sameRemoved : insert n done ∪ todo = done ∪ insert n todo := by
          ext a
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        exact (p1218_prependSingleton_remaining (U.state \ done) n tail
          next hnCurrent elementary).trans (tailRemaining.trans (congrArg (U.state \ ·) sameRemoved))
      · change tail.steps.length + 1 = (insert n todo).card
        rw [tailLength, Finset.card_insert_of_notMem hn]
      · intro sa hsa
        change sa ∈ (U.state \ done, {n}) :: tail.steps at hsa
        rcases List.mem_cons.mp hsa with rfl | hsa
        · exact ⟨n, rfl⟩
        · exact tailSingletons sa hsa

/-- The complete literal seed prefix, with exact original start, remainder,
step count and original Four counter. Its proof supplies every elementary
piece and every intermediate invariant internally. -/
theorem proposition1218_stageOneSeedRun_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U) :
    ∃ R : M.proposition1217Run, R.start = U.state ∧
      R.remaining = U.state \ M.proposition1218UpperTwoConnections U ∧
      R.steps.length = (M.proposition1218UpperTwoConnections U).card ∧
      R.fourCount ≤ (M.proposition1218UpperTwoConnections U).card ∧
      ∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n} := by
  classical
  obtain ⟨R, start, remaining, length, singletons⟩ :=
    proposition1218_stageOneSeedRun_from_prefix hpath hacyclic hreg htop hbottom
      U inv (M.proposition1218UpperTwoConnections U) ∅ (Finset.empty_subset _)
      (Finset.Subset.refl _) (Finset.disjoint_empty_left _)
  refine ⟨R, ?_, ?_, length, ?_, singletons⟩
  · simpa only [Finset.sdiff_empty] using start
  · simpa only [Finset.empty_union] using remaining
  · simpa only [length] using p1218_run_fourCount_le_length R

/-- A degree-two singleton has the paper's actual `{2}` shape. The needed
same-side fixed-end condition is proved from the current UD partition. -/
theorem proposition1218StageOneInvariant.singleton_two
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {n : M.Atom} (hn : n ∈ U.state) (degree : M.degreeIn U.state n = 2) :
    M.PieceIsTwo U.state {n} := by
  classical
  refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic hreg hn degree ?_⟩
  intro kind
  by_cases upper : n ∈ U.upper
  · refine ⟨.bottom, ?_⟩
    intro p atom fixed
    cases side : M.portSide p with
    | bottom => rfl
    | top =>
        exact False.elim (inv.noTop p (by simpa only [atom] using upper)
          (by simpa only [atom] using kind) side fixed)
  · have parts : n ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ hn
    have lower : n ∈ U.lower := (Finset.mem_union.mp parts).resolve_left upper
    refine ⟨.top, ?_⟩
    intro p atom fixed
    cases side : M.portSide p with
    | top => rfl
    | bottom =>
        exact False.elim (inv.noBottom p (by simpa only [atom] using lower)
          (by simpa only [atom] using kind) side fixed)

/-- The singleton degree distinguishes `{2}` and `{4}` without any counting
or geometrical premise. -/
theorem p1218_not_four_of_two {S A : Finset M.Atom}
    (two : M.PieceIsTwo S A) : ¬ M.PieceIsFour S A := by
  obtain ⟨n, nEq, nDegree, _⟩ := two
  rintro ⟨m, mEq, mDegree⟩
  have equal := Finset.singleton_injective (nEq.symm.trans mEq)
  subst m
  omega

/-- A trace consisting of actual `{2}` outputs contributes no `{4}`. -/
theorem p1218_run_fourCount_eq_zero_of_two (R : M.proposition1217Run)
    (two : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) : R.fourCount = 0 := by
  classical
  show List.countP _ R.steps = 0
  rw [List.countP_eq_zero]
  intro sa hsa
  simp only [decide_eq_true_eq]
  exact p1218_not_four_of_two (two sa hsa)

/-- Replay the existing degree-two trace in the original run interface.
Every output is proved to be `{2}` at its recorded current state. -/
theorem proposition1218_degreeTwoRun_to_run_two
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed}
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    ∀ U : M.proposition1217UD, U.state = S →
      M.proposition1218StageOneInvariant hbond U →
      ∃ R : M.proposition1217Run, R.start = U.state ∧ R.remaining = T ∧
        R.steps.length = cuts.length ∧
        ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 := by
  classical
  induction trace with
  | nil S =>
      intro U state inv
      refine ⟨M.p1218_emptyRun U.state, rfl, ?_, rfl, ?_⟩
      · exact state
      · simp [p1218_emptyRun]
  | @cons S T n rest member degree tail ih =>
      intro U state inv
      have hn : n ∈ U.state := state.symm ▸ (Finset.mem_inter.mp member).2
      have hdegree : M.degreeIn U.state n = 2 := state.symm ▸ degree
      let next := U.afterFreeCut {n}
      have nextState : next.state = S \ {n} := by
        change U.state \ {n} = S \ {n}
        rw [state]
      have nextInv : M.proposition1218StageOneInvariant hbond next :=
        inv.erase_degreeTwo hpath hacyclic hreg htop hbottom hn hdegree
      obtain ⟨tailRun, tailStart, tailRemaining, tailLength, tailTwo⟩ :=
        ih next nextState nextInv
      have two := inv.singleton_two hpath hacyclic hreg hn hdegree
      have elementary := M.pieceIsElementary_of_pieceIsTwo two
      let run := M.p1218_prependSingleton U.state n tailRun tailStart hn elementary
      refine ⟨run, rfl, ?_, ?_, ?_⟩
      · exact (p1218_prependSingleton_remaining U.state n tailRun tailStart hn elementary).trans
          tailRemaining
      · change tailRun.steps.length + 1 = rest.length + 1
        rw [tailLength]
      · intro sa hsa
        change sa ∈ (U.state, {n}) :: tailRun.steps at hsa
        rcases List.mem_cons.mp hsa with rfl | hsa
        · exact two
        · exact tailTwo sa hsa

/-- Degree-two cleanup gives an original run with exact terminal state and
zero Four count, not merely a state-level reachability witness. -/
theorem proposition1218_degreeTwoRun_to_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U)
    {A T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A U.state cuts T) :
    ∃ R : M.proposition1217Run, R.start = U.state ∧ R.remaining = T ∧
      R.steps.length = cuts.length ∧ R.fourCount = 0 ∧
      ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 := by
  obtain ⟨R, start, remaining, length, two⟩ :=
    proposition1218_degreeTwoRun_to_run_two hpath hacyclic hreg htop hbottom trace U rfl inv
  exact ⟨R, start, remaining, length, p1218_run_fourCount_eq_zero_of_two R two, two⟩

/-- Concatenate two partial runs when the second starts at the exact state
left by the first. This preserves the original list and elementary records. -/
def proposition1217Run.appendRun (R Q : M.proposition1217Run)
    (middle : Q.start = R.remaining) : M.proposition1217Run where
  start := R.start
  steps := R.steps ++ Q.steps
  piece_subset := by
    intro sa hsa
    rcases List.mem_append.mp hsa with hsa | hsa
    · exact R.piece_subset sa hsa
    · exact Q.piece_subset sa hsa
  elementary := by
    intro sa hsa
    rcases List.mem_append.mp hsa with hsa | hsa
    · exact R.elementary sa hsa
    · exact Q.elementary sa hsa
  chain := by
    refine R.chain.append Q.chain ?_
    intro x hx y hy
    rw [Q.head y hy, middle, R.remaining_of_getLast hx]
  head := by
    intro sa hsa
    cases hR : R.steps with
    | nil =>
        rw [hR, List.nil_append] at hsa
        rw [Q.head sa hsa, middle, R.remaining_eq, hR]
        rfl
    | cons s rest =>
        rw [hR, List.cons_append] at hsa
        have equal : s = sa := Option.mem_some_iff.mp (by simpa using hsa)
        rw [← equal]
        exact R.head s (by rw [hR]; rfl)

theorem proposition1217Run.appendRun_start (R Q : M.proposition1217Run)
    (middle : Q.start = R.remaining) : (R.appendRun Q middle).start = R.start := rfl

/-- Concatenation ends at the second run's actual final state. -/
theorem proposition1217Run.appendRun_remaining (R Q : M.proposition1217Run)
    (middle : Q.start = R.remaining) : (R.appendRun Q middle).remaining = Q.remaining := by
  change M.proposition1217Remaining R.start (R.steps ++ Q.steps) = Q.remaining
  rw [proposition1217_remaining_append, ← R.remaining_eq, ← middle]
  rfl

/-- The original Four counter is additive on the concatenated actual runs. -/
theorem proposition1217Run.appendRun_fourCount (R Q : M.proposition1217Run)
    (middle : Q.start = R.remaining) :
    (R.appendRun Q middle).fourCount = R.fourCount + Q.fourCount := by
  show List.countP _ (R.steps ++ Q.steps) = _
  exact List.countP_append

end Boltzmann.Molecule.RawIncidence
