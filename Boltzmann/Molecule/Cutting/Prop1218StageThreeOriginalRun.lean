module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreePairShape
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeFreeCutDown

/-!
# Original partial Run from the actual SELECT-part execution

Replay the same counted native DOWN execution as an original elementary
cutting. The original state retains atoms outside the selected part.
Original piece shapes and the exact later degrees preserve every cut and
its Four counter; no original DOWN priority reflection is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath

variable {M : RawIncidence}

private theorem currentFreeCut_step_original_shape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    (S A : Finset M.Atom) (insideA : A ⊆ S) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    ∀ {st next : DownState N1} {C : Finset M.Atom},
      st.remaining ⊆ A → N1.DownInvariant st → N1.MonoDownProperty st →
        N1.DownStep st C next →
          C ⊆ st.remaining ∧ next.remaining = st.remaining \ C ∧
            (C = ∅ ∨ M.PieceIsTwo (S \ (A \ st.remaining)) C ∨
              M.PieceIsThree (S \ (A \ st.remaining)) C ∨
                M.PieceIsFour (S \ (A \ st.remaining)) C ∨
                  M.PieceIsThirtyThreeA (S \ (A \ st.remaining)) C) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  let acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  change ∀ {st next : DownState N1} {C : Finset M.Atom}, _
  intro st next C inside inv mono step
  have remainingEq : A \ (A \ st.remaining) = st.remaining := by
    ext a
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => by tauto, fun h => ⟨inside h, fun bad => bad.2 h⟩⟩
  have stateEq : (⟨A \ (A \ st.remaining), st.focus, st.anchor⟩ : DownState N1) = st :=
    congrArg (fun B : Finset N1.Atom => (⟨B, st.focus, st.anchor⟩ : DownState N1))
      remainingEq
  have singleton {a : M.Atom} (member : a ∈ st.remaining) :
      M.PieceIsTwo (S \ (A \ st.remaining)) {a} ∨
        M.PieceIsThree (S \ (A \ st.remaining)) {a} ∨
          M.PieceIsFour (S \ (A \ st.remaining)) {a} := by
    apply p1218_currentFreeCut_singleton_pieceShape hpath hacyclic hreg htop hbottom
      S A (A \ st.remaining) st.focus st.anchor insideA Finset.sdiff_subset
      (by rw [remainingEq]; exact member)
    change N1.MonoDownProperty (⟨A \ (A \ st.remaining), st.focus, st.anchor⟩ : DownState N1)
    rw [stateEq]
    exact mono
  have remainingLaw (N : RawIncidence) {st next : DownState N} {C : Finset N.Atom}
      (step : N.DownStep st C next) : next.remaining = st.remaining \ C := by
    cases step <;> ext a <;>
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.notMem_empty, not_false_eq_true, and_true] <;> tauto
  have classify (N : RawIncidence) (P : Finset N.Atom → Prop)
      {st next : DownState N} {C : Finset N.Atom}
      (inv : N.DownInvariant st) (step : N.DownStep st C next)
      (single : ∀ a ∈ st.remaining, P {a})
      (pair : ∀ m k, N.IsLowestIn st.focus m → N.degreeIn st.remaining m = 3 →
        N.degreeIn st.remaining k = 3 →
          (N.OvParentIn st.remaining k m ∨ N.OvParentIn st.remaining m k) → P {m, k}) :
      C = ∅ ∨ P C := by
    cases step with
    | @degTwo a _ member _ =>
        exact Or.inr (single a member)
    | chooseDegThree _ _ _ => exact Or.inl rfl
    | chooseAny _ _ _ _ => exact Or.inl rfl
    | @cutSingle a lowest _ =>
        exact Or.inr (single a (inv.focus_subset lowest.1))
    | @cutPair m k lowest degreeM _ _ degreeK adjacent =>
        exact Or.inr (pair m k lowest degreeM degreeK adjacent)
  refine ⟨fun a member => N1.downMem_remaining_of_mem_cut step inv member,
    remainingLaw N1 step, ?_⟩
  apply classify N1 _ inv step
  · intro a member
    rcases singleton member with two | three | four
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
  · intro m k lowest degreeM degreeK adjacent
    refine Or.inr (Or.inr (Or.inr ?_))
    apply p1218_currentFreeCut_pair_pieceShape hpath hacyclic hreg hNoTwo
      S A (A \ st.remaining) st.focus st.anchor insideA Finset.sdiff_subset
    · change N1.DownInvariant (⟨A \ (A \ st.remaining), st.focus, st.anchor⟩ : DownState N1)
      rw [stateEq]
      exact inv
    · change N1.MonoDownProperty (⟨A \ (A \ st.remaining), st.focus, st.anchor⟩ : DownState N1)
      rw [stateEq]
      exact mono
    · exact lowest
    · change N1.degreeIn (A \ (A \ st.remaining)) m = 3
      exact (congrArg (fun B : Finset N1.Atom => N1.degreeIn B m) remainingEq).trans degreeM
    · change N1.degreeIn (A \ (A \ st.remaining)) k = 3
      exact (congrArg (fun B : Finset N1.Atom => N1.degreeIn B k) remainingEq).trans degreeK
    · change N1.OvParentIn (A \ (A \ st.remaining)) k m ∨
        N1.OvParentIn (A \ (A \ st.remaining)) m k
      exact Eq.mpr (congrArg (fun B : Finset N1.Atom =>
        N1.OvParentIn B k m ∨ N1.OvParentIn B m k) remainingEq) adjacent

private theorem currentFreeCut_countedRun_original
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    (S A : Finset M.Atom) (insideA : A ⊆ S) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    let st0 : DownState N1 := ⟨A, ∅, ∅⟩
    (∀ st : DownState N1, N1.DownReaches st0 st →
      N1.DownInvariant st ∧ N1.MonoDownProperty st) →
    ∀ {st fin : DownState N1} {t f p : Nat},
      st.remaining ⊆ A → N1.DownReaches st0 st →
        N1.DownCountedRun st fin t f p →
          ∃ R : M.proposition1217Run,
            R.start = S \ (A \ st.remaining) ∧
            R.remaining = S \ (A \ fin.remaining) ∧ R.fourCount = f ∧
            (∀ sa ∈ R.steps,
              M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
                M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  let acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  let st0 : DownState N1 := ⟨A, ∅, ∅⟩
  change (∀ st : DownState N1, N1.DownReaches st0 st →
    N1.DownInvariant st ∧ N1.MonoDownProperty st) → _
  intro allStates
  have degree {st : DownState N1} {a : M.Atom}
      (inside : st.remaining ⊆ A) (member : a ∈ st.remaining) :
      N1.degreeIn st.remaining a = M.degreeIn (S \ (A \ st.remaining)) a := by
    have remainingEq : A \ (A \ st.remaining) = st.remaining := by
      ext b
      simp only [Finset.mem_sdiff]
      exact ⟨fun h => by tauto, fun h => ⟨inside h, fun bad => bad.2 h⟩⟩
    have transported := p1218_currentFreeCut_degree_sdiff hpath hacyclic hreg
      S A (A \ st.remaining) insideA Finset.sdiff_subset
      (a := a) (by rw [remainingEq]; exact member)
    change N1.degreeIn (A \ (A \ st.remaining)) a = _ at transported
    exact (congrArg (fun B : Finset N1.Atom => N1.degreeIn B a) remainingEq).symm.trans
      transported
  have singletonFour {st : DownState N1} {a : M.Atom}
      (inside : st.remaining ⊆ A) (member : a ∈ st.remaining) :
      M.PieceIsFour (S \ (A \ st.remaining)) {a} ↔
        N1.degreeIn st.remaining a = 4 := by
    constructor
    · rintro ⟨b, equal, four⟩
      have same : b = a := (Finset.singleton_inj.mp equal).symm
      subst b
      exact (degree inside member).trans
        ((M.pieceDegree_singleton_eq_degreeIn hpath hreg _ a).symm.trans four)
    · intro four
      exact M.pieceIsFour_of_degreeIn_eq_four hpath hreg
        ((degree inside member).symm.trans four)
  have differenceLaw (B C : Finset M.Atom) (cut : C ⊆ A) :
      S \ (A \ (B \ C)) = (S \ (A \ B)) \ C := by
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨inS, keep⟩
      refine ⟨⟨inS, fun bad => keep ⟨bad.1, fun live => bad.2 live.1⟩⟩, ?_⟩
      exact fun inC => keep ⟨cut inC, fun live => live.2 inC⟩
    · rintro ⟨⟨inS, keep⟩, outside⟩
      exact ⟨inS, fun bad => keep ⟨bad.1, fun live => bad.2 ⟨live, outside⟩⟩⟩
  have prepend {st next : DownState N1} {C : Finset M.Atom}
      (inside : st.remaining ⊆ A) (reach : N1.DownReaches st0 st)
      (step : N1.DownStep st C next) (nonempty : C ≠ ∅)
      (R : M.proposition1217Run)
      (start : R.start = S \ (A \ next.remaining))
      (shapes : ∀ sa ∈ R.steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
      ∃ Q : M.proposition1217Run,
        Q.start = S \ (A \ st.remaining) ∧ Q.remaining = R.remaining ∧
        Q.fourCount = R.fourCount +
          (if decide (M.PieceIsFour (S \ (A \ st.remaining)) C) then 1 else 0) ∧
        (∀ sa ∈ Q.steps,
          M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
    obtain ⟨inv, mono⟩ := allStates st reach
    obtain ⟨cut, remaining, alternatives⟩ := currentFreeCut_step_original_shape
      hpath hacyclic hreg htop hbottom hNoTwo S A insideA inside inv mono step
    have headShape :
        M.PieceIsTwo (S \ (A \ st.remaining)) C ∨
          M.PieceIsThree (S \ (A \ st.remaining)) C ∨
            M.PieceIsFour (S \ (A \ st.remaining)) C ∨
              M.PieceIsThirtyThreeA (S \ (A \ st.remaining)) C :=
      alternatives.resolve_left nonempty
    have elementary : M.PieceIsElementary (S \ (A \ st.remaining)) C := by
      rcases headShape with two | three | four | pair
      · exact M.pieceIsElementary_of_pieceIsTwo two
      · exact M.pieceIsElementary_of_pieceIsThree three
      · exact M.pieceIsElementary_of_pieceIsFour four
      · exact M.pieceIsElementary_of_pieceIsThirtyThreeA pair
    have originalCut : C ⊆ S \ (A \ st.remaining) := by
      intro a member
      exact Finset.mem_sdiff.mpr ⟨insideA (inside (cut member)),
        fun bad => (Finset.mem_sdiff.mp bad).2 (cut member)⟩
    have nextState : S \ (A \ next.remaining) = (S \ (A \ st.remaining)) \ C :=
      (congrArg (fun B : Finset M.Atom => S \ (A \ B)) remaining).trans
        (differenceLaw st.remaining C (fun _ member => inside (cut member)))
    have nextStart : R.start = (S \ (A \ st.remaining)) \ C :=
      start.trans nextState
    let Q := M.p1218_upPrependPiece (S \ (A \ st.remaining)) C R nextStart
      originalCut elementary
    refine ⟨Q, rfl, p1218_upPrependPiece_remaining _ _ _ _ _ _, ?_, ?_⟩
    · change List.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2))
        ((S \ (A \ st.remaining), C) :: R.steps) = _
      rw [List.countP_cons]
      rfl
    · intro sa member
      change sa ∈ (S \ (A \ st.remaining), C) :: R.steps at member
      rcases List.mem_cons.mp member with equal | member
      · subst sa
        exact headShape
      · exact shapes sa member
  intro st fin t f p inside reach run
  revert inside reach
  induction run with
  | nil st =>
      intro _ _
      refine ⟨M.p1218_emptyRun (S \ (A \ st.remaining)), rfl, rfl, rfl, ?_⟩
      intro sa member
      simp only [p1218_emptyRun, List.not_mem_nil] at member
  | @bookkeeping st next fin C t f p step empty _ ih =>
      intro inside reach
      have nextReach : N1.DownReaches st0 next :=
        Relation.ReflTransGen.tail reach ⟨C, step⟩
      obtain ⟨R, start, remaining, four, shapes⟩ :=
        ih ((downStep_remaining_subset step).trans inside) nextReach
      obtain ⟨inv, mono⟩ := allStates st reach
      have deletion := (currentFreeCut_step_original_shape hpath hacyclic hreg
        htop hbottom hNoTwo S A insideA inside inv mono step).2.1
      have unchanged : next.remaining = st.remaining := by
        simpa only [empty, Finset.sdiff_empty] using deletion
      exact ⟨R, by simpa only [unchanged] using start, remaining, four, shapes⟩
  | @cutTwo st next fin C t f p a step single two _ ih =>
      intro inside reach
      have nextReach : N1.DownReaches st0 next :=
        Relation.ReflTransGen.tail reach ⟨C, step⟩
      obtain ⟨R, start, remaining, four, shapes⟩ :=
        ih ((downStep_remaining_subset step).trans inside) nextReach
      have nonempty : C ≠ ∅ := by rw [single]; exact Finset.singleton_ne_empty a
      obtain ⟨Q, qstart, qremaining, qfour, qshapes⟩ :=
        prepend inside reach step nonempty R start shapes
      have member : a ∈ st.remaining := N1.downMem_remaining_of_mem_cut step
        (allStates st reach).1 (by rw [single]; simp)
      have notFour : ¬ M.PieceIsFour (S \ (A \ st.remaining)) C := by
        rw [single]
        intro headFour
        have nativeFour := (singletonFour inside member).mp headFour
        exact (by decide : (2 : Nat) ≠ 4) (two.symm.trans nativeFour)
      refine ⟨Q, qstart, qremaining.trans remaining, ?_, qshapes⟩
      rw [qfour, four]
      simp [notFour]
  | @cutThree st next fin C t f p a step single three _ ih =>
      intro inside reach
      have nextReach : N1.DownReaches st0 next :=
        Relation.ReflTransGen.tail reach ⟨C, step⟩
      obtain ⟨R, start, remaining, four, shapes⟩ :=
        ih ((downStep_remaining_subset step).trans inside) nextReach
      have nonempty : C ≠ ∅ := by rw [single]; exact Finset.singleton_ne_empty a
      obtain ⟨Q, qstart, qremaining, qfour, qshapes⟩ :=
        prepend inside reach step nonempty R start shapes
      have member : a ∈ st.remaining := N1.downMem_remaining_of_mem_cut step
        (allStates st reach).1 (by rw [single]; simp)
      have notFour : ¬ M.PieceIsFour (S \ (A \ st.remaining)) C := by
        rw [single]
        intro headFour
        have nativeFour := (singletonFour inside member).mp headFour
        exact (by decide : (3 : Nat) ≠ 4) (three.symm.trans nativeFour)
      refine ⟨Q, qstart, qremaining.trans remaining, ?_, qshapes⟩
      rw [qfour, four]
      simp [notFour]
  | @cutFour st next fin C t f p a step single nativeFour _ ih =>
      intro inside reach
      have nextReach : N1.DownReaches st0 next :=
        Relation.ReflTransGen.tail reach ⟨C, step⟩
      obtain ⟨R, start, remaining, four, shapes⟩ :=
        ih ((downStep_remaining_subset step).trans inside) nextReach
      have nonempty : C ≠ ∅ := by rw [single]; exact Finset.singleton_ne_empty a
      obtain ⟨Q, qstart, qremaining, qfour, qshapes⟩ :=
        prepend inside reach step nonempty R start shapes
      have member : a ∈ st.remaining := N1.downMem_remaining_of_mem_cut step
        (allStates st reach).1 (by rw [single]; simp)
      have headFour : M.PieceIsFour (S \ (A \ st.remaining)) C := by
        rw [single]
        exact (singletonFour inside member).mpr nativeFour
      refine ⟨Q, qstart, qremaining.trans remaining, ?_, qshapes⟩
      rw [qfour, four]
      simp [headFour]
  | @cutPair st next fin C t f p m k step pair distinct _ ih =>
      intro inside reach
      have nextReach : N1.DownReaches st0 next :=
        Relation.ReflTransGen.tail reach ⟨C, step⟩
      obtain ⟨R, start, remaining, four, shapes⟩ :=
        ih ((downStep_remaining_subset step).trans inside) nextReach
      have nonempty : C ≠ ∅ := by
        rw [pair]
        exact Finset.nonempty_iff_ne_empty.mp (Finset.insert_nonempty m {k})
      obtain ⟨Q, qstart, qremaining, qfour, qshapes⟩ :=
        prepend inside reach step nonempty R start shapes
      have notFour : ¬ M.PieceIsFour (S \ (A \ st.remaining)) C := by
        intro headFour
        have cardTwo : (C : Finset M.Atom).card = 2 :=
          (congrArg (fun B : Finset M.Atom => B.card) pair).trans (Finset.card_pair distinct)
        have cardOne : (C : Finset M.Atom).card = 1 := M.card_eq_one_of_pieceIsFour headFour
        exact (by decide : (1 : Nat) ≠ 2) (cardOne.symm.trans cardTwo)
      refine ⟨Q, qstart, qremaining.trans remaining, ?_, qshapes⟩
      rw [qfour, four]
      simp [notFour]

/-- Construct an original partial cutting from the same actual SELECT-part
counted execution, retaining its exact Four count and original piece shapes. -/
theorem p1218_selectPart_original_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : Nat}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    {A : Finset M.Atom} (part : A ∈ G) :
    let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
    let path0 : N0.LinePathWellFormed :=
      generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
    let acyclic0 : N0.ParentAcyclic :=
      generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
    let N1 := generalCutIncidence path0 acyclic0 A
    let st0 : DownState N1 := ⟨A, ∅, ∅⟩
    ∃ (fin : DownState N1) (t f p : Nat) (R : M.proposition1217Run),
      N1.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      R.start = U.state ∧ R.remaining = U.state \ A ∧
      R.fourCount = f ∧
      (∀ sa ∈ R.steps,
        M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
  let path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
  let acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  let st0 : DownState N1 := ⟨A, ∅, ∅⟩
  change ∃ (fin : DownState N1) (t f p : Nat) (R : M.proposition1217Run),
    N1.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      R.start = U.state ∧ R.remaining = U.state \ A ∧ R.fourCount = f ∧ _
  obtain ⟨fin, t, f, p, nativeRun, finished, allStates⟩ :=
    p1218_selectPart_native_countedRun hpath hacyclic hreg htop hbottom
      canonical output part
  obtain ⟨_, _, _, _, _, _, _, _, inside, _, _, _⟩ := output
  have unionLower : G.biUnion id ⊆ U.lower :=
    inside.trans (p1218_componentHull_subset U.state U.lower
      (M.proposition1218StageTwoZ U.state U.lower Y ∪ Y))
  have partLower : A ⊆ U.lower := by
    intro a member
    exact unionLower (Finset.mem_biUnion.mpr ⟨A, part, member⟩)
  have partState : A ⊆ U.state :=
    partLower.trans (proposition1217_lower_subset_state U)
  obtain ⟨R, start, remaining, four, shapes⟩ :=
    currentFreeCut_countedRun_original hpath hacyclic hreg htop hbottom hNoTwo
      U.state A partState allStates (show st0.remaining ⊆ A from fun _ h => h)
      Relation.ReflTransGen.refl nativeRun
  refine ⟨fin, t, f, p, R, nativeRun, finished, ?_, ?_, four, shapes⟩
  · simpa only [st0, Finset.sdiff_self, Finset.sdiff_empty] using start
  · have removed : (A \ fin.remaining : Finset M.Atom) = A :=
      (congrArg (fun B : Finset M.Atom => A \ B) finished).trans Finset.sdiff_empty
    exact remaining.trans (congrArg (fun B : Finset M.Atom => U.state \ B) removed)

end Boltzmann.Molecule.RawIncidence
