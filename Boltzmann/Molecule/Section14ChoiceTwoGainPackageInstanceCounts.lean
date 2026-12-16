module

public import Boltzmann.Molecule.Cutting.Prop1217
public import Boltzmann.Molecule.Cutting.Prop122
public import Boltzmann.Molecule.Cutting.SigmaCount

/-!
# Identity (12.1) along any recorded elementary cutting (node B5p)

Locked arXiv:2408.07818v3, proof of Proposition 12.2(3) (printed p. 128):

> "define `σ := #bo/fr − 3|M|` and consider its increment under cutting
> operations [...] cutting a `{2}`, `{33}`, `{3}` and `{4}` molecule increases
> the value of `σ` by 1, 1, 0 and −1."

and the count of the atoms of the non-`{3}` pieces behind (9.54), used in
Section 14.3 Point 5 / (14.30) (printed pp. 175--177).

The published identity `downIdentity_twelve_one` and its recorded form
`section14_recordedDown_sigma` are stated for executions of DOWN. A complete
cutting assembled from several blocks (Choice 2 of Section 14.3, one block per
cluster, each the replay of a DOWN run on a cut output) is not one DOWN
execution, so the identity is proved here for ANY recorded elementary run
(`proposition1217Run`) whose pieces are `{2}`, `{3}`, `{4}` or `{33A}`, step by
step from the literal shape of each recorded piece and the increment
`sigmaCount_erase`:

* `section14_sigmaCount_sdiff_of_shape`: one step;
* `section14_steps_sigma`, `section14_run_sigma`: a run,
  `sigma(remaining) + #{4} = sigma(start) + #{2} + #{33A}`;
* `section14_tally_counts`: a complete cutting,
  `#{2} + #{33A} - #{4} = - sigma(start)`;
* `section14_nonThree_card_sum_le`: the atoms of the non-`{3}` pieces number
  at most `2 (#{2} + #{33A})`.

No estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- **The increment of `σ` at one recorded step** (Proposition 12.2(3)): cutting
a `{2}`, `{3}`, `{4}` or `{33A}` piece `A` off the state `S` changes `σ` by
`+1`, `0`, `-1`, `+1`. -/
theorem section14_sigmaCount_sdiff_of_shape (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) {S A : Finset M.Atom} (subset : A ⊆ S)
    (shape : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨ M.PieceIsFour S A ∨ M.PieceIsThirtyThreeA S A) :
    M.sigmaCount (S \ A) + (if M.PieceIsFour S A then 1 else 0) =
      M.sigmaCount S + (if M.PieceIsTwo S A then 1 else 0) +
        (if M.PieceIsThirtyThreeA S A then 1 else 0) := by
  have notPairOfSingleton (n : M.Atom) (single : A = {n}) : ¬ M.PieceIsThirtyThreeA S A := by
    intro pair
    have card := M.card_eq_two_of_pieceIsThirtyThree pair.1
    rw [single, Finset.card_singleton] at card
    omega
  have singletonStep (n : M.Atom) (single : A = {n}) :
      M.sigmaCount (S \ A) = M.sigmaCount S + 3 - (M.degreeIn S n : ℤ) := by
    have member : n ∈ S := subset (single ▸ Finset.mem_singleton_self n)
    rw [single, Finset.sdiff_singleton_eq_erase]
    exact M.sigmaCount_erase path acyclic regular noTwo member
  have singletonDegree (n : M.Atom) (single : A = {n}) :
      M.pieceDegree S A n = M.degreeIn S n :=
    M.pieceDegree_eq_degreeIn path regular (single ▸ Finset.mem_singleton_self n)
  rcases shape with ⟨n, single, two⟩ | ⟨n, single, three⟩ | ⟨n, single, four⟩ | pair
  · have degree : M.degreeIn S n = 2 := (singletonDegree n single).symm.trans two.1
    have notFour : ¬ M.PieceIsFour S A := by
      rintro ⟨m, single', degree'⟩
      rw [single, Finset.singleton_inj] at single'
      subst m
      rw [singletonDegree n single] at degree'
      omega
    rw [ite_eq_right notFour, ite_eq_left ⟨n, single, two⟩, ite_eq_right (notPairOfSingleton n single),
      singletonStep n single, degree]
    push_cast
    ring
  · have degree : M.degreeIn S n = 3 := (singletonDegree n single).symm.trans three
    have notFour : ¬ M.PieceIsFour S A := by
      rintro ⟨m, single', degree'⟩
      rw [single, Finset.singleton_inj] at single'
      subst m
      rw [singletonDegree n single] at degree'
      omega
    have notTwo : ¬ M.PieceIsTwo S A := by
      rintro ⟨m, single', two⟩
      rw [single, Finset.singleton_inj] at single'
      subst m
      have degree' := two.1
      rw [singletonDegree n single] at degree'
      omega
    rw [ite_eq_right notFour, ite_eq_right notTwo, ite_eq_right (notPairOfSingleton n single), singletonStep n single, degree]
    push_cast
    ring
  · have degree : M.degreeIn S n = 4 := (singletonDegree n single).symm.trans four
    have notTwo : ¬ M.PieceIsTwo S A := by
      rintro ⟨m, single', two⟩
      rw [single, Finset.singleton_inj] at single'
      subst m
      have degree' := two.1
      rw [singletonDegree n single] at degree'
      omega
    rw [ite_eq_left ⟨n, single, four⟩, ite_eq_right notTwo, ite_eq_right (notPairOfSingleton n single),
      singletonStep n single, degree]
    push_cast
    ring
  · obtain ⟨thirtyThree, m, n, different, pairEq, twoAt⟩ := pair
    have card := M.card_eq_two_of_pieceIsThirtyThree thirtyThree
    have notTwo : ¬ M.PieceIsTwo S A := fun two => by
      have one := M.card_eq_one_of_pieceIsTwo two
      omega
    have notFour : ¬ M.PieceIsFour S A := fun four => by
      have one := M.card_eq_one_of_pieceIsFour four
      omega
    have memM : m ∈ A := by rw [pairEq]; exact Finset.mem_insert_self m _
    have memN : n ∈ A := by rw [pairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
    have degreeM : M.degreeIn S m = 3 := by
      rw [← M.pieceDegree_eq_degreeIn path regular memM]
      exact M.pieceDegree_eq_three_of_pieceIsThirtyThree thirtyThree m memM
    have degreeN : M.degreeIn (S.erase m) n = 2 := by
      rw [← M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)]
      exact twoAt.1
    have aliveM : m ∈ S := subset memM
    have aliveN : n ∈ S.erase m := Finset.mem_erase.mpr ⟨Ne.symm different, subset memN⟩
    have sdiff : S \ A = (S.erase m).erase n := by
      rw [pairEq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [ite_eq_right notFour, ite_eq_right notTwo, ite_eq_left ⟨thirtyThree, m, n, different, pairEq, twoAt⟩, sdiff,
      M.sigmaCount_erase_erase path acyclic regular noTwo aliveM aliveN degreeM degreeN]
    ring

/-- **Identity (12.1) along a list of linked steps.** Steps that start at
`start`, are linked by the cut and cut off only `{2}`, `{3}`, `{4}` or `{33A}`
pieces satisfy `sigma(remaining) + #{4} = sigma(start) + #{2} + #{33A}`. -/
theorem section14_steps_sigma (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (steps : List (Finset M.Atom × Finset M.Atom)) (start : Finset M.Atom)
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = start)
    (subset : ∀ sa ∈ steps, sa.2 ⊆ sa.1)
    (shapes : ∀ sa ∈ steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    M.sigmaCount (M.proposition1217Remaining start steps) +
        ((steps.countP fun sa => decide (M.PieceIsFour sa.1 sa.2) : ℕ) : ℤ) =
      M.sigmaCount start +
        ((steps.countP fun sa => decide (M.PieceIsTwo sa.1 sa.2) : ℕ) : ℤ) +
        ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2) : ℕ) : ℤ) := by
  induction steps generalizing start with
  | nil => simp [proposition1217Remaining]
  | cons sa rest ih =>
      obtain ⟨S, A⟩ := sa
      have hstart : S = start := head (S, A) (by simp)
      subst hstart
      have restHead : ∀ x ∈ rest.head?, x.1 = S \ A := by
        intro x hx
        cases rest with
        | nil => simp at hx
        | cons sb rest' =>
            have hxb : sb = x := Option.mem_some_iff.mp (by simpa using hx)
            rw [← hxb]
            exact (List.isChain_cons_cons.mp chain).1
      have restChain : rest.IsChain fun s t => t.1 = s.1 \ s.2 := by
        cases rest with
        | nil => exact List.IsChain.nil
        | cons sb rest' => exact (List.isChain_cons_cons.mp chain).2
      have step := section14_sigmaCount_sdiff_of_shape path acyclic regular noTwo
        (subset (S, A) (by simp)) (shapes (S, A) (by simp))
      have tailBound := ih (S \ A) restChain restHead (fun x hx => subset x (by simp [hx]))
        (fun x hx => shapes x (by simp [hx]))
      have remain : M.proposition1217Remaining S ((S, A) :: rest) =
          M.proposition1217Remaining (S \ A) rest := rfl
      rw [remain]
      simp only [List.countP_cons, decide_eq_true_eq]
      push_cast
      split_ifs at step ⊢ <;> linarith

/-- **Identity (12.1) along a recorded run** whose pieces are `{2}`, `{3}`,
`{4}` or `{33A}`. -/
theorem section14_run_sigma (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (R : M.proposition1217Run)
    (shapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    M.sigmaCount R.remaining +
        ((R.steps.countP fun sa => decide (M.PieceIsFour sa.1 sa.2) : ℕ) : ℤ) =
      M.sigmaCount R.start +
        ((R.steps.countP fun sa => decide (M.PieceIsTwo sa.1 sa.2) : ℕ) : ℤ) +
        ((R.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2) : ℕ) : ℤ) :=
  section14_steps_sigma path acyclic regular noTwo R.steps R.start R.chain R.head R.piece_subset shapes

/-- **Identity (12.1) for a complete recorded cutting.** A complete cutting
whose pieces are `{2}`, `{3}`, `{4}` or `{33A}` has
`#{2} + #{33A} - #{4} = - sigma(start)`. -/
theorem section14_tally_counts (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (T : M.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) :
    ((T.steps.countP fun sa => decide (M.PieceIsTwo sa.1 sa.2) : ℕ) : ℤ) +
        ((T.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2) : ℕ) : ℤ) -
        ((T.steps.countP fun sa => decide (M.PieceIsFour sa.1 sa.2) : ℕ) : ℤ) =
      - M.sigmaCount T.start := by
  have identity := section14_run_sigma path acyclic regular noTwo T.toproposition1217Run shapes
  have finish : T.toproposition1217Run.remaining = ∅ := T.complete
  rw [finish, M.sigmaCount_empty path] at identity
  change 0 + _ = M.sigmaCount T.start + _ + _ at identity
  linarith

/-- **The atoms of the non-`{3}` pieces.** In a list of `{2}`, `{3}` and
`{33A}` steps, the pieces that are not `{3}` carry at most
`2 (#{2} + #{33A})` atoms (one per `{2}`, two per `{33A}`). -/
theorem section14_nonThree_card_sum_le (steps : List (Finset M.Atom × Finset M.Atom))
    (shapes : ∀ sa ∈ steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2) :
    ((steps.filter fun sa => !decide (M.PieceIsThree sa.1 sa.2)).map fun sa => sa.2.card).sum ≤
      2 * ((steps.countP fun sa => decide (M.PieceIsTwo sa.1 sa.2)) +
        (steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2))) := by
  induction steps with
  | nil => simp
  | cons sa rest ih =>
      have tailBound := ih (fun x hx => shapes x (by simp [hx]))
      simp only [List.filter_cons, List.countP_cons, decide_eq_true_eq]
      by_cases three : M.PieceIsThree sa.1 sa.2
      · simp only [three, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
        split_ifs <;> omega
      · simp only [three, decide_false, Bool.not_false, ite_true, List.map_cons, List.sum_cons]
        rcases shapes sa (by simp) with two | three' | pair
        · have card := M.card_eq_one_of_pieceIsTwo two
          have notPair : ¬ M.PieceIsThirtyThreeA sa.1 sa.2 := fun pair => by
            have two' := M.card_eq_two_of_pieceIsThirtyThree pair.1
            omega
          rw [ite_eq_left two, ite_eq_right notPair]
          omega
        · exact absurd three' three
        · have card := M.card_eq_two_of_pieceIsThirtyThree pair.1
          have notTwo : ¬ M.PieceIsTwo sa.1 sa.2 := fun two => by
            have one := M.card_eq_one_of_pieceIsTwo two
            omega
          rw [ite_eq_right notTwo, ite_eq_left pair]
          omega

end Boltzmann.Molecule.RawIncidence
