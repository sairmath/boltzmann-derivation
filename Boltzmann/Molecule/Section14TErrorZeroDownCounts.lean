module

public import Boltzmann.Molecule.Cutting.Prop133DownCountedReplay

/-!
# Identity (12.1) on a recorded DOWN run (shared by nodes B5 and B6b)

Locked arXiv:2408.07818v3, Proposition 12.2 and identity (12.1) (printed
p. 127): for a complete execution of DOWN, the number of `{4}` molecules minus
the numbers of `{2}` and `{33}` molecules is the initial value of the counting
functional `sigma`.

The published identity `downIdentity_twelve_one` is stated for the COUNTED
execution `DownCountedRun`, and its elementary replay
`p133_downCountedRun_elementary_replay` transfers only the `{4}` and `{33A}`
counters to the recorded steps. Here the identity is proved directly on the
RECORDED execution `proposition133DownRecordedRun`, step by step, from the
literal piece shape of each recorded step (`d122a_downStep_pieceShape`) and
the step balance `downSigmaCount_step`:

* `section14_recordedDown_remaining`: the final DOWN state's remaining atoms
  are the remaining atoms of the recorded steps;
* `section14_recordedDown_sigma`: `sigma(fin) + #{4} = sigma(st) + #{2} + #{33A}`
  over the recorded steps;
* `section14_complete_recordedDown_counts`: for a complete recorded run from
  the initial state, `#{2} + #{33A} - #{4} = - sigma(univ)`.

For the Point 4 regularized molecule of a single-root input,
`sigma(univ) = - rho` (`section14RegularizedData_sigmaCount`), so a complete
recorded run without `{4}` has `#{2} + #{33A} = rho`; in particular, for
`rho = 1`, exactly one `{2}` or `{33A}` piece. No estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- The remaining atoms of the final recorded DOWN state are those left by the
recorded steps. -/
theorem section14_recordedDown_remaining {st fin : DownState M}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin) :
    fin.remaining = M.proposition1217Remaining st.remaining steps := by
  have remaining {st next : DownState M} {B : Finset M.Atom} (step : M.DownStep st B next) :
      next.remaining = st.remaining \ B := by
    cases step <;> ext a <;>
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.notMem_empty, not_false_eq_true, and_true] <;> tauto
  induction run with
  | nil _ => rfl
  | bookkeeping step empty _ ih => rw [ih, remaining step, empty, Finset.sdiff_empty]
  | cut step _ _ ih => rw [ih, remaining step]; rfl

private theorem two_degree (path : M.LinePathWellFormed) (regular : M.IsRegular)
    {S A : Finset M.Atom} (two : M.PieceIsTwo S A) : ∃ n, A = {n} ∧ M.degreeIn S n = 2 := by
  obtain ⟨n, rfl, at2⟩ := two
  exact ⟨n, rfl, (M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)).symm.trans at2.1⟩

private theorem three_degree (path : M.LinePathWellFormed) (regular : M.IsRegular)
    {S A : Finset M.Atom} (three : M.PieceIsThree S A) : ∃ n, A = {n} ∧ M.degreeIn S n = 3 := by
  obtain ⟨n, rfl, degree⟩ := three
  exact ⟨n, rfl, (M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)).symm.trans degree⟩

private theorem four_degree (path : M.LinePathWellFormed) (regular : M.IsRegular)
    {S A : Finset M.Atom} (four : M.PieceIsFour S A) : ∃ n, A = {n} ∧ M.degreeIn S n = 4 := by
  obtain ⟨n, rfl, degree⟩ := four
  exact ⟨n, rfl, (M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)).symm.trans degree⟩

private theorem singleton_degree_unique {n m : M.Atom}
    (same : ({n} : Finset M.Atom) = {m}) : n = m :=
  Finset.singleton_inj.mp same

/-- **The step balance of one recorded DOWN cut.** The counting functional
changes by `+1` at a `{2}` or `{33A}` piece, by `-1` at a `{4}` piece and not
at all at a `{3}` piece. -/
private theorem cut_sigma (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {st next : DownState M} {B : Finset M.Atom} (step : M.DownStep st B next)
    (inv : M.DownInvariant st) (mono : M.MonoDownProperty st) (nonempty : B.Nonempty) :
    M.sigmaCount next.remaining + (if M.PieceIsFour st.remaining B then 1 else 0) =
      M.sigmaCount st.remaining + (if M.PieceIsTwo st.remaining B then 1 else 0) +
        (if M.PieceIsThirtyThreeA st.remaining B then 1 else 0) := by
  have shape := M.d122a_downStep_pieceShape path acyclic regular top bottom noTwo step inv mono nonempty
  have sigma := M.downSigmaCount_step path acyclic regular noTwo step inv
  have notPairOfSingleton (n : M.Atom) (single : B = {n}) : ¬ M.PieceIsThirtyThreeA st.remaining B := by
    intro pair
    have card := M.card_eq_two_of_pieceIsThirtyThree pair.1
    rw [single, Finset.card_singleton] at card
    omega
  have singletonStep (n : M.Atom) (single : B = {n}) :
      M.sigmaCount next.remaining = M.sigmaCount st.remaining + 3 - (M.degreeIn st.remaining n : ℤ) := by
    rcases sigma with ⟨empty, _⟩ | ⟨n', single', _, value⟩ | ⟨m, k, pair, different, _⟩
    · rw [empty] at single
      exact False.elim (Finset.singleton_ne_empty n single.symm)
    · rw [singleton_degree_unique (single'.symm.trans single)] at value
      exact value
    · have card := congrArg Finset.card (pair.symm.trans single)
      rw [Finset.card_pair different, Finset.card_singleton] at card
      omega
  rcases shape with two | three | four | pair
  · obtain ⟨n, single, degree⟩ := two_degree path regular two
    have notFour : ¬ M.PieceIsFour st.remaining B := fun four => by
      obtain ⟨m, single', degree'⟩ := four_degree path regular four
      rw [singleton_degree_unique (single.symm.trans single')] at degree
      omega
    rw [ite_eq_right notFour, ite_eq_left two, ite_eq_right (notPairOfSingleton n single), singletonStep n single, degree]
    ring
  · obtain ⟨n, single, degree⟩ := three_degree path regular three
    have notFour : ¬ M.PieceIsFour st.remaining B := fun four => by
      obtain ⟨m, single', degree'⟩ := four_degree path regular four
      rw [singleton_degree_unique (single.symm.trans single')] at degree
      omega
    have notTwo : ¬ M.PieceIsTwo st.remaining B := fun two => by
      obtain ⟨m, single', degree'⟩ := two_degree path regular two
      rw [singleton_degree_unique (single.symm.trans single')] at degree
      omega
    rw [ite_eq_right notFour, ite_eq_right notTwo, ite_eq_right (notPairOfSingleton n single), singletonStep n single, degree]
    ring
  · obtain ⟨n, single, degree⟩ := four_degree path regular four
    have notTwo : ¬ M.PieceIsTwo st.remaining B := fun two => by
      obtain ⟨m, single', degree'⟩ := two_degree path regular two
      rw [singleton_degree_unique (single.symm.trans single')] at degree
      omega
    rw [ite_eq_left four, ite_eq_right notTwo, ite_eq_right (notPairOfSingleton n single), singletonStep n single, degree]
    ring
  · have card := M.card_eq_two_of_pieceIsThirtyThree pair.1
    have notTwo : ¬ M.PieceIsTwo st.remaining B := fun two => by
      have one := M.card_eq_one_of_pieceIsTwo two
      omega
    have notFour : ¬ M.PieceIsFour st.remaining B := fun four => by
      have one := M.card_eq_one_of_pieceIsFour four
      omega
    have pairStep : M.sigmaCount next.remaining = M.sigmaCount st.remaining + 1 := by
      rcases sigma with ⟨empty, _⟩ | ⟨n', single', _, _⟩ | ⟨m, k, _, _, value⟩
      · rw [empty, Finset.card_empty] at card
        omega
      · rw [single', Finset.card_singleton] at card
        omega
      · exact value
    rw [ite_eq_right notFour, ite_eq_right notTwo, ite_eq_left pair, pairStep]
    ring

/-- **Identity (12.1) along a recorded DOWN run.** Over the recorded steps,
`sigma(fin) + #{4} = sigma(st) + #{2} + #{33A}`. -/
theorem section14_recordedDown_sigma (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {st fin : DownState M} {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin) :
    M.DownInvariant st → M.MonoDownProperty st →
      M.sigmaCount fin.remaining +
          ((steps.countP fun sa => decide (M.PieceIsFour sa.1 sa.2) : ℕ) : ℤ) =
        M.sigmaCount st.remaining +
          ((steps.countP fun sa => decide (M.PieceIsTwo sa.1 sa.2) : ℕ) : ℤ) +
          ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2) : ℕ) : ℤ) := by
  induction run with
  | nil st =>
      intro _ _
      simp
  | @bookkeeping st next fin B steps step empty tail ih =>
      intro inv mono
      have rest := ih (step.downInvariant inv) (M.monoDownProperty_step path acyclic regular top bottom step inv mono)
      have same : M.sigmaCount next.remaining = M.sigmaCount st.remaining := by
        rcases M.downSigmaCount_step path acyclic regular noTwo step inv with
          ⟨_, value⟩ | ⟨n, single, _, _⟩ | ⟨m, k, pair, different, _⟩
        · exact value
        · rw [empty] at single
          exact False.elim (Finset.singleton_ne_empty n single.symm)
        · rw [empty] at pair
          have card := congrArg Finset.card pair
          rw [Finset.card_empty, Finset.card_pair different] at card
          omega
      rw [same] at rest
      exact rest
  | @cut st next fin B steps step nonempty tail ih =>
      intro inv mono
      have rest := ih (step.downInvariant inv) (M.monoDownProperty_step path acyclic regular top bottom step inv mono)
      have balance := cut_sigma path acyclic regular noTwo top bottom step inv mono nonempty
      simp only [List.countP_cons, decide_eq_true_eq]
      push_cast
      split_ifs at balance ⊢ <;> linarith

/-- **Identity (12.1) for a complete recorded DOWN run.** A recorded run from
the initial state that leaves nothing has `#{2} + #{33A} - #{4} = - sigma(univ)`. -/
theorem section14_complete_recordedDown_counts (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {fin : DownState M} {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun M.initialDownState steps fin)
    (mono : M.MonoDownProperty M.initialDownState)
    (complete : M.proposition1217Remaining Finset.univ steps = ∅) :
    ((steps.countP fun sa => decide (M.PieceIsTwo sa.1 sa.2) : ℕ) : ℤ) +
        ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2) : ℕ) : ℤ) -
        ((steps.countP fun sa => decide (M.PieceIsFour sa.1 sa.2) : ℕ) : ℤ) =
      - M.sigmaCount Finset.univ := by
  have invariant : M.DownInvariant M.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have identity := section14_recordedDown_sigma path acyclic regular noTwo top bottom run invariant mono
  have finish : fin.remaining = ∅ := (section14_recordedDown_remaining run).trans complete
  rw [finish, M.sigmaCount_empty path] at identity
  change 0 + _ = M.sigmaCount Finset.univ + _ + _ at identity
  linarith

end Boltzmann.Molecule.RawIncidence
