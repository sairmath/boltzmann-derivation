module

public import Boltzmann.Molecule.Cutting.Prop124Run

/-!
# Proposition 12.2(4) over a chosen sequence of steps of UP

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), proof of Proposition
12.2(4), printed page 129:

> "In the subsequent cuttings, consider the first `{33A}` molecule (which
> exists due to (2)) and the two fixed ends `(e1, e2)` at it, which are
> created when cutting previous atoms `p1` and `p2` as free, and neither `p1`
> nor `p2` has deg 2 when it is cut, by the same proof in (3).  If
> `p1 != p2`, say `p1` is cut before `p2`, then there exist two free ends
> `e1'` and `e2'` in the elementary molecules `{p1}` and `{p2}` respectively
> ...  We perform the splitting by considering the dichotomy:
>
>     either  `|x_{e1'} - x_{e2'}| <= eps^(1-upsilon)`  or
>             `|x_{e1'} - x_{e2'}| >  eps^(1-upsilon)`.
>
> ...  Similarly, if `p1 = p2`, then both `e1'` and `e2'` are free ends at
> `p1`."

## What this module adds

`Boltzmann.Molecule.Cutting.Prop124Run` proves Proposition 12.2(4) over an
execution recorded by `UpRun`, which records reachability rather than a
chosen sequence of steps.  Because of that, it cannot see that "an atom is
cut only once", and it has to assume the printed dichotomy as a hypothesis
`hcase : (u1 = u2 and p1 = p2) or p1 != p2`, which is stronger than excluded
middle on `p1 = p2` because of the conjunct `u1 = u2`.

This module records an execution of UP as a LIST of steps, the way
`proposition1217Run` records a cutting: `seq124Execution` carries a starting
`UpState` and a list of `seq124Step`s, each performed on exactly the
configuration its predecessor left behind.  Over such a list:

* `seq124_remaining_strictAnti` is the strict decrease of the surviving atom
  set at every step that cuts a nonempty piece, and
  `seq124_notMem_remaining_of_precedes` says separately -- it is proved
  directly from the step relation, not from the strict decrease -- that an atom
  which has been cut never returns;
* `seq124_step_unique_of_cuts_atom` is the printed "an atom is cut only
  once": two steps of one list that cut pieces containing the same atom are
  the same step, so the configurations before them are equal.  Here this is a
  theorem, not a hypothesis;
* `seq124_stepIn_of_listStep` and `seq124_stepIn_before_of_precedes` turn a
  step of the list into the `Prop124RunStepIn` that
  `Boltzmann.Molecule.Cutting.Prop124Run` consumes;
* `seq124_cover_and_good` is the conclusion of `prop124Run_cover_and_good`
  restated over the list, with the dichotomy discharged from
  `seq124_step_unique_of_cuts_atom` together with excluded middle on
  `p1 = p2`, so it carries no `hcase` hypothesis.

## Hypotheses that are still carried over

Every other hypothesis of `prop124Run_cover_and_good` is carried over
unchanged.  Two of them are not proved anywhere:

*`hdeg`*, the printed "neither `p1` nor `p2` has deg 2 when it is cut", which
`prop124Run_pieceDegree_three_or_four` proves for an execution that has not
yet cut a pair, but which is left as a hypothesis here; and

*`hO2`*, the O-atom side condition **as Proposition 9.2(1) states it**,
printed page 77: "In the third case we require `j != 1`, and also `j != 3`
when `M` is an O-atom."  At an O-atom, no free end of the piece `{p2}` is
serial with a fixed end of it.  This is NOT Definition 9.4(3a)(iii), printed
page 83, which reads "if `n` is O-atom, then `e'` is not serial with `e1`,
and `ei` not serial with `ej`" and constrains an end `e'` at an atom of an
earlier component; that half is discharged automatically in `Prop124.lean`
by `not_serialPortsAt_of_portAtom_ne`, because `e'` sits at a different atom.
The printed proof does not verify the Proposition 9.2(1) condition, and
nothing in the execution supplies it, so it stays a hypothesis, exactly as in
`prop124Run_cover_and_good`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## An execution of UP as a list of steps -/

/-- One step of an execution of the algorithm UP: the configuration the step
is performed on, the piece it cuts off as free, the configuration it leaves
behind, and the proof that this is a legal step of Definition 12.1. -/
structure seq124Step (M : RawIncidence) where
  /-- The configuration the step is performed on: the state before the step. -/
  before : UpState M
  /-- The piece that the step cuts off as free. -/
  piece : Finset M.Atom
  /-- The configuration the step leaves behind. -/
  after : UpState M
  /-- The step is a legal step of Definition 12.1. -/
  isStep : M.UpStep before piece after

/-- The configuration that a list of steps leaves behind when it is performed
starting from the configuration `start`. -/
def seq124FinalOf (M : RawIncidence) (start : UpState M)
    (steps : List M.seq124Step) : UpState M :=
  steps.foldl (fun _ s => s.after) start

/-- Performing no step leaves the configuration alone. -/
theorem seq124_finalOf_nil (M : RawIncidence) (start : UpState M) :
    seq124FinalOf M start ([] : List M.seq124Step) = start := rfl

/-- What a nonempty list of steps leaves behind is what its tail leaves
behind, starting from the configuration its first step produces. -/
theorem seq124_finalOf_cons (M : RawIncidence) (start : UpState M)
    (s : M.seq124Step) (rest : List M.seq124Step) :
    seq124FinalOf M start (s :: rest) = seq124FinalOf M s.after rest := rfl

/-- **An execution of UP as a chosen sequence of steps.**  The steps are
recorded in the order in which they are performed: the first step is
performed on `start` itself, and each later step is performed on exactly the
configuration its predecessor left behind.  This is the list-shaped record of
a cutting, built the way `proposition1217Run` is built, and it is what the
printed proof means by "the subsequent cuttings". -/
structure seq124Execution (M : RawIncidence) where
  /-- The configuration the execution starts from. -/
  start : UpState M
  /-- The steps of the execution, in the order in which they are performed. -/
  steps : List M.seq124Step
  /-- The configuration the execution starts from is well formed. -/
  startInvariant : M.UpInvariant start
  /-- Each step is performed on exactly what its predecessor left behind. -/
  chain : steps.IsChain fun s t => t.before = s.after
  /-- The first step is performed on the configuration `start` itself. -/
  head : ∀ s ∈ steps.head?, s.before = start

/-- The configuration that an execution leaves behind: the state after the
whole list of steps. -/
def seq124Execution.finalState (E : M.seq124Execution) : UpState M :=
  seq124FinalOf M E.start E.steps

/-- The configuration on which the step at position `i` of an execution is
performed: what the first `i` steps leave behind.  This is the state before
each step, derived from the list; `seq124_stateAt_eq_before` identifies it
with the configuration that the step itself records. -/
def seq124Execution.stateAt (E : M.seq124Execution) (i : ℕ) : UpState M :=
  seq124FinalOf M E.start (E.steps.take i)

/-- **This step of the list cuts the piece `A`.** -/
def seq124Execution.CutsPiece (E : M.seq124Execution) (s : M.seq124Step)
    (A : Finset M.Atom) : Prop :=
  s ∈ E.steps ∧ s.piece = A

/-- Within a list of steps, the step `c` is performed before the step `w`. -/
def seq124PrecedesIn (c w : M.seq124Step) : List M.seq124Step → Prop
  | [] => False
  | a :: rest => (c = a ∧ w ∈ rest) ∨ seq124PrecedesIn c w rest

/-- Within an execution, the step `c` is performed before the step `w`. -/
def seq124Execution.StepPrecedes (E : M.seq124Execution)
    (c w : M.seq124Step) : Prop :=
  seq124PrecedesIn c w E.steps

/-- The order of a list is inherited by any list that extends it in front:
if `c` precedes `w` inside `rest`, then `c` precedes `w` inside `a :: rest`. -/
theorem seq124_precedesIn_cons_of_precedesIn {c w a : M.seq124Step}
    {rest : List M.seq124Step} (h : seq124PrecedesIn c w rest) :
    seq124PrecedesIn c w (a :: rest) := Or.inr h

/-- The first step of a list is performed before every step of its tail. -/
theorem seq124_precedesIn_cons_of_mem {w a : M.seq124Step}
    {rest : List M.seq124Step} (h : w ∈ rest) :
    seq124PrecedesIn a w (a :: rest) := Or.inl ⟨rfl, h⟩

/-- Two steps ordered by a list are steps of that list. -/
theorem seq124_mem_of_precedes {c w : M.seq124Step}
    {steps : List M.seq124Step} (h : seq124PrecedesIn c w steps) :
    c ∈ steps ∧ w ∈ steps := by
  induction steps with
  | nil => exact (h : False).elim
  | cons a rest ih =>
      rcases h with ⟨hc, hw⟩ | h
      · exact ⟨hc ▸ List.mem_cons_self, List.mem_cons_of_mem _ hw⟩
      · exact ⟨List.mem_cons_of_mem _ (ih h).1,
          List.mem_cons_of_mem _ (ih h).2⟩

/-- **Two steps of one list are ordered.**  Either they are the same step, or
one of them is performed before the other. -/
theorem seq124_precedes_trichotomy {steps : List M.seq124Step}
    {s t : M.seq124Step} (hs : s ∈ steps) (ht : t ∈ steps) :
    s = t ∨ seq124PrecedesIn s t steps ∨ seq124PrecedesIn t s steps := by
  induction steps with
  | nil => simp at hs
  | cons a rest ih =>
      rcases List.mem_cons.mp hs with hsa | hsr
      · rcases List.mem_cons.mp ht with hta | htr
        · exact Or.inl (hsa.trans hta.symm)
        · exact Or.inr (Or.inl (hsa ▸ seq124_precedesIn_cons_of_mem htr))
      · rcases List.mem_cons.mp ht with hta | htr
        · exact Or.inr (Or.inr (hta ▸ seq124_precedesIn_cons_of_mem hsr))
        · rcases ih hsr htr with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (seq124_precedesIn_cons_of_precedesIn h))
          · exact Or.inr (Or.inr (seq124_precedesIn_cons_of_precedesIn h))

/-! ## A list of steps is an execution in the sense of `UpRun` -/

/-- **A chained list of steps is an execution of UP.**  Reading the list from
its first configuration to the one it leaves behind gives a `UpRun`. -/
theorem seq124_upRun_of_steps {steps : List M.seq124Step} {start : UpState M}
    (hchain : steps.IsChain fun s t => t.before = s.after)
    (hhead : ∀ s ∈ steps.head?, s.before = start) :
    M.UpRun start (seq124FinalOf M start steps) := by
  induction steps generalizing start with
  | nil => exact UpRun.nil start
  | cons a rest ih =>
      obtain ⟨hlink, htail⟩ := List.isChain_cons.mp hchain
      have ha : a.before = start := hhead a (by simp)
      have hstep : M.UpStep start a.piece a.after := by
        rw [← ha]; exact a.isStep
      rw [seq124_finalOf_cons]
      exact UpRun.cons hstep (ih (start := a.after) htail hlink)

/-- **A step of a chained list splits the execution.**  The list runs from its
first configuration to the configuration a given step is performed on, and
from the configuration that step leaves behind to the end of the list. -/
theorem seq124_upRun_split {steps : List M.seq124Step} {start : UpState M}
    (hchain : steps.IsChain fun s t => t.before = s.after)
    (hhead : ∀ s ∈ steps.head?, s.before = start) {s : M.seq124Step}
    (hmem : s ∈ steps) :
    M.UpRun start s.before ∧
      M.UpRun s.after (seq124FinalOf M start steps) := by
  induction steps generalizing start with
  | nil => simp at hmem
  | cons a rest ih =>
      obtain ⟨hlink, htail⟩ := List.isChain_cons.mp hchain
      have ha : a.before = start := hhead a (by simp)
      have hstep : M.UpStep start a.piece a.after := by
        rw [← ha]; exact a.isStep
      rw [seq124_finalOf_cons]
      rcases List.mem_cons.mp hmem with hsa | hsr
      · subst hsa
        refine ⟨?_, seq124_upRun_of_steps htail hlink⟩
        rw [ha]
        exact UpRun.nil start
      · obtain ⟨h₁, h₂⟩ := ih (start := a.after) htail hlink hsr
        exact ⟨UpRun.cons hstep h₁, h₂⟩

/-- **The state before a step is what the earlier steps leave behind.** -/
theorem seq124_finalOf_take_eq_before {steps : List M.seq124Step}
    {start : UpState M}
    (hchain : steps.IsChain fun s t => t.before = s.after)
    (hhead : ∀ s ∈ steps.head?, s.before = start) {i : ℕ}
    {s : M.seq124Step} (hs : steps[i]? = some s) :
    seq124FinalOf M start (steps.take i) = s.before := by
  induction steps generalizing start i with
  | nil => simp at hs
  | cons a rest ih =>
      obtain ⟨hlink, htail⟩ := List.isChain_cons.mp hchain
      cases i with
      | zero =>
          have hsa : a = s := by simpa using hs
          rw [List.take_zero, seq124_finalOf_nil, ← hsa]
          exact (hhead a (by simp)).symm
      | succ j =>
          rw [List.take_succ_cons, seq124_finalOf_cons]
          exact ih (start := a.after) htail hlink (by simpa using hs)

/-- The state before the first step of an execution is the configuration the
execution starts from. -/
theorem seq124_stateAt_zero (E : M.seq124Execution) :
    E.stateAt 0 = E.start := rfl

/-- Once the list of steps is exhausted, the state before the next step is the
configuration the execution leaves behind. -/
theorem seq124_stateAt_length (E : M.seq124Execution) :
    E.stateAt E.steps.length = E.finalState := by
  show seq124FinalOf M E.start (E.steps.take E.steps.length) = E.finalState
  rw [List.take_length]
  rfl

/-- The state before the step at position `i` of an execution is exactly the
configuration that this step records. -/
theorem seq124_stateAt_eq_before (E : M.seq124Execution) {i : ℕ}
    {s : M.seq124Step} (hs : E.steps[i]? = some s) :
    E.stateAt i = s.before :=
  seq124_finalOf_take_eq_before E.chain E.head hs

/-! ## The bridge to `Prop124Run` -/

/-- **A step of the list is a step of the execution.**  A step of the list
that cuts the piece `A` is a `Prop124RunStepIn` of the run that the list
performs: the run factors through it. -/
theorem seq124_stepIn_of_listStep (E : M.seq124Execution) {s : M.seq124Step}
    {A : Finset M.Atom} (hcut : E.CutsPiece s A) :
    M.Prop124RunStepIn E.start E.finalState s.before A s.after := by
  obtain ⟨hmem, hA⟩ := hcut
  obtain ⟨h₁, h₂⟩ := seq124_upRun_split E.chain E.head hmem
  exact ⟨h₁, hA ▸ s.isStep, h₂⟩

/-- **From one step of the list to a later one.**  A step performed before
another step of the same list leaves a configuration from which the list runs
on to the later step. -/
theorem seq124_upRun_of_precedes {steps : List M.seq124Step}
    (hchain : steps.IsChain fun s t => t.before = s.after)
    {c w : M.seq124Step} (hprec : seq124PrecedesIn c w steps) :
    M.UpRun c.after w.before := by
  induction steps with
  | nil => exact (hprec : False).elim
  | cons a rest ih =>
      obtain ⟨hlink, htail⟩ := List.isChain_cons.mp hchain
      rcases hprec with ⟨hca, hw⟩ | h
      · subst hca
        exact (seq124_upRun_split htail hlink hw).1
      · exact ih htail h

/-- **An earlier step of the list, as a step of the run up to a later one.**
This is the shape in which `prop124Run_cover_and_good` consumes the two steps
that create the fixed ends of the `{33A}` molecule: each of them is a step of
the run that goes from the start of the execution up to the step cutting that
molecule. -/
theorem seq124_stepIn_before_of_precedes (E : M.seq124Execution)
    {c w : M.seq124Step} {A : Finset M.Atom} (hA : c.piece = A)
    (hprec : E.StepPrecedes c w) :
    M.Prop124RunStepIn E.start w.before c.before A c.after :=
  ⟨(seq124_upRun_split E.chain E.head (seq124_mem_of_precedes hprec).1).1,
    hA ▸ c.isStep, seq124_upRun_of_precedes E.chain hprec⟩

/-! ## An atom is cut only once -/

/-- The invariant of Definition 12.1 travels along an execution. -/
theorem seq124_upInvariant_of_upRun {st fin : UpState M}
    (hrun : M.UpRun st fin) : M.UpInvariant st → M.UpInvariant fin := by
  induction hrun with
  | nil _ => exact fun h => h
  | @cons _ _ _ _ hstep _ ih => exact fun h => ih (hstep.upInvariant h)

/-- Every step of an execution is performed on a well-formed configuration. -/
theorem seq124_upInvariant_before (E : M.seq124Execution) {s : M.seq124Step}
    (hs : s ∈ E.steps) : M.UpInvariant s.before :=
  seq124_upInvariant_of_upRun (seq124_upRun_split E.chain E.head hs).1
    E.startInvariant

/-- **The surviving atom set strictly decreases along the list.**  A step that
cuts a nonempty piece removes exactly the atoms of that piece, which are
surviving atoms of the configuration it is performed on, so the configuration
it leaves behind survives strictly fewer atoms.  (The two bookkeeping steps of
Definition 12.1(2) cut the empty piece and leave the surviving set alone; it
is `upMeasure` that decreases at those, by `UpStep.upMeasure_lt`.) -/
theorem seq124_remaining_strictAnti (E : M.seq124Execution)
    {s : M.seq124Step} (hs : s ∈ E.steps) (hne : s.piece.Nonempty) :
    s.after.remaining ⊂ s.before.remaining := by
  obtain ⟨a, ha⟩ := hne
  refine (Finset.ssubset_iff_of_subset s.isStep.remaining_subset).mpr
    ⟨a, ?_, ?_⟩
  · exact M.mem_remaining_of_mem_cut s.isStep (seq124_upInvariant_before E hs)
      ha
  · exact s.isStep.notMem_remaining_of_mem_cut ha

/-- **An atom that has been cut never returns.**  No atom of the piece cut by
a step survives into the configuration of any later step of the list. -/
theorem seq124_notMem_remaining_of_precedes (E : M.seq124Execution)
    {c w : M.seq124Step} (hprec : E.StepPrecedes c w) {a : M.Atom}
    (ha : a ∈ c.piece) : a ∉ w.before.remaining := fun hmem =>
  c.isStep.notMem_remaining_of_mem_cut ha
    (M.upRun_remaining_subset (seq124_upRun_of_precedes E.chain hprec) hmem)

/-- **An atom is cut only once.**  Two steps of one execution whose pieces
contain the same atom are the same step.  This is the printed reading of
"cutting previous atoms `p1` and `p2` as free" with `p1 = p2`: the two fixed
ends were created by one and the same cutting operation.  Over a list of
steps it is a theorem, whereas `prop124Run_cover_and_good` has to assume
it. -/
theorem seq124_step_unique_of_cuts_atom (E : M.seq124Execution)
    {s t : M.seq124Step} {p : M.Atom} (hs : s ∈ E.steps) (ht : t ∈ E.steps)
    (hps : p ∈ s.piece) (hpt : p ∈ t.piece) : s = t := by
  rcases seq124_precedes_trichotomy hs ht with h | h | h
  · exact h
  · exact absurd
      (M.mem_remaining_of_mem_cut t.isStep (seq124_upInvariant_before E ht)
        hpt)
      (seq124_notMem_remaining_of_precedes E h hps)
  · exact absurd
      (M.mem_remaining_of_mem_cut s.isStep (seq124_upInvariant_before E hs)
        hps)
      (seq124_notMem_remaining_of_precedes E h hpt)

/-- Two steps of one execution whose pieces contain the same atom are
performed on the same configuration. -/
theorem seq124_before_eq_of_cuts_atom (E : M.seq124Execution)
    {s t : M.seq124Step} {p : M.Atom} (hs : s ∈ E.steps) (ht : t ∈ E.steps)
    (hps : p ∈ s.piece) (hpt : p ∈ t.piece) : s.before = t.before :=
  congrArg seq124Step.before (seq124_step_unique_of_cuts_atom E hs ht hps hpt)

/-! ## Proposition 12.2(4) over a chosen sequence of steps -/

/-- **The dichotomy of the printed proof, as a theorem.**  Either the two
steps that create the two fixed ends are performed on the same configuration
and cut the same atom, or the two atoms are distinct.  This is excluded
middle on `p1 = p2` together with "an atom is cut only once". -/
theorem seq124_case_of_cut_atoms (E : M.seq124Execution)
    {c₁ c₂ : M.seq124Step} {p₁ p₂ : M.Atom} (hs₁ : c₁ ∈ E.steps)
    (hs₂ : c₂ ∈ E.steps) (hp₁ : c₁.piece = {p₁}) (hp₂ : c₂.piece = {p₂}) :
    (c₁.before = c₂.before ∧ p₁ = p₂) ∨ p₁ ≠ p₂ := by
  classical
  by_cases hp : p₁ = p₂
  · refine Or.inl ⟨?_, hp⟩
    refine seq124_before_eq_of_cuts_atom E hs₁ hs₂ (p := p₁) ?_ ?_
    · rw [hp₁]; exact Finset.mem_singleton_self p₁
    · rw [hp₂, hp]; exact Finset.mem_singleton_self p₂
  · exact Or.inr hp

/-- **Proposition 12.2(4) over a chosen sequence of steps of UP.**

> "In the subsequent cuttings, consider the first `{33A}` molecule (which
> exists due to (2)) and the two fixed ends `(e1, e2)` at it, which are
> created when cutting previous atoms `p1` and `p2` as free."

Given an execution of UP recorded as a list of steps, a step `w` of it that
cuts a `{33A}` molecule `A = {n1, n2}`, the two fixed ends `e1` and `e2` at
that molecule, and, for each of them, an earlier step of the same list which
cuts a single atom and creates it, the two sub-cases of `splitting124` cover
every splitting datum, and in each sub-case one of the two named pieces --
the single-atom piece `{p2}` in the first, the `{33A}` molecule in the second
-- is a good molecule in the literal sense of Definition 9.4.

This is `prop124Run_cover_and_good` with its hypothesis `hcase` discharged:
over a list of steps the printed dichotomy is
`seq124_case_of_cut_atoms`, a theorem.  Every other hypothesis is carried
over unchanged.  In particular `hdeg` is the printed "neither `p1` nor `p2`
has deg 2 when it is cut", and `hO2` is the O-atom side condition as
Proposition 9.2(1) states it, printed page 77, not Definition 9.4(3a)(iii);
the printed proof does not verify it and it is assumed here, exactly as in
`prop124Run_cover_and_good`. -/
theorem seq124_cover_and_good (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (d : ℕ) (E : M.seq124Execution)
    {w c₁ c₂ : M.seq124Step} {A : Finset M.Atom} {p₁ p₂ n₁ n₂ : M.Atom}
    {f₁ f₂ : M.Port} (hmono : M.MonoProperty E.start)
    (hw : E.CutsPiece w A)
    (h33A : M.PieceIsThirtyThreeA w.before.remaining A) (hne : n₁ ≠ n₂)
    (hA : A = {n₁, n₂})
    (hf₁ : M.PieceFixedEndAt w.before.remaining A n₁ f₁)
    (hf₂ : M.PieceFixedEndAt w.before.remaining A n₂ f₂)
    (hp₁ : c₁.piece = {p₁}) (hp₂ : c₂.piece = {p₂})
    (hprec₁ : E.StepPrecedes c₁ w) (hprec₂ : E.StepPrecedes c₂ w)
    (hdeg : M.pieceDegree c₂.before.remaining {p₂} p₂ = 3 ∨
      M.pieceDegree c₂.before.remaining {p₂} p₂ = 4)
    (hO₂ : M.atomKind p₂ = .O → ∀ g r : M.Port,
      M.PieceFreeEndAt c₂.before.remaining {p₂} p₂ g →
        M.PieceFixedEndAt c₂.before.remaining {p₂} p₂ r →
          ¬ M.SerialPortsAt g r)
    (hb₁ : M.portForm c₁.before.remaining f₁ ≠ .nonemptyEnd .fixed)
    (ha₁ : M.portForm c₁.after.remaining f₁ = .nonemptyEnd .fixed)
    (hb₂ : M.portForm c₂.before.remaining f₂ ≠ .nonemptyEnd .fixed)
    (ha₂ : M.portForm c₂.after.remaining f₂ = .nonemptyEnd .fixed) :
    ∃ g₁ g₂ : M.Port, M.PieceFreeEndAt c₁.before.remaining {p₁} p₁ g₁ ∧
      M.PieceFreeEndAt c₂.before.remaining {p₂} p₂ g₂ ∧
      M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge g₁) ∧
      M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge g₂) ∧
      ∀ D : M.SplittingData d, D.AgreesOnSegments →
        (p₁ ≠ p₂ →
          (∃ t : CutTree M, D.OrdersBy t ∧ M.CutPrecedes t {p₁} {p₂}) ∧
            M.Prop124RunRecordsFreeEnds D c₁.before.remaining p₁) →
        ((M.splitting124 d (M.portEdge g₁) (M.portEdge g₂)).Part (0 : Fin 2) D ∨
            (M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (1 : Fin 2) D) ∧
          ((M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (0 : Fin 2) D →
            M.IsGoodPiece c₂.before.remaining {p₂} D) ∧
          ((M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (1 : Fin 2) D →
            M.IsGoodPiece w.before.remaining A D) :=
  prop124Run_cover_and_good hpath hacyclic hreg htop hbottom h104 d
    E.startInvariant hmono (seq124_stepIn_of_listStep E hw) h33A hne hA hf₁
    hf₂ (seq124_stepIn_before_of_precedes E hp₁ hprec₁)
    (seq124_stepIn_before_of_precedes E hp₂ hprec₂)
    (seq124_case_of_cut_atoms E (seq124_mem_of_precedes hprec₁).1
      (seq124_mem_of_precedes hprec₂).1 hp₁ hp₂) hdeg hO₂ hb₁ ha₁ hb₂ ha₂

end RawIncidence

end Boltzmann.Molecule
