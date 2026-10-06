module

public import Boltzmann.Molecule.Cutting.Elementary

/-!
# Definition 12.1: the algorithm UP

Locked source: arXiv:2408.07818v3, Definition 12.1, printed page 127:

> "Define the following cutting algorithm UP.  It takes as input any (regular)
> molecule `M`, which has no top fixed end at any C-atom (we henceforth
> abbreviate it as C-top fixed ends; same for C-bottom fixed ends).  For any
> such `M`, we define the cutting sequence as follows:
>   (1) If `M` contains any deg 2 atom `n`, then cut it as free, and repeat
>       until there is no deg 2 atom left.
>   (2) Consider the set of all remaining deg 3 atoms in `M` (i.e. those deg 3
>       that have not been cut), and choose a lowest atom `n` in this set.  If
>       `M` has no deg 3 atoms, then choose a lowest atom `n` in `M`.  Let `Sn`
>       be the set of descendants of `n` (including `n`); this `n` and `Sn` will
>       be fixed until the end of (3).
>   (3) Starting from `n`, each time choose a highest remaining atom `m` in
>       `Sn`.  If `m` has deg 3, and either an ov-parent `m+` or an ov-child
>       `m−` of `m` also has deg 3, then cut `{m, m+}` or `{m, m−}` as free;
>       otherwise cut `m` as free.  Repeat until all atoms in `Sn` have been
>       cut.  Then go to (1).
> We also define the dual algorithm DOWN, by reversing the notions of
> parent/child, lowest/highest, top/bottom etc.  It applies to any molecule that
> has no C-bottom fixed end."

The algorithm is genuinely nondeterministic: "a lowest atom" and "a highest
remaining atom" are choices.  It is therefore formalized as a legal-step
relation `UpStep` on the configuration `UpState`, together with

* a strictly decreasing measure `upMeasure`, and
* a progress theorem: every configuration whose remaining set is nonempty
  admits a legal step,

from which `exists_terminal_upRun` produces an actual finite execution that cuts
the whole molecule.  Nothing here assumes the conclusion: the execution is
constructed, not postulated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-! ## Minimal elements of a finite set under a strict order -/

/-- A nonempty finite set has a minimal element for any transitive irreflexive
relation. -/
theorem exists_minimal_of_transitive_irrefl {α : Type*} [DecidableEq α]
    [Fintype α] (r : α → α → Prop)
    (htrans : ∀ a b c : α, r a b → r b c → r a c)
    (hirrefl : ∀ a : α, ¬ r a a) (s : Finset α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, ¬ r b a := by
  classical
  obtain ⟨a, ha, hmin⟩ :=
    s.exists_min_image (fun a => (Finset.univ.filter fun c => r c a).card) hs
  refine ⟨a, ha, fun b hb hrba => ?_⟩
  have hsub : (Finset.univ.filter fun c => r c b) ⊆
      Finset.univ.filter fun c => r c a := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨Finset.mem_univ c, htrans c b a hc.2 hrba⟩
  have hlt : (Finset.univ.filter fun c => r c b).card <
      (Finset.univ.filter fun c => r c a).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨b, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hrba⟩
    · intro hmem
      exact hirrefl b (Finset.mem_filter.mp hmem).2
  exact absurd (hmin b hb) (Nat.not_le_of_lt hlt)

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Lowest and highest atoms -/

/-! Definition 12.1 speaks of "a lowest atom" and "a highest remaining atom";
these are `RawIncidence.IsLowestIn` and `RawIncidence.IsHighestIn` of
Definition 3.5(2), already available in the project. -/

theorem exists_isLowestIn (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    {S : Finset M.Atom} (hS : S.Nonempty) : ∃ n, M.IsLowestIn S n := by
  classical
  obtain ⟨n, hn, hmin⟩ :=
    exists_minimal_of_transitive_irrefl (α := M.Atom) M.Precedes
      (fun a b c hab hbc => Relation.TransGen.trans hbc hab)
      (fun a h => hacyclic a h) S hS
  exact ⟨n, hn, hmin⟩

theorem exists_isHighestIn (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    {S : Finset M.Atom} (hS : S.Nonempty) : ∃ m, M.IsHighestIn S m := by
  classical
  obtain ⟨m, hm, hmax⟩ :=
    exists_minimal_of_transitive_irrefl (α := M.Atom)
      (fun a b => M.Precedes b a)
      (fun a b c hab hbc => Relation.TransGen.trans hab hbc)
      (fun a h => hacyclic a h) S hS
  exact ⟨m, hm, hmax⟩

/-! ## Definition 12.1(2): the descendant set -/

/-- The surviving descendants of an atom, including the atom itself. -/
noncomputable def descendantsIn (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : Finset M.Atom := by
  classical
  exact S.filter fun m => m = n ∨ M.Precedes m n

theorem mem_descendantsIn (M : RawIncidence) (S : Finset M.Atom)
    (n m : M.Atom) :
    m ∈ M.descendantsIn S n ↔ m ∈ S ∧ (m = n ∨ M.Precedes m n) := by
  classical
  simp [descendantsIn]

theorem descendantsIn_subset (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : M.descendantsIn S n ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem mem_descendantsIn_self (M : RawIncidence) {S : Finset M.Atom}
    {n : M.Atom} (hn : n ∈ S) : n ∈ M.descendantsIn S n :=
  (M.mem_descendantsIn S n n).mpr ⟨hn, Or.inl rfl⟩

/-! ## Definition 12.1(3): the ov-neighbour test -/

/-- Definition 12.1(3): an ov-parent or ov-child of the chosen atom that also
has degree 3 in the current state. -/
def HasDegThreeOvNeighbour (M : RawIncidence) (S : Finset M.Atom)
    (m : M.Atom) : Prop :=
  ∃ k ∈ S, k ≠ m ∧ M.degreeIn S k = 3 ∧
    (M.OvParentIn S k m ∨ M.OvParentIn S m k)

/-! ## Configurations and legal steps -/

/-- A configuration of the algorithm UP: the atoms not yet cut, together with
the descendant set currently being processed in Definition 12.1(3). -/
structure UpState (M : RawIncidence) where
  /-- The atoms that have not been cut yet. -/
  remaining : Finset M.Atom
  /-- The surviving part of the set `Sn` fixed in Definition 12.1(2); empty
  exactly when the algorithm is between phases. -/
  focus : Finset M.Atom
  /-- The atom `n` chosen in Definition 12.1(2), as a singleton, or the empty
  set between phases.  Proposition 12.2(1) states its monotonicity property in
  terms of `Sn \ {n}`, which is `focus \ anchor`. -/
  anchor : Finset M.Atom

/-- One legal step of Definition 12.1, recording the subset cut as free.  The
two `choose` constructors are the bookkeeping of Definition 12.1(2), which cuts
nothing. -/
inductive UpStep (M : RawIncidence) :
    UpState M → Finset M.Atom → UpState M → Prop
  | degTwo {st : UpState M} {n : M.Atom} :
      st.focus = ∅ → n ∈ st.remaining → M.degreeIn st.remaining n = 2 →
      UpStep M st {n} ⟨st.remaining.erase n, ∅, ∅⟩
  | chooseDegThree {st : UpState M} {n : M.Atom} :
      st.focus = ∅ →
      (∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2) →
      M.IsLowestIn
        (st.remaining.filter fun m => M.degreeIn st.remaining m = 3) n →
      UpStep M st ∅ ⟨st.remaining, M.descendantsIn st.remaining n, {n}⟩
  | chooseAny {st : UpState M} {n : M.Atom} :
      st.focus = ∅ →
      (∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2) →
      (∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 3) →
      M.IsLowestIn st.remaining n →
      UpStep M st ∅ ⟨st.remaining, M.descendantsIn st.remaining n, {n}⟩
  | cutSingle {st : UpState M} {m : M.Atom} :
      M.IsHighestIn st.focus m →
      ¬ (M.degreeIn st.remaining m = 3 ∧
          M.HasDegThreeOvNeighbour st.remaining m) →
      UpStep M st {m} ⟨st.remaining.erase m, st.focus.erase m, st.anchor⟩
  | cutPair {st : UpState M} {m k : M.Atom} :
      M.IsHighestIn st.focus m →
      M.degreeIn st.remaining m = 3 →
      k ∈ st.remaining → k ≠ m → M.degreeIn st.remaining k = 3 →
      (M.OvParentIn st.remaining k m ∨ M.OvParentIn st.remaining m k) →
      UpStep M st {m, k}
        ⟨st.remaining \ {m, k}, st.focus \ {m, k}, st.anchor⟩

/-- The one-step reachability relation of the algorithm UP. -/
def UpNext (M : RawIncidence) (st st' : UpState M) : Prop :=
  ∃ A : Finset M.Atom, M.UpStep st A st'

/-- Reachability along legal steps of UP. -/
def UpReaches (M : RawIncidence) : UpState M → UpState M → Prop :=
  Relation.ReflTransGen M.UpNext

/-! ## The termination measure -/

/-- The measure that every legal step of UP strictly decreases. -/
noncomputable def upMeasure (M : RawIncidence) (st : UpState M) : ℕ := by
  classical
  exact 2 * st.remaining.card + (if st.focus = ∅ then 1 else 0)

/-- The structural invariant of a configuration of UP: the focus is a set of
surviving atoms, and it is exactly the set of surviving descendants of the atom
chosen in Definition 12.1(2), which the anchor records. -/
structure UpInvariant (M : RawIncidence) (st : UpState M) : Prop where
  /-- Only surviving atoms are still to be processed. -/
  focus_subset : st.focus ⊆ st.remaining
  /-- Either the algorithm is between phases, or the focus is the surviving
  part of the descendant set `Sn` of Definition 12.1(2). -/
  anchor_spec : (st.anchor = ∅ ∧ st.focus = ∅) ∨
    ∃ n : M.Atom, st.anchor = {n} ∧
      st.focus = M.descendantsIn st.remaining n
  /-- Definition 12.1(2) chooses a lowest degree-3 atom when there is one, and
  otherwise a lowest atom of a molecule with no degree-2 and no degree-3 atom.
  The anchor is cut first in phase (3), so this is recorded only while it
  survives. -/
  anchor_degree : ∀ n : M.Atom, st.anchor = {n} → n ∈ st.remaining →
    M.degreeIn st.remaining n = 3 ∨
      ∀ a ∈ st.remaining, M.degreeIn st.remaining a ≠ 2 ∧
        M.degreeIn st.remaining a ≠ 3

theorem descendantsIn_erase (M : RawIncidence) (S : Finset M.Atom)
    (n m : M.Atom) :
    M.descendantsIn (S.erase m) n = (M.descendantsIn S n).erase m := by
  classical
  ext x
  simp only [mem_descendantsIn, Finset.mem_erase]
  tauto

theorem descendantsIn_sdiff (M : RawIncidence) (S T : Finset M.Atom)
    (n : M.Atom) :
    M.descendantsIn (S \ T) n = M.descendantsIn S n \ T := by
  classical
  ext x
  simp only [mem_descendantsIn, Finset.mem_sdiff]
  tauto

/-- While the anchor survives it is the highest atom of the focus, so it is the
first atom of its phase to be cut. -/
theorem eq_anchor_of_isHighestIn (M : RawIncidence) {st : UpState M}
    (hinv : M.UpInvariant st) {n m : M.Atom} (hanchor : st.anchor = {n})
    (hn : n ∈ st.remaining) (hhigh : M.IsHighestIn st.focus m) : m = n := by
  classical
  obtain ⟨n', hanchor', hfocus⟩ : ∃ n' : M.Atom, st.anchor = {n'} ∧
      st.focus = M.descendantsIn st.remaining n' := by
    rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
    · exact absurd (hfe ▸ hhigh.1) (Finset.notMem_empty m)
    · exact h
  have hnn : n' = n := by
    have := hanchor'.symm.trans hanchor
    exact Finset.singleton_injective this
  subst hnn
  have hnfocus : n' ∈ st.focus := by
    rw [hfocus]; exact M.mem_descendantsIn_self hn
  have hmfocus : m ∈ M.descendantsIn st.remaining n' := by
    rw [← hfocus]; exact hhigh.1
  rcases ((M.mem_descendantsIn st.remaining n' m).mp hmfocus).2 with hEq | hprec
  · exact hEq
  · exact absurd hprec (hhigh.2 n' hnfocus)

/-- Legal steps preserve the structural invariant. -/
theorem UpStep.upInvariant {st : UpState M} {A : Finset M.Atom}
    {st' : UpState M} (hstep : M.UpStep st A st') (hinv : M.UpInvariant st) :
    M.UpInvariant st' := by
  classical
  have hanchorCut : ∀ {m : M.Atom} {R : Finset M.Atom},
      M.IsHighestIn st.focus m → R ⊆ st.remaining → m ∉ R →
      ∀ n : M.Atom, st.anchor = {n} → n ∈ R →
        M.degreeIn R n = 3 ∨
          ∀ a ∈ R, M.degreeIn R a ≠ 2 ∧ M.degreeIn R a ≠ 3 := by
    intro m R hhigh hsub hm n hanchor hn
    exact absurd (M.eq_anchor_of_isHighestIn hinv hanchor (hsub hn) hhigh ▸ hn)
      hm
  cases hstep with
  | degTwo _ _ _ =>
      exact ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
        fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  | @chooseDegThree n _ _ hlow =>
      refine ⟨M.descendantsIn_subset _ _, Or.inr ⟨n, rfl, rfl⟩, ?_⟩
      intro n' hanchor _
      have : n' = n := (Finset.singleton_injective hanchor.symm)
      subst this
      exact Or.inl (Finset.mem_filter.mp hlow.1).2
  | @chooseAny n _ hdeg2 hdeg3 hlow =>
      refine ⟨M.descendantsIn_subset _ _, Or.inr ⟨n, rfl, rfl⟩, ?_⟩
      intro n' _ _
      exact Or.inr fun a ha => ⟨hdeg2 a ha, hdeg3 a ha⟩
  | @cutSingle m hhigh _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1,
            hinv.focus_subset (Finset.mem_of_mem_erase hx)⟩
      · rcases hinv.anchor_spec with ⟨hanchor, hfocus⟩ | ⟨n, hanchor, hfocus⟩
        · exact Or.inl ⟨hanchor, by simp [hfocus]⟩
        · exact Or.inr ⟨n, hanchor, by
            simp only [hfocus]
            exact (M.descendantsIn_erase st.remaining n m).symm ▸ rfl⟩
      · exact hanchorCut hhigh (Finset.erase_subset m st.remaining)
          (fun hm => (Finset.mem_erase.mp hm).1 rfl)
  | @cutPair m k hhigh _ _ _ _ _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hinv.focus_subset hx.1, hx.2⟩
      · rcases hinv.anchor_spec with ⟨hanchor, hfocus⟩ | ⟨n, hanchor, hfocus⟩
        · exact Or.inl ⟨hanchor, by simp [hfocus]⟩
        · exact Or.inr ⟨n, hanchor, by
            simp only [hfocus]
            exact (M.descendantsIn_sdiff st.remaining {m, k} n).symm ▸ rfl⟩
      · exact hanchorCut hhigh Finset.sdiff_subset
          (fun hm => (Finset.mem_sdiff.mp hm).2 (by simp))

/-- Every legal step of UP strictly decreases the measure. -/
theorem UpStep.upMeasure_lt {st : UpState M} {A : Finset M.Atom}
    {st' : UpState M} (hstep : M.UpStep st A st')
    (hsub : st.focus ⊆ st.remaining) :
    M.upMeasure st' < M.upMeasure st := by
  classical
  cases hstep with
  | @degTwo n hfocus hn _ =>
      have hcard : (st.remaining.erase n).card + 1 = st.remaining.card :=
        Finset.card_erase_add_one hn
      simp only [upMeasure, ite_eq_left hfocus]
      split <;> omega
  | @chooseDegThree n hfocus _ hlow =>
      have hn : n ∈ st.remaining := Finset.mem_of_mem_filter n hlow.1
      have hne : ¬ M.descendantsIn st.remaining n = ∅ := by
        intro hEq
        have hmem := M.mem_descendantsIn_self hn
        rw [hEq] at hmem
        exact Finset.notMem_empty n hmem
      simp only [upMeasure, ite_eq_right hne, ite_eq_left hfocus]
      omega
  | @chooseAny n hfocus _ _ hlow =>
      have hne : ¬ M.descendantsIn st.remaining n = ∅ := by
        intro hEq
        have hmem := M.mem_descendantsIn_self hlow.1
        rw [hEq] at hmem
        exact Finset.notMem_empty n hmem
      simp only [upMeasure, ite_eq_right hne, ite_eq_left hfocus]
      omega
  | @cutSingle m hhigh _ =>
      have hm : m ∈ st.remaining := hsub hhigh.1
      have hcard : (st.remaining.erase m).card + 1 = st.remaining.card :=
        Finset.card_erase_add_one hm
      have hfocus : ¬ st.focus = ∅ := by
        intro hEq
        have := hhigh.1
        rw [hEq] at this
        exact Finset.notMem_empty m this
      simp only [upMeasure, ite_eq_right hfocus]
      split <;> omega
  | @cutPair m k hhigh _ _ _ _ _ =>
      have hm : m ∈ st.remaining := hsub hhigh.1
      have hlt : (st.remaining \ {m, k}).card < st.remaining.card := by
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨m, hm, ?_⟩
        intro hmem
        exact (Finset.mem_sdiff.mp hmem).2 (by simp)
      have hfocus : ¬ st.focus = ∅ := by
        intro hEq
        have := hhigh.1
        rw [hEq] at this
        exact Finset.notMem_empty m this
      simp only [upMeasure, ite_eq_right hfocus]
      split <;> omega

/-! ## Progress -/

/-- Every configuration with atoms left admits a legal step: the algorithm
never gets stuck. -/
theorem exists_upStep (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    (st : UpState M) (hne : st.remaining.Nonempty) :
    ∃ (A : Finset M.Atom) (st' : UpState M), M.UpStep st A st' := by
  classical
  by_cases hfocus : st.focus = ∅
  · by_cases hdeg2 : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2
    · by_cases hdeg3 :
          (st.remaining.filter fun m => M.degreeIn st.remaining m = 3).Nonempty
      · obtain ⟨n, hlow⟩ := M.exists_isLowestIn hacyclic hdeg3
        exact ⟨∅, _, UpStep.chooseDegThree hfocus hdeg2 hlow⟩
      · obtain ⟨n, hlow⟩ := M.exists_isLowestIn hacyclic hne
        have hdeg3' : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 3 := by
          intro m hm hEq
          exact hdeg3 ⟨m, Finset.mem_filter.mpr ⟨hm, hEq⟩⟩
        exact ⟨∅, _, UpStep.chooseAny hfocus hdeg2 hdeg3' hlow⟩
    · have hexists : ∃ n ∈ st.remaining, M.degreeIn st.remaining n = 2 := by
        by_contra hcon
        exact hdeg2 fun m hm hEq => hcon ⟨m, hm, hEq⟩
      obtain ⟨n, hn, hdeg⟩ := hexists
      exact ⟨{n}, _, UpStep.degTwo hfocus hn hdeg⟩
  · have hfocusNe : st.focus.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfocus
    obtain ⟨m, hhigh⟩ := M.exists_isHighestIn hacyclic hfocusNe
    by_cases hpair : M.degreeIn st.remaining m = 3 ∧
        M.HasDegThreeOvNeighbour st.remaining m
    · obtain ⟨hdeg, k, hk, hkm, hkdeg, hov⟩ := hpair
      exact ⟨{m, k}, _, UpStep.cutPair hhigh hdeg hk hkm hkdeg hov⟩
    · exact ⟨{m}, _, UpStep.cutSingle hhigh hpair⟩

/-! ## Termination -/

/-- **Definition 12.1 terminates.**  From any configuration whose focus is a
surviving set, a legal execution of UP reaches a configuration with no atom
left, that is, the whole molecule has been cut. -/
theorem exists_terminal_upRun (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    (st : UpState M) (hinv : M.UpInvariant st) :
    ∃ fin : UpState M, M.UpReaches st fin ∧ fin.remaining = ∅ := by
  classical
  generalize hmeasure : M.upMeasure st = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hempty : st.remaining = ∅
      · exact ⟨st, Relation.ReflTransGen.refl, hempty⟩
      · have hne : st.remaining.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨A, st', hstep⟩ := M.exists_upStep hacyclic st hne
        have hlt : M.upMeasure st' < fuel := by
          rw [← hmeasure]
          exact hstep.upMeasure_lt hinv.focus_subset
        obtain ⟨fin, hreach, hfin⟩ :=
          ih (M.upMeasure st') hlt st' (hstep.upInvariant hinv) rfl
        exact ⟨fin, Relation.ReflTransGen.head ⟨A, hstep⟩ hreach, hfin⟩

/-- The initial configuration of UP on a whole molecule. -/
def initialUpState (M : RawIncidence) : UpState M :=
  ⟨Finset.univ, ∅, ∅⟩

/-- **Definition 12.1 applied to the whole molecule.**  UP has a legal
execution that cuts every atom. -/
theorem exists_terminal_upRun_initial (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) :
    ∃ fin : UpState M, M.UpReaches (M.initialUpState) fin ∧
      fin.remaining = ∅ :=
  M.exists_terminal_upRun hacyclic _
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

end RawIncidence

end Boltzmann.Molecule
