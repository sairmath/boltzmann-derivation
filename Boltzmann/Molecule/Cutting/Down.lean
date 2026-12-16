module

public import Boltzmann.Molecule.Cutting.Up

/-!
# Definition 12.1: the dual algorithm DOWN

Locked source: arXiv:2408.07818v3, Definition 12.1, printed page 127:

> "Definition 12.1 (The algorithm UP). Define the following cutting algorithm
> UP. It takes as input any (regular) molecule M, which has no top fixed end
> at any C-atom (we henceforth abbreviate it as C-top fixed ends; same for
> C-bottom fixed ends). For any such M, we define the cutting sequence as
> follows:
>     (1) If M contains any deg 2 atom n, then cut it as free, and repeat
>         until there is no deg 2 atom left.
>     (2) Consider the set of all remaining deg 3 atoms in M (i.e. those deg 3
>         that have not been cut), and choose a lowest atom n in this set. If
>         M has no deg 3 atoms, then choose a lowest atom n in M. Let Sn be
>         the set of descendants of n (including n); this n and Sn will be
>         fixed until the end of (3).
>     (3) Starting from n, each time choose a highest remaining atom m in Sn.
>         If m has deg 3, and either an ov-parent m+ or an ov-child m− of m
>         also has deg 3, then cut {m, m+} or {m, m−} as free; otherwise cut m
>         as free. Repeat until all atoms in Sn have been cut. Then go to (1).
>    We also define the dual algorithm DOWN, by reversing the notions of
> parent/child, lowest/highest, top/bottom etc. It applies to any molecule
> that has no C-bottom fixed end."

This module carries out that dualisation literally, mirroring
`Boltzmann.Molecule.Cutting.Up` step for step:

* `descendantsIn` becomes `ancestorsIn`, obtained by reversing `Precedes`;
* "choose a lowest atom `n`" in Definition 12.1(2) becomes "choose a highest
  atom `n`", that is, `IsHighestIn` where UP used `IsLowestIn`;
* "choose a highest remaining atom `m` in `Sn`" in Definition 12.1(3) becomes
  "choose a lowest remaining atom `m` in `Sn`", that is, `IsLowestIn` where UP
  used `IsHighestIn`;
* the input condition "no C-top fixed end" becomes `NoCBottomFixedEnd`.

Definition 12.1(1) and the ov-neighbour test of Definition 12.1(3) are
self-dual: cutting a deg 2 atom as free does not mention the order at all, and
"either an ov-parent `m+` or an ov-child `m−` of `m` also has deg 3" is
symmetric under reversing parent and child, so `HasDegThreeOvNeighbour` is
reused unchanged.

Like UP, the algorithm is genuinely nondeterministic: "a highest atom" and "a
lowest remaining atom" are choices. It is therefore formalized as a legal-step
relation `DownStep` on the configuration `DownState`, together with

* a strictly decreasing measure `downMeasure`, and
* a progress theorem: every configuration whose remaining set is nonempty
  admits a legal step,

from which `exists_terminal_downRun` produces an actual finite execution that
cuts the whole molecule. Nothing here assumes the conclusion: the execution is
constructed, not postulated.

The dual of Proposition 12.2 is deliberately not attempted here; this module
contains the algorithm DOWN and its termination only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The input condition of DOWN -/

/-- The hypothesis of Definition 12.1 on the input molecule of DOWN: "It
applies to any molecule that has no C-bottom fixed end."  This is the dual of
`NoCTopFixedEnd`, with `Side.bottom` in place of `Side.top`. -/
def NoCBottomFixedEnd (M : RawIncidence) : Prop :=
  ∀ p : M.Port, M.atomKind (M.portAtom p) = .C → M.portSide p = .bottom →
    M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed

/-! ## Definition 12.1(2) dualised: the ancestor set -/

/-- The surviving ancestors of an atom, including the atom itself.  This is
`descendantsIn` with the parent order reversed, which is what "reversing the
notions of parent/child" asks for in Definition 12.1. -/
noncomputable def ancestorsIn (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : Finset M.Atom := by
  classical
  exact S.filter fun m => m = n ∨ M.Precedes n m

/-- Membership in the surviving ancestor set. -/
theorem mem_ancestorsIn (M : RawIncidence) (S : Finset M.Atom)
    (n m : M.Atom) :
    m ∈ M.ancestorsIn S n ↔ m ∈ S ∧ (m = n ∨ M.Precedes n m) := by
  classical
  simp [ancestorsIn]

/-- The surviving ancestor set consists of surviving atoms. -/
theorem ancestorsIn_subset (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : M.ancestorsIn S n ⊆ S := by
  classical
  exact Finset.filter_subset _ _

/-- A surviving atom is one of its own surviving ancestors. -/
theorem mem_ancestorsIn_self (M : RawIncidence) {S : Finset M.Atom}
    {n : M.Atom} (hn : n ∈ S) : n ∈ M.ancestorsIn S n :=
  (M.mem_ancestorsIn S n n).mpr ⟨hn, Or.inl rfl⟩

/-- Cutting one atom removes it from the surviving ancestor set. -/
theorem ancestorsIn_erase (M : RawIncidence) (S : Finset M.Atom)
    (n m : M.Atom) :
    M.ancestorsIn (S.erase m) n = (M.ancestorsIn S n).erase m := by
  classical
  ext x
  simp only [mem_ancestorsIn, Finset.mem_erase]
  tauto

/-- Cutting a pair removes it from the surviving ancestor set. -/
theorem ancestorsIn_sdiff (M : RawIncidence) (S T : Finset M.Atom)
    (n : M.Atom) :
    M.ancestorsIn (S \ T) n = M.ancestorsIn S n \ T := by
  classical
  ext x
  simp only [mem_ancestorsIn, Finset.mem_sdiff]
  tauto

/-! ## Configurations and legal steps -/

/-- A configuration of the algorithm DOWN.  Definition 12.1 says DOWN is
obtained from UP by reversing parent/child, lowest/highest and top/bottom; the
configuration record itself is unaffected by that reversal, so it is literally
the record `UpState`: the atoms not yet cut, the surviving part of the set
`Sn` currently being processed, and the anchor `n` that fixed it. -/
abbrev DownState (M : RawIncidence) := UpState M

/-- One legal step of the dual algorithm DOWN, recording the subset cut as
free.  Compared with `UpStep`: Definition 12.1(2) chooses a *highest* atom,
Definition 12.1(3) chooses a *lowest* remaining atom of `Sn`, and `Sn` is the
set of *ancestors* of `n` including `n`.  The two `choose` constructors are the
bookkeeping of Definition 12.1(2), which cuts nothing. -/
inductive DownStep (M : RawIncidence) :
    DownState M → Finset M.Atom → DownState M → Prop
  | degTwo {st : DownState M} {n : M.Atom} :
      st.focus = ∅ → n ∈ st.remaining → M.degreeIn st.remaining n = 2 →
      DownStep M st {n} ⟨st.remaining.erase n, ∅, ∅⟩
  | chooseDegThree {st : DownState M} {n : M.Atom} :
      st.focus = ∅ →
      (∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2) →
      M.IsHighestIn
        (st.remaining.filter fun m => M.degreeIn st.remaining m = 3) n →
      DownStep M st ∅ ⟨st.remaining, M.ancestorsIn st.remaining n, {n}⟩
  | chooseAny {st : DownState M} {n : M.Atom} :
      st.focus = ∅ →
      (∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2) →
      (∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 3) →
      M.IsHighestIn st.remaining n →
      DownStep M st ∅ ⟨st.remaining, M.ancestorsIn st.remaining n, {n}⟩
  | cutSingle {st : DownState M} {m : M.Atom} :
      M.IsLowestIn st.focus m →
      ¬ (M.degreeIn st.remaining m = 3 ∧
          M.HasDegThreeOvNeighbour st.remaining m) →
      DownStep M st {m} ⟨st.remaining.erase m, st.focus.erase m, st.anchor⟩
  | cutPair {st : DownState M} {m k : M.Atom} :
      M.IsLowestIn st.focus m →
      M.degreeIn st.remaining m = 3 →
      k ∈ st.remaining → k ≠ m → M.degreeIn st.remaining k = 3 →
      (M.OvParentIn st.remaining k m ∨ M.OvParentIn st.remaining m k) →
      DownStep M st {m, k}
        ⟨st.remaining \ {m, k}, st.focus \ {m, k}, st.anchor⟩

/-- The one-step reachability relation of the algorithm DOWN. -/
def DownNext (M : RawIncidence) (st st' : DownState M) : Prop :=
  ∃ A : Finset M.Atom, M.DownStep st A st'

/-- Reachability along legal steps of DOWN. -/
def DownReaches (M : RawIncidence) : DownState M → DownState M → Prop :=
  Relation.ReflTransGen M.DownNext

/-! ## The termination measure -/

/-- The measure that every legal step of DOWN strictly decreases. -/
noncomputable def downMeasure (M : RawIncidence) (st : DownState M) : ℕ := by
  classical
  exact 2 * st.remaining.card + (if st.focus = ∅ then 1 else 0)

/-- The structural invariant of a configuration of DOWN: the focus is a set of
surviving atoms, and it is exactly the set of surviving ancestors of the atom
chosen in Definition 12.1(2), which the anchor records. -/
structure DownInvariant (M : RawIncidence) (st : DownState M) : Prop where
  /-- Only surviving atoms are still to be processed. -/
  focus_subset : st.focus ⊆ st.remaining
  /-- Either the algorithm is between phases, or the focus is the surviving
  part of the dual set `Sn` of Definition 12.1(2), the ancestors of `n`. -/
  anchor_spec : (st.anchor = ∅ ∧ st.focus = ∅) ∨
    ∃ n : M.Atom, st.anchor = {n} ∧
      st.focus = M.ancestorsIn st.remaining n
  /-- Definition 12.1(2), dualised, chooses a highest degree-3 atom when there
  is one, and otherwise a highest atom of a molecule with no degree-2 and no
  degree-3 atom.  The anchor is cut first in phase (3), so this is recorded
  only while it survives. -/
  anchor_degree : ∀ n : M.Atom, st.anchor = {n} → n ∈ st.remaining →
    M.degreeIn st.remaining n = 3 ∨
      ∀ a ∈ st.remaining, M.degreeIn st.remaining a ≠ 2 ∧
        M.degreeIn st.remaining a ≠ 3

/-- While the anchor survives it is the lowest atom of the focus, so it is the
first atom of its phase to be cut.  This is the dual of
`eq_anchor_of_isHighestIn`. -/
theorem eq_anchor_of_isLowestIn (M : RawIncidence) {st : DownState M}
    (hinv : M.DownInvariant st) {n m : M.Atom} (hanchor : st.anchor = {n})
    (hn : n ∈ st.remaining) (hlow : M.IsLowestIn st.focus m) : m = n := by
  classical
  obtain ⟨n', hanchor', hfocus⟩ : ∃ n' : M.Atom, st.anchor = {n'} ∧
      st.focus = M.ancestorsIn st.remaining n' := by
    rcases hinv.anchor_spec with ⟨_, hfe⟩ | h
    · exact absurd (hfe ▸ hlow.1) (Finset.notMem_empty m)
    · exact h
  have hnn : n' = n := by
    have := hanchor'.symm.trans hanchor
    exact Finset.singleton_injective this
  subst hnn
  have hnfocus : n' ∈ st.focus := by
    rw [hfocus]; exact M.mem_ancestorsIn_self hn
  have hmfocus : m ∈ M.ancestorsIn st.remaining n' := by
    rw [← hfocus]; exact hlow.1
  rcases ((M.mem_ancestorsIn st.remaining n' m).mp hmfocus).2 with hEq | hprec
  · exact hEq
  · exact absurd hprec (hlow.2 n' hnfocus)

/-- Legal steps of DOWN preserve the structural invariant. -/
theorem DownStep.downInvariant {st : DownState M} {A : Finset M.Atom}
    {st' : DownState M} (hstep : M.DownStep st A st')
    (hinv : M.DownInvariant st) : M.DownInvariant st' := by
  classical
  have hanchorCut : ∀ {m : M.Atom} {R : Finset M.Atom},
      M.IsLowestIn st.focus m → R ⊆ st.remaining → m ∉ R →
      ∀ n : M.Atom, st.anchor = {n} → n ∈ R →
        M.degreeIn R n = 3 ∨
          ∀ a ∈ R, M.degreeIn R a ≠ 2 ∧ M.degreeIn R a ≠ 3 := by
    intro m R hlow hsub hm n hanchor hn
    exact absurd (M.eq_anchor_of_isLowestIn hinv hanchor (hsub hn) hlow ▸ hn)
      hm
  cases hstep with
  | degTwo _ _ _ =>
      exact ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
        fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  | @chooseDegThree n _ _ hhigh =>
      refine ⟨M.ancestorsIn_subset _ _, Or.inr ⟨n, rfl, rfl⟩, ?_⟩
      intro n' hanchor _
      have : n' = n := (Finset.singleton_injective hanchor.symm)
      subst this
      exact Or.inl (Finset.mem_filter.mp hhigh.1).2
  | @chooseAny n _ hdeg2 hdeg3 _ =>
      refine ⟨M.ancestorsIn_subset _ _, Or.inr ⟨n, rfl, rfl⟩, ?_⟩
      intro n' _ _
      exact Or.inr fun a ha => ⟨hdeg2 a ha, hdeg3 a ha⟩
  | @cutSingle m hlow _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1,
            hinv.focus_subset (Finset.mem_of_mem_erase hx)⟩
      · rcases hinv.anchor_spec with ⟨hanchor, hfocus⟩ | ⟨n, hanchor, hfocus⟩
        · exact Or.inl ⟨hanchor, by simp [hfocus]⟩
        · exact Or.inr ⟨n, hanchor, by
            simp only [hfocus]
            exact (M.ancestorsIn_erase st.remaining n m).symm ▸ rfl⟩
      · exact hanchorCut hlow (Finset.erase_subset m st.remaining)
          (fun hm => (Finset.mem_erase.mp hm).1 rfl)
  | @cutPair m k hlow _ _ _ _ _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hinv.focus_subset hx.1, hx.2⟩
      · rcases hinv.anchor_spec with ⟨hanchor, hfocus⟩ | ⟨n, hanchor, hfocus⟩
        · exact Or.inl ⟨hanchor, by simp [hfocus]⟩
        · exact Or.inr ⟨n, hanchor, by
            simp only [hfocus]
            exact (M.ancestorsIn_sdiff st.remaining {m, k} n).symm ▸ rfl⟩
      · exact hanchorCut hlow Finset.sdiff_subset
          (fun hm => (Finset.mem_sdiff.mp hm).2 (by simp))

/-- Every legal step of DOWN strictly decreases the measure. -/
theorem DownStep.downMeasure_lt {st : DownState M} {A : Finset M.Atom}
    {st' : DownState M} (hstep : M.DownStep st A st')
    (hsub : st.focus ⊆ st.remaining) :
    M.downMeasure st' < M.downMeasure st := by
  classical
  cases hstep with
  | @degTwo n hfocus hn _ =>
      have hcard : (st.remaining.erase n).card + 1 = st.remaining.card :=
        Finset.card_erase_add_one hn
      simp only [downMeasure, ite_eq_left hfocus]
      split <;> omega
  | @chooseDegThree n hfocus _ hhigh =>
      have hn : n ∈ st.remaining := Finset.mem_of_mem_filter n hhigh.1
      have hne : ¬ M.ancestorsIn st.remaining n = ∅ := by
        intro hEq
        have hmem := M.mem_ancestorsIn_self hn
        rw [hEq] at hmem
        exact Finset.notMem_empty n hmem
      simp only [downMeasure, ite_eq_right hne, ite_eq_left hfocus]
      omega
  | @chooseAny n hfocus _ _ hhigh =>
      have hne : ¬ M.ancestorsIn st.remaining n = ∅ := by
        intro hEq
        have hmem := M.mem_ancestorsIn_self hhigh.1
        rw [hEq] at hmem
        exact Finset.notMem_empty n hmem
      simp only [downMeasure, ite_eq_right hne, ite_eq_left hfocus]
      omega
  | @cutSingle m hlow _ =>
      have hm : m ∈ st.remaining := hsub hlow.1
      have hcard : (st.remaining.erase m).card + 1 = st.remaining.card :=
        Finset.card_erase_add_one hm
      have hfocus : ¬ st.focus = ∅ := by
        intro hEq
        have := hlow.1
        rw [hEq] at this
        exact Finset.notMem_empty m this
      simp only [downMeasure, ite_eq_right hfocus]
      split <;> omega
  | @cutPair m k hlow _ _ _ _ _ =>
      have hm : m ∈ st.remaining := hsub hlow.1
      have hlt : (st.remaining \ {m, k}).card < st.remaining.card := by
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨m, hm, ?_⟩
        intro hmem
        exact (Finset.mem_sdiff.mp hmem).2 (by simp)
      have hfocus : ¬ st.focus = ∅ := by
        intro hEq
        have := hlow.1
        rw [hEq] at this
        exact Finset.notMem_empty m this
      simp only [downMeasure, ite_eq_right hfocus]
      split <;> omega

/-! ## Progress -/

/-- Every configuration with atoms left admits a legal step of DOWN: the dual
algorithm never gets stuck. -/
theorem exists_downStep (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    (st : DownState M) (hne : st.remaining.Nonempty) :
    ∃ (A : Finset M.Atom) (st' : DownState M), M.DownStep st A st' := by
  classical
  by_cases hfocus : st.focus = ∅
  · by_cases hdeg2 : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 2
    · by_cases hdeg3 :
          (st.remaining.filter fun m => M.degreeIn st.remaining m = 3).Nonempty
      · obtain ⟨n, hhigh⟩ := M.exists_isHighestIn hacyclic hdeg3
        exact ⟨∅, _, DownStep.chooseDegThree hfocus hdeg2 hhigh⟩
      · obtain ⟨n, hhigh⟩ := M.exists_isHighestIn hacyclic hne
        have hdeg3' : ∀ m ∈ st.remaining, M.degreeIn st.remaining m ≠ 3 := by
          intro m hm hEq
          exact hdeg3 ⟨m, Finset.mem_filter.mpr ⟨hm, hEq⟩⟩
        exact ⟨∅, _, DownStep.chooseAny hfocus hdeg2 hdeg3' hhigh⟩
    · have hexists : ∃ n ∈ st.remaining, M.degreeIn st.remaining n = 2 := by
        by_contra hcon
        exact hdeg2 fun m hm hEq => hcon ⟨m, hm, hEq⟩
      obtain ⟨n, hn, hdeg⟩ := hexists
      exact ⟨{n}, _, DownStep.degTwo hfocus hn hdeg⟩
  · have hfocusNe : st.focus.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfocus
    obtain ⟨m, hlow⟩ := M.exists_isLowestIn hacyclic hfocusNe
    by_cases hpair : M.degreeIn st.remaining m = 3 ∧
        M.HasDegThreeOvNeighbour st.remaining m
    · obtain ⟨hdeg, k, hk, hkm, hkdeg, hov⟩ := hpair
      exact ⟨{m, k}, _, DownStep.cutPair hlow hdeg hk hkm hkdeg hov⟩
    · exact ⟨{m}, _, DownStep.cutSingle hlow hpair⟩

/-! ## Termination -/

/-- **Definition 12.1, dual algorithm DOWN, terminates.**  From any
configuration whose focus is a surviving set, a legal execution of DOWN reaches
a configuration with no atom left, that is, the whole molecule has been cut. -/
theorem exists_terminal_downRun (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    (st : DownState M) (hinv : M.DownInvariant st) :
    ∃ fin : DownState M, M.DownReaches st fin ∧ fin.remaining = ∅ := by
  classical
  generalize hmeasure : M.downMeasure st = fuel
  induction fuel using Nat.strong_induction_on generalizing st with
  | _ fuel ih =>
      by_cases hempty : st.remaining = ∅
      · exact ⟨st, Relation.ReflTransGen.refl, hempty⟩
      · have hne : st.remaining.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨A, st', hstep⟩ := M.exists_downStep hacyclic st hne
        have hlt : M.downMeasure st' < fuel := by
          rw [← hmeasure]
          exact hstep.downMeasure_lt hinv.focus_subset
        obtain ⟨fin, hreach, hfin⟩ :=
          ih (M.downMeasure st') hlt st' (hstep.downInvariant hinv) rfl
        exact ⟨fin, Relation.ReflTransGen.head ⟨A, hstep⟩ hreach, hfin⟩

/-- The initial configuration of DOWN on a whole molecule. -/
def initialDownState (M : RawIncidence) : DownState M :=
  ⟨Finset.univ, ∅, ∅⟩

/-- **Definition 12.1, dual algorithm DOWN, applied to the whole molecule.**
DOWN has a legal execution that cuts every atom. -/
theorem exists_terminal_downRun_initial (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) :
    ∃ fin : DownState M, M.DownReaches (M.initialDownState) fin ∧
      fin.remaining = ∅ :=
  M.exists_terminal_downRun hacyclic _
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩

end RawIncidence

end Boltzmann.Molecule
