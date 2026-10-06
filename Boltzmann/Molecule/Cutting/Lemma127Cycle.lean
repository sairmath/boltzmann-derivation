module

public import Boltzmann.Molecule.Cutting.Section122

/-!
# The cycle input of Lemma 12.7

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed page 136, the proof
of Lemma 12.7, whose first two sentences are, verbatim:

> "We induct on `rho(M)`.  If `rho(M) = 0` then `M` is a tree and there is
> nothing to prove.  If `rho(M) > 0`, then `M` must contain a cycle of atoms.
> Let a lowest atom in this cycle be `n`, which is adjacent to two atoms `n1`
> and `n2` in this cycle, then both `nj` must be parents of `n`."

and whose parenthetical remark, one sentence later, is, verbatim:

> "Note in particular `S_n` is a subset of `M_low` and `n1, n2` are in
> `M_high` (`n2` is in `M_high` because any atom in the cycle other than `n`
> cannot belong to `S_n`)."

`Boltzmann.Molecule.Cutting.Section122` carries the rest of the printed proof
and takes exactly this passage as the named input
`RawIncidence.lemma127HasLowestCycleAtom`.  This file discharges it.

## What is proved

The main theorem `cyc127_cycleAtBond` produces, for every selected atom set
`A` of positive circuit rank (Definition 3.13), an atom `n` of `A` and two
DISTINCT BOND IDENTITIES `b1` and `b2` whose child atom is `n`, whose parent
atoms `n1` and `n2` lie outside the descendant set `S_n` of `n` inside `A`,
and with `n2` in the component `M_high` of `n1` in `A \ S_n`.  No
connectedness hypothesis is needed, and the only certificates used are
`ParentAcyclic` (Definition 3.1(5b)) and `BondOrientationWellFormed`.

From it, `cyc127_nonempty_treeSplitting` and `cyc127_lemma127` rerun the
induction of `RawIncidence.lemma127_nonempty_treeSplitting` and give Lemma
12.7 with NO unproved input.

## The printed clause `n1 != n2`

`RawIncidence.lemma127HasLowestCycleAtom` states the passage above with the
two parent atoms required to be DISTINCT ATOMS, which is how the printed
sentence reads it.  That reading is false as soon as two atoms are joined by
two bonds, that is for the elementary recollision: if `A = {n, n1}` and two
bonds run from `n1` to `n`, then `A` is connected and

  `rho(A) = #bond(A) - |A| + #comp(A) = 2 - 2 + 1 = 1 > 0`,

while no atom of `A` has two distinct parents at all.  The printed cycle in
that case is the two-atom cycle `n -> n1 -> n`, whose two edges at its lowest
atom are distinct bonds but lead to the same atom.  What the printed proof
uses afterwards is only that the two bonds are distinct -- they are the "at
least two bonds between `M_high` and `M_low`" of the displayed inequality
`|B| >= |B_high| + |B_low| + 2` -- so the bond form proved here is what the
rest of the argument needs, and it is what `cyc127_nonempty_treeSplitting`
feeds to the recombination step.

`cyc127_hasLowestCycleAtom` therefore proves the predicate
`lemma127HasLowestCycleAtom` exactly as stated in
`Boltzmann.Molecule.Cutting.Section122`, under the additional explicit
hypothesis `cyc127NoDoubleBond`, which says that a bond is determined by its
two endpoint atoms; `cyc127_noDoubleBond_of_noParallelBonds` derives that
hypothesis from `RawIncidence.NoParallelBonds` of
`Boltzmann.Molecule.Cutting.TreeCount`.

## How the cycle is extracted

The development has no theory of cycles, and none is introduced.  Instead the
proof is an induction on the number of atoms of `A` that produces the printed
configuration directly:

* a lowest atom `n` of the set of atoms of `A` that have a bond neighbour in
  `A` has no child in `A`, so "both `nj` must be parents of `n`" is automatic,
  and its descendant set inside `A` is `S_n = {n}`, so "any atom in the cycle
  other than `n` cannot belong to `S_n`" is automatic as well;
* if two distinct bonds into `n` have parent atoms joined by a bond path in
  `A \ {n}`, that is the printed configuration;
* otherwise the parent atoms of the bonds into `n` lie in pairwise distinct
  components of `A \ {n}`, so deleting `n` breaks the component of `n` into at
  least that many pieces, which keeps the circuit rank positive, and the
  configuration found in `A \ {n}` is transported back to `A`.

NOT FORMALIZED HERE: nothing of the printed page 136 passage; the only gap
is the distinctness clause `n1 != n2` discussed above, which is false as
printed and is replaced by the distinctness of the two bonds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The configuration extracted from a positive circuit rank -/

/-- Two atoms are joined inside a selected atom set when both belong to it and
a bond path that never leaves the set connects them. -/
def cyc127JoinedIn (M : RawIncidence) (B : Finset M.Atom) (x y : M.Atom) :
    Prop :=
  ∃ hx : x ∈ B, ∃ hy : y ∈ B,
    M.SameBondComponentWithin B ⟨x, hx⟩ ⟨y, hy⟩

/-- An atom of the set is joined to itself. -/
theorem cyc127_joinedIn_refl (M : RawIncidence) {B : Finset M.Atom}
    {x : M.Atom} (hx : x ∈ B) : M.cyc127JoinedIn B x x :=
  ⟨hx, hx, Relation.EqvGen.refl _⟩

/-- Being joined inside a set is symmetric. -/
theorem cyc127_joinedIn_symm (M : RawIncidence) {B : Finset M.Atom}
    {x y : M.Atom} (h : M.cyc127JoinedIn B x y) : M.cyc127JoinedIn B y x := by
  obtain ⟨hx, hy, hsame⟩ := h
  exact ⟨hy, hx, Relation.EqvGen.symm _ _ hsame⟩

/-- **Lemma 12.7**, printed page 136, the configuration its proof extracts
from `rho(M) > 0`, verbatim:

> "If `rho(M) > 0`, then `M` must contain a cycle of atoms.  Let a lowest atom
> in this cycle be `n`, which is adjacent to two atoms `n1` and `n2` in this
> cycle, then both `nj` must be parents of `n`."

together with, verbatim:

> "`n2` is in `M_high` because any atom in the cycle other than `n` cannot
> belong to `S_n`."

The two cycle edges at `n` are recorded as two distinct bond identities `b1`
and `b2`, which is what the printed counting
`|B| >= |B_high| + |B_low| + 2` uses; their parent atoms are the printed `n1`
and `n2`. -/
def cyc127CycleAtBond (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) : Prop :=
  ∃ n ∈ A, ∃ n₁ n₂ : M.Atom, ∃ b₁ b₂ : M.BondEdge, b₁ ≠ b₂ ∧
    hbond.parentAtom b₁ = n₁ ∧ hbond.childAtom b₁ = n ∧
    hbond.parentAtom b₂ = n₂ ∧ hbond.childAtom b₂ = n ∧
    ∃ h₁ : n₁ ∈ M.lemma127Outside A n, n₂ ∈ M.lemma127High A n n₁ h₁

/-- The two endpoint atoms of a bond identity are in the parent relation. -/
theorem cyc127_parent_endpoints (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (b : M.BondEdge) :
    M.Parent (hbond.parentAtom b) (hbond.childAtom b) :=
  ⟨b.1, hbond.parentVia_endpoints b⟩

/-! ## A lowest atom that has a bond neighbour -/

/-- The atoms of a selected atom set that have a bond neighbour inside it. -/
noncomputable def cyc127Linked (M : RawIncidence) (A : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact A.filter fun a => ∃ b ∈ A, M.BondAdjacent a b

/-- Membership in the set of atoms with a bond neighbour. -/
theorem cyc127_mem_linked (M : RawIncidence) (A : Finset M.Atom)
    (a : M.Atom) :
    a ∈ M.cyc127Linked A ↔ a ∈ A ∧ ∃ b ∈ A, M.BondAdjacent a b := by
  classical
  simp [cyc127Linked]

/-- Printed page 136: "let a lowest atom in this cycle be `n`".  A lowest atom
of the set of atoms with a bond neighbour has no child in the selected atom
set, which is the printed "then both `nj` must be parents of `n`". -/
theorem cyc127_not_parent_of_lowest (M : RawIncidence) {A : Finset M.Atom}
    {n : M.Atom} (hn : M.IsLowestIn (M.cyc127Linked A) n) :
    ∀ c ∈ A, ¬ M.Parent n c := by
  intro c hc hparent
  have hnA : n ∈ A := ((M.cyc127_mem_linked A n).mp hn.1).1
  have hcLinked : c ∈ M.cyc127Linked A :=
    (M.cyc127_mem_linked A c).mpr ⟨hc, n, hnA, Or.inr hparent⟩
  exact hn.2 c hcLinked (M.precedes_of_parent hparent)

/-! ## The descendants of such an atom -/

/-- An atom with no child in the selected atom set has no proper descendant
inside it. -/
theorem cyc127_eq_of_reflTransGen_parentIn (M : RawIncidence)
    {A : Finset M.Atom} {n : M.Atom} (hno : ∀ c ∈ A, ¬ M.Parent n c)
    {m : M.Atom}
    (h : Relation.ReflTransGen (M.lemma127ParentIn A) n m) : m = n := by
  induction h with
  | refl => rfl
  | @tail b c _ hstep ih =>
      refine absurd ?_ (hno c hstep.2.1)
      rw [← ih]
      exact hstep.2.2

/-- Printed page 136: "let `S_n` be the set of descendants of `n` (including
`n` itself)".  For an atom with no child in the selected atom set, `S_n` is
the single atom `n`. -/
theorem cyc127_descendants_eq_singleton (M : RawIncidence)
    {A : Finset M.Atom} {n : M.Atom} (hnA : n ∈ A)
    (hno : ∀ c ∈ A, ¬ M.Parent n c) :
    M.lemma127Descendants A n = {n} := by
  ext m
  rw [M.lemma127_mem_descendants, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hchain⟩
    exact M.cyc127_eq_of_reflTransGen_parentIn hno hchain
  · rintro rfl
    exact ⟨hnA, Relation.ReflTransGen.refl⟩

/-- Printed page 136, the ambient set of (12.12) for such an atom: "a path not
containing atoms in `S_n`" is a path inside `A` avoiding `n` alone. -/
theorem cyc127_outside_eq_erase (M : RawIncidence) {A : Finset M.Atom}
    {n : M.Atom} (hnA : n ∈ A) (hno : ∀ c ∈ A, ¬ M.Parent n c) :
    M.lemma127Outside A n = A.erase n := by
  rw [lemma127Outside, M.cyc127_descendants_eq_singleton hnA hno]
  exact Finset.sdiff_singleton_eq_erase n A

/-! ## Deleting such an atom -/

/-- A chain of parent steps inside `A` that ends away from `n` never passes
through an atom with no child in `A`, so it is already a chain of parent steps
inside `A` with `n` removed. -/
theorem cyc127_reflTransGen_erase (M : RawIncidence) {A : Finset M.Atom}
    {n : M.Atom} (hno : ∀ c ∈ A, ¬ M.Parent n c) {m v : M.Atom}
    (h : Relation.ReflTransGen (M.lemma127ParentIn A) m v) (hv : v ≠ n) :
    Relation.ReflTransGen (M.lemma127ParentIn (A.erase n)) m v := by
  revert hv
  induction h with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
      intro hc
      have hbn : b ≠ n := by
        intro hb
        refine hno c hstep.2.1 ?_
        rw [← hb]
        exact hstep.2.2
      exact (ih hbn).tail ⟨Finset.mem_erase.mpr ⟨hbn, hstep.1⟩,
        Finset.mem_erase.mpr ⟨hc, hstep.2.1⟩, hstep.2.2⟩

/-- Printed page 136, (12.12) after deleting such an atom: the ambient set of
`M_high` computed in `A` with `n` removed is part of the ambient set computed
in `A`. -/
theorem cyc127_outside_erase_subset (M : RawIncidence) {A : Finset M.Atom}
    {n : M.Atom} (hno : ∀ c ∈ A, ¬ M.Parent n c) (m : M.Atom) :
    M.lemma127Outside (A.erase n) m ⊆ M.lemma127Outside A m := by
  intro v hv
  rw [M.lemma127_mem_outside] at hv ⊢
  refine ⟨Finset.mem_of_mem_erase hv.1, fun hdesc => hv.2 ?_⟩
  rw [M.lemma127_mem_descendants] at hdesc ⊢
  exact ⟨hv.1, M.cyc127_reflTransGen_erase hno hdesc.2
    (Finset.ne_of_mem_erase hv.1)⟩

/-- The configuration of the printed proof found after deleting an atom with
no child in `A` is a configuration in `A` itself. -/
theorem cyc127_cycleAtBond_of_erase (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {n : M.Atom}
    (hno : ∀ c ∈ A, ¬ M.Parent n c)
    (h : M.cyc127CycleAtBond hbond (A.erase n)) :
    M.cyc127CycleAtBond hbond A := by
  obtain ⟨m, hm, n₁, n₂, b₁, b₂, hne, hp₁, hc₁, hp₂, hc₂, h₁, h₂⟩ := h
  have hsub := M.cyc127_outside_erase_subset hno m
  refine ⟨m, Finset.mem_of_mem_erase hm, n₁, n₂, b₁, b₂, hne, hp₁, hc₁, hp₂,
    hc₂, hsub h₁, ?_⟩
  rw [M.lemma127_mem_high] at h₂ ⊢
  obtain ⟨h₂out, hsame⟩ := h₂
  exact ⟨hsub h₂out, M.lemma127_sameBondComponentWithin_mono hsub hsame⟩

/-- The bonds inside `A` with `n` removed are the bonds inside `A` whose child
atom is not `n`, provided `n` has no child in `A`. -/
theorem cyc127_bondsWithin_erase (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {n : M.Atom}
    (hno : ∀ c ∈ A, ¬ M.Parent n c) :
    M.bondsWithin hbond (A.erase n) =
      (M.bondsWithin hbond A).filter
        fun b => ¬ hbond.childAtom b = n := by
  classical
  ext b
  simp only [Finset.mem_filter, M.mem_bondsWithin, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, hpA⟩, hcn, hcA⟩
    exact ⟨⟨hpA, hcA⟩, hcn⟩
  · rintro ⟨⟨hpA, hcA⟩, hcn⟩
    refine ⟨⟨?_, hpA⟩, hcn, hcA⟩
    intro hpn
    refine hno _ hcA ?_
    rw [← hpn]
    exact M.cyc127_parent_endpoints hbond b

/-! ## Counting the components left after deleting an atom -/

/-- The number of components as a cardinality of the component type. -/
theorem cyc127_card_bondComponent (M : RawIncidence) (A : Finset M.Atom)
    [inst : Fintype (M.BondComponent A)] :
    Fintype.card (M.BondComponent A) = M.bondComponentNumber A := by
  unfold bondComponentNumber
  exact congrArg (fun i => @Fintype.card (M.BondComponent A) i)
    (Subsingleton.elim inst _)

/-- Each component of a smaller selected atom set sits inside a component of
a larger one. -/
def cyc127ComponentMap (M : RawIncidence) {A B : Finset M.Atom}
    (hAB : A ⊆ B) : M.BondComponent A → M.BondComponent B :=
  Quotient.lift (fun a : M.AtomIn A => M.atomBondComponent B ⟨a.1, hAB a.2⟩)
    fun _ _ h => (M.bondComponentMk_eq_iff B _ _).mpr
      (M.lemma127_sameBondComponentWithin_mono hAB h)

/-- The component map computed on the component of an atom. -/
theorem cyc127_componentMap_mk (M : RawIncidence) {A B : Finset M.Atom}
    (hAB : A ⊆ B) (a : M.AtomIn A) :
    M.cyc127ComponentMap hAB (M.atomBondComponent A a) =
      M.atomBondComponent B ⟨a.1, hAB a.2⟩ :=
  rfl

/-- If every atom of the larger set is joined inside it to an atom of the
smaller set, then every component of the larger set is hit. -/
theorem cyc127_componentMap_surjective (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B)
    (hcover : ∀ b : M.AtomIn B, ∃ a : M.AtomIn A,
      M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ b) :
    Function.Surjective (M.cyc127ComponentMap hAB) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro b
  obtain ⟨a, ha⟩ := hcover b
  exact ⟨M.atomBondComponent A a, (M.bondComponentMk_eq_iff B _ _).mpr ha⟩

/-- Printed page 136, the counting step of the induction.  If the bond
neighbours collected in `P` lie in pairwise distinct components of `A` with
the atom `n` deleted, then deleting `n` splits its component into at least
`|P|` components. -/
theorem cyc127_bondComponentNumber_erase (M : RawIncidence)
    {A : Finset M.Atom} {n : M.Atom} (hnA : n ∈ A) {P : Finset M.Atom}
    (hPsub : P ⊆ A.erase n) (hPadj : ∀ p ∈ P, M.BondAdjacent p n)
    (hPne : P.Nonempty)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P,
      M.cyc127JoinedIn (A.erase n) p q → p = q) :
    M.bondComponentNumber A + P.card ≤
      M.bondComponentNumber (A.erase n) + 1 := by
  classical
  have hsubset : A.erase n ⊆ A := Finset.erase_subset n A
  have hsurj : Function.Surjective (M.cyc127ComponentMap hsubset) := by
    refine M.cyc127_componentMap_surjective hsubset ?_
    intro b
    by_cases hb : b.1 = n
    · obtain ⟨p, hp⟩ := hPne
      refine ⟨⟨p, hPsub hp⟩, Relation.EqvGen.rel _ _ ?_⟩
      rw [hb]
      exact hPadj p hp
    · exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩, Relation.EqvGen.refl _⟩
  have hScard :
      (P.attach.image fun p =>
          M.atomBondComponent (A.erase n) ⟨p.1, hPsub p.2⟩).card
        = P.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro x _ y _ hxy
    exact Subtype.ext (hPdist x.1 x.2 y.1 y.2
      ⟨hPsub x.2, hPsub y.2,
        (M.bondComponentMk_eq_iff (A.erase n) _ _).mp hxy⟩)
  have hdisj : Disjoint
      (P.attach.image fun p =>
        M.atomBondComponent (A.erase n) ⟨p.1, hPsub p.2⟩)
      (Finset.univ.filter fun x : M.BondComponent (A.erase n) =>
        M.cyc127ComponentMap hsubset x ≠ M.atomBondComponent A ⟨n, hnA⟩) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxT
    rw [Finset.mem_image] at hx
    obtain ⟨p, -, hp⟩ := hx
    refine (Finset.mem_filter.mp hxT).2 ?_
    rw [← hp, M.cyc127_componentMap_mk]
    exact (M.bondComponentMk_eq_iff A _ _).mpr
      (Relation.EqvGen.rel _ _ (hPadj p.1 p.2))
  have hTcard :
      (Finset.univ.filter fun q : M.BondComponent A =>
          q ≠ M.atomBondComponent A ⟨n, hnA⟩).card ≤
        (Finset.univ.filter fun x : M.BondComponent (A.erase n) =>
          M.cyc127ComponentMap hsubset x ≠
            M.atomBondComponent A ⟨n, hnA⟩).card := by
    refine Finset.card_le_card_of_surjOn (M.cyc127ComponentMap hsubset) ?_
    intro q hq
    obtain ⟨x, hx⟩ := hsurj q
    refine ⟨x, ?_, hx⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩)
    rw [hx]
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  have hUcard :
      (Finset.univ.filter fun q : M.BondComponent A =>
          q ≠ M.atomBondComponent A ⟨n, hnA⟩).card + 1 =
        M.bondComponentNumber A := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, M.cyc127_card_bondComponent A]
    have hpos : 0 < M.bondComponentNumber A := by
      rw [← M.cyc127_card_bondComponent A]
      exact Fintype.card_pos_iff.mpr ⟨M.atomBondComponent A ⟨n, hnA⟩⟩
    omega
  have hunion :
      (P.attach.image fun p =>
          M.atomBondComponent (A.erase n) ⟨p.1, hPsub p.2⟩).card +
        (Finset.univ.filter fun x : M.BondComponent (A.erase n) =>
          M.cyc127ComponentMap hsubset x ≠
            M.atomBondComponent A ⟨n, hnA⟩).card ≤
        M.bondComponentNumber (A.erase n) := by
    rw [← M.cyc127_card_bondComponent (A.erase n),
      ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  omega

/-! ## The induction that produces the configuration -/

/-- Printed page 136, verbatim:

> "If `rho(M) > 0`, then `M` must contain a cycle of atoms.  Let a lowest atom
> in this cycle be `n`, which is adjacent to two atoms `n1` and `n2` in this
> cycle, then both `nj` must be parents of `n`."

together with, verbatim:

> "`n2` is in `M_high` because any atom in the cycle other than `n` cannot
> belong to `S_n`."

The proof is an induction on the number of atoms.  A lowest atom `n` of the
atoms of `A` that have a bond neighbour in `A` has all of its bond neighbours
for parents and has `S_n = {n}`.  If two distinct bonds into `n` have parent
atoms joined in `A` with `n` deleted, that is the configuration; otherwise
the parent atoms of the bonds into `n` fall in pairwise distinct components
of `A` with `n` deleted, deleting `n` keeps the circuit rank positive, and the
configuration is found there. -/
theorem cyc127_cycleAtBond_of_pos (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (hbond : M.BondOrientationWellFormed) :
    ∀ k : ℕ, ∀ A : Finset M.Atom, A.card ≤ k →
      0 < M.recollisionNumber hbond A → M.cyc127CycleAtBond hbond A := by
  classical
  intro k
  induction k with
  | zero =>
      intro A hcard hpos
      have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hA
      have hb : M.bondsWithin hbond (∅ : Finset M.Atom) = ∅ := by
        ext b
        simp [M.mem_bondsWithin]
      unfold recollisionNumber bondNumberWithin at hpos
      rw [hb, M.lemma127_bondComponentNumber_empty] at hpos
      simp at hpos
  | succ k ih =>
      intro A hcard hpos
      have hcompLe : M.bondComponentNumber A ≤ A.card := by
        rw [← M.cyc127_card_bondComponent A, ← M.card_atomIn A]
        exact Fintype.card_le_of_surjective _ Quotient.mk_surjective
      have hbondpos : 0 < M.bondNumberWithin hbond A := by
        unfold recollisionNumber at hpos
        omega
      have hbne : (M.bondsWithin hbond A).Nonempty :=
        Finset.card_pos.mp hbondpos
      obtain ⟨b₀, hb₀⟩ := hbne
      have hb₀mem := (M.mem_bondsWithin hbond A b₀).mp hb₀
      have hYne : (M.cyc127Linked A).Nonempty :=
        ⟨hbond.parentAtom b₀, (M.cyc127_mem_linked A _).mpr
          ⟨hb₀mem.1, hbond.childAtom b₀, hb₀mem.2,
            Or.inl (M.cyc127_parent_endpoints hbond b₀)⟩⟩
      obtain ⟨n, hn⟩ := M.exists_isLowestIn hacyclic hYne
      have hnA : n ∈ A := ((M.cyc127_mem_linked A n).mp hn.1).1
      have hno := M.cyc127_not_parent_of_lowest hn
      have hout : M.lemma127Outside A n = A.erase n :=
        M.cyc127_outside_eq_erase hnA hno
      have hsubOut : A.erase n ⊆ M.lemma127Outside A n := fun a ha => by
        rw [hout]
        exact ha
      set F := (M.bondsWithin hbond A).filter
        fun b => hbond.childAtom b = n with hFdef
      have hFne : F.Nonempty := by
        obtain ⟨-, v, hvA, hadj⟩ := (M.cyc127_mem_linked A n).mp hn.1
        rcases hadj with hchild | hparent
        · exact absurd hchild (hno v hvA)
        · obtain ⟨b, hbp, hbc⟩ :=
            (hbond.parent_iff_exists_bondEdge v n).mp hparent
          refine ⟨b, ?_⟩
          rw [hFdef, Finset.mem_filter, M.mem_bondsWithin]
          exact ⟨⟨hbp ▸ hvA, hbc ▸ hnA⟩, hbc.symm⟩
      have hFparent : ∀ b ∈ F, hbond.parentAtom b ∈ A.erase n := by
        intro b hb
        rw [hFdef, Finset.mem_filter, M.mem_bondsWithin] at hb
        refine Finset.mem_erase.mpr ⟨?_, hb.1.1⟩
        rw [← hb.2]
        exact hacyclic.parent_ne (M.cyc127_parent_endpoints hbond b)
      by_cases hgood : ∃ b₁ ∈ F, ∃ b₂ ∈ F, b₁ ≠ b₂ ∧
          M.cyc127JoinedIn (A.erase n) (hbond.parentAtom b₁)
            (hbond.parentAtom b₂)
      · obtain ⟨b₁, hb₁, b₂, hb₂, hbdiff, hx, hy, hsame⟩ := hgood
        refine ⟨n, hnA, hbond.parentAtom b₁, hbond.parentAtom b₂, b₁, b₂,
          hbdiff, rfl, (Finset.mem_filter.mp hb₁).2, rfl,
          (Finset.mem_filter.mp hb₂).2, hsubOut hx, ?_⟩
        rw [M.lemma127_mem_high]
        exact ⟨hsubOut hy, M.lemma127_sameBondComponentWithin_mono hsubOut
          (Relation.EqvGen.symm _ _ hsame)⟩
      · push Not at hgood
        set P := F.image fun b => hbond.parentAtom b with hPdef
        have hPsub : P ⊆ A.erase n := by
          intro p hp
          rw [hPdef, Finset.mem_image] at hp
          obtain ⟨b, hb, hbp⟩ := hp
          exact hbp ▸ hFparent b hb
        have hPadj : ∀ p ∈ P, M.BondAdjacent p n := by
          intro p hp
          rw [hPdef, Finset.mem_image] at hp
          obtain ⟨b, hb, hbp⟩ := hp
          refine Or.inl ?_
          rw [← hbp, ← (Finset.mem_filter.mp hb).2]
          exact M.cyc127_parent_endpoints hbond b
        have hPne : P.Nonempty := hFne.image _
        have hPdist : ∀ p ∈ P, ∀ q ∈ P,
            M.cyc127JoinedIn (A.erase n) p q → p = q := by
          intro p hp q hq hjoin
          rw [hPdef, Finset.mem_image] at hp hq
          obtain ⟨b, hb, hbp⟩ := hp
          obtain ⟨c, hc, hcp⟩ := hq
          by_cases hbc : b = c
          · rw [← hbp, ← hcp, hbc]
          · rw [← hbp, ← hcp] at hjoin
            exact absurd hjoin (hgood b hb c hc hbc)
        have hPcard : P.card = F.card := by
          rw [hPdef, Finset.card_image_of_injOn]
          intro b hb c hc hbc
          by_contra hbcne
          refine hgood b hb c hc hbcne ⟨hFparent b hb, hFparent c hc, ?_⟩
          have hsub : (⟨hbond.parentAtom b, hFparent b hb⟩ :
              M.AtomIn (A.erase n)) = ⟨hbond.parentAtom c, hFparent c hc⟩ :=
            Subtype.ext hbc
          rw [hsub]
          exact Relation.EqvGen.refl _
        have hcompCount := M.cyc127_bondComponentNumber_erase hnA hPsub hPadj
          hPne hPdist
        have hbondCount : M.bondNumberWithin hbond (A.erase n) + F.card =
            M.bondNumberWithin hbond A := by
          unfold bondNumberWithin
          rw [M.cyc127_bondsWithin_erase hbond hno, hFdef]
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := M.bondsWithin hbond A) fun b => hbond.childAtom b = n
          omega
        have hcardpos : 0 < A.card := Finset.card_pos.mpr ⟨n, hnA⟩
        have hcardErase : (A.erase n).card + 1 = A.card := by
          rw [Finset.card_erase_of_mem hnA]
          omega
        have hposErase : 0 < M.recollisionNumber hbond (A.erase n) := by
          unfold recollisionNumber at hpos ⊢
          omega
        exact M.cyc127_cycleAtBond_of_erase hbond hno
          (ih (A.erase n) (by omega) hposErase)

/-- Printed page 136: the configuration the proof of Lemma 12.7 extracts from
`rho(A) > 0`, with no hypothesis beyond the two certificates. -/
theorem cyc127_cycleAtBond (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (hpos : 0 < M.recollisionNumber hbond A) :
    M.cyc127CycleAtBond hbond A :=
  M.cyc127_cycleAtBond_of_pos hacyclic hbond A.card A le_rfl hpos

/-! ## The printed clause `n1 != n2` -/

/-- A bond identity is determined by its two endpoint atoms.

This is exactly what fails for the elementary recollision, in which two atoms
are joined by two distinct bonds; see the module docstring.  It is the one
hypothesis under which the printed clause "adjacent to two atoms `n1` and
`n2`" can be read as saying that the two atoms are distinct. -/
def cyc127NoDoubleBond (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) : Prop :=
  ∀ b₁ b₂ : M.BondEdge, hbond.parentAtom b₁ = hbond.parentAtom b₂ →
    hbond.childAtom b₁ = hbond.childAtom b₂ → b₁ = b₂

/-- A molecule without parallel bonds has its bond identities determined by
their endpoint atoms. -/
theorem cyc127_noDoubleBond_of_noParallelBonds (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (h : M.NoParallelBonds) :
    M.cyc127NoDoubleBond hbond := by
  intro b₁ b₂ hparent hchild
  refine Subtype.ext (h b₁.1 b₂.1 (hbond.parentAtom b₁)
    (hbond.childAtom b₁) (Or.inl (hbond.parentVia_endpoints b₁)) ?_)
  rw [hparent, hchild]
  exact Or.inl (hbond.parentVia_endpoints b₂)

/-- **Lemma 12.7**, printed page 136: the cycle extraction input of
`Boltzmann.Molecule.Cutting.Section122`, verbatim:

> "If `rho(M) > 0`, then `M` must contain a cycle of atoms.  Let a lowest atom
> in this cycle be `n`, which is adjacent to two atoms `n1` and `n2` in this
> cycle, then both `nj` must be parents of `n`"

together with, verbatim:

> "`n2` is in `M_high` because any atom in the cycle other than `n` cannot
> belong to `S_n`."

`RawIncidence.lemma127HasLowestCycleAtom` reads "two atoms `n1` and `n2`" as
two DISTINCT atoms.  That reading needs the hypothesis `cyc127NoDoubleBond`,
and without it the predicate is false: see the module docstring for the
two-atom molecule with a double bond, which is connected with `rho = 1` and
has no atom with two distinct parents.  The distinctness of the two BONDS,
which is all the printed proof goes on to use, is unconditional and is
`cyc127_cycleAtBond`. -/
theorem cyc127_hasLowestCycleAtom (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (hbond : M.BondOrientationWellFormed)
    (hsingle : M.cyc127NoDoubleBond hbond) :
    M.lemma127HasLowestCycleAtom hbond := by
  intro A _ hpos
  obtain ⟨n, hnA, n₁, n₂, b₁, b₂, hbdiff, hp₁, hc₁, hp₂, hc₂, h₁, h₂⟩ :=
    M.cyc127_cycleAtBond hacyclic hbond A hpos
  refine ⟨n, hnA, n₁, n₂, ?_, ?_, ?_, h₁, h₂⟩
  · intro hEq
    refine hbdiff (hsingle b₁ b₂ ?_ ?_)
    · rw [hp₁, hp₂, hEq]
    · rw [hc₁, hc₂]
  · rw [← hp₁, ← hc₁]
    exact M.cyc127_parent_endpoints hbond b₁
  · rw [← hp₂, ← hc₂]
    exact M.cyc127_parent_endpoints hbond b₂

/-! ## Lemma 12.7 with no unproved input -/

/-- The induction of the printed proof of Lemma 12.7, run on the circuit rank
exactly as in `RawIncidence.lemma127_nonempty_treeSplitting`, but fed by
`cyc127_cycleAtBond` instead of the assumed cycle input: a connected atom set
of circuit rank at most `k` splits into at most `k + 1` thin layers. -/
theorem cyc127_nonempty_treeSplitting (M : RawIncidence)
    (hacyclic : M.ParentAcyclic) (hbond : M.BondOrientationWellFormed) :
    ∀ k : ℕ, ∀ A : Finset M.Atom, M.lemma127IsConnectedIn A →
      M.recollisionNumber hbond A ≤ (k : ℤ) →
      Nonempty (M.TreeSplitting hbond A k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hconn hrho
    by_cases hzero : M.recollisionNumber hbond A = 0
    · exact ⟨M.lemma127TreeSplittingMono hbond
        (TreeSplitting.ofForest M hbond hzero) (Nat.zero_le k)⟩
    · have hpos : 0 < M.recollisionNumber hbond A := by
        have := M.recollisionNumber_nonneg hbond A
        omega
      obtain ⟨n, hn, n₁, n₂, b₁, b₂, hbdiff, hp₁, hc₁, hp₂, hc₂, h₁, hn₂⟩ :=
        M.cyc127_cycleAtBond hacyclic hbond A hpos
      have hnlow : n ∈ M.lemma127Low A n n₁ h₁ :=
        M.lemma127_descendants_subset_low A n n₁ h₁
          (M.lemma127_self_mem_descendants hn)
      have hhigh₁ : n₁ ∈ M.lemma127High A n n₁ h₁ :=
        M.lemma127_mem_high_self A n n₁ h₁
      have hcover := M.lemma127_low_union_high A n n₁ h₁
      have hdisj := M.lemma127_disjoint_low_high A n n₁ h₁
      have hconnlow := M.lemma127_isConnectedIn_low hconn hn h₁
      have hconnhigh := M.lemma127_isConnectedIn_high A n n₁ h₁
      have hbp₁ : hbond.parentAtom b₁ ∈ M.lemma127High A n n₁ h₁ := by
        rw [hp₁]
        exact hhigh₁
      have hbc₁ : hbond.childAtom b₁ ∈ M.lemma127Low A n n₁ h₁ := by
        rw [hc₁]
        exact hnlow
      have hbp₂ : hbond.parentAtom b₂ ∈ M.lemma127High A n n₁ h₁ := by
        rw [hp₂]
        exact hn₂
      have hbc₂ : hbond.childAtom b₂ ∈ M.lemma127Low A n n₁ h₁ := by
        rw [hc₂]
        exact hnlow
      have hbonds := M.lemma127_bondNumberWithin_add_two_le hbond hcover hdisj
        hbdiff hbp₁ hbc₁ hbp₂ hbc₂
      have hdrop := M.lemma127_recollisionNumber_drop hbond hcover hdisj hbonds
        (M.lemma127_bondComponentNumber_eq_one hconnlow hnlow)
        (M.lemma127_bondComponentNumber_eq_one hconnhigh hhigh₁)
        (M.lemma127_bondComponentNumber_eq_one hconn hn)
      have hpc : ((M.recollisionNumber hbond (M.lemma127Low A n n₁ h₁)).toNat :
            ℤ) = M.recollisionNumber hbond (M.lemma127Low A n n₁ h₁) :=
        Int.toNat_of_nonneg (M.recollisionNumber_nonneg hbond _)
      have hqc : ((M.recollisionNumber hbond (M.lemma127High A n n₁ h₁)).toNat :
            ℤ) = M.recollisionNumber hbond (M.lemma127High A n n₁ h₁) :=
        Int.toNat_of_nonneg (M.recollisionNumber_nonneg hbond _)
      obtain ⟨slow⟩ := ih (M.recollisionNumber hbond
        (M.lemma127Low A n n₁ h₁)).toNat (by omega)
        (M.lemma127Low A n n₁ h₁) hconnlow (by omega)
      obtain ⟨shigh⟩ := ih (M.recollisionNumber hbond
        (M.lemma127High A n n₁ h₁)).toNat (by omega)
        (M.lemma127High A n n₁ h₁) hconnhigh (by omega)
      exact ⟨M.lemma127TreeSplittingMono hbond
        (M.lemma127TreeSplittingCongr hbond hcover
          (TreeSplitting.glue M hbond slow shigh hdisj
            (M.lemma127_not_parent_low_high h₁))) (by omega)⟩

/-- **Lemma 12.7**, printed page 136, verbatim:

> "Let `M` be a connected molecule with `rho(M) <= Gamma`, see Definition 3.13.
> Then we can divide `M` into at most `Gamma + 1` disjoint subsets `M^(k)` for
> `1 <= k <= gamma <= Gamma + 1`, such that (i) each `M^(k)` is a tree, and
> (ii) if `k < k'` then no atom in `M^(k)` can be parent of any atom in
> `M^(k')`.  See Figure 47.  Note that, unlike the original layer defined by
> time intervals, there is no time inequality between atoms in different thin
> layers within the same original layer, other than those coming from
> parent-child relations."

This is `RawIncidence.lemma127` of `Boltzmann.Molecule.Cutting.Section122`
with its cycle extraction input discharged: the only hypotheses are the
acyclicity of Definition 3.1(5b) and the bond orientation certificate. -/
theorem cyc127_lemma127 (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) (gamma : ℕ) {A : Finset M.Atom}
    (hconn : M.lemma127IsConnectedIn A)
    (hrho : M.recollisionNumber hbond A ≤ (gamma : ℤ)) :
    Nonempty (M.TreeSplitting hbond A gamma) :=
  M.cyc127_nonempty_treeSplitting hacyclic hbond gamma A hconn hrho

end RawIncidence

end Boltzmann.Molecule
