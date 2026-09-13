import Boltzmann.Molecule.Cutting.RefinedLayers
import Boltzmann.Molecule.Cutting.RunHistory

/-!
# Section 12.2-12.3: Lemmas 12.6 and 12.7, Propositions 12.9 and 12.10

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 132-142.

This file continues `Boltzmann.Molecule.Cutting.RefinedLayers`, which already
carries Definition 10.3, the thin layers of Definition 12.8, the statement of
Lemma 12.7 as the structure `RawIncidence.TreeSplitting`, the primitivity half
of Definition 12.4, the two immediate cases of Lemma 12.6, clause
Proposition 12.9(5), and the hypotheses of Proposition 12.10 as the structure
`RawIncidence.UpDownSplit`.

What is added here is, in the order of the printed pages:

* the whole geometric construction of the proof of Lemma 12.7 (printed page
  136) -- the sets `M_high` and `M_low`, their connectedness, the direction of
  the bonds between them, and the circuit rank drop -- and the induction that
  assembles them into a `TreeSplitting`, run from an explicitly named
  cycle-extraction input `lemma127HasLowestCycleAtom`;
* the two sub-cases of Lemma 12.6 (printed page 135) with the time estimate
  that makes the `{3}` molecule of the second sub-case good, and the split of a
  `{33A}` molecule into a `{3}` and a `{2}` molecule;
* the counts of Proposition 12.9 (printed pages 137-138) and of Proposition
  12.10 (printed page 139) as named quantities, the bound
  `#cyc.comp(A) <= rho(A)` behind Proposition 12.9(1)-(2), and the two clauses
  `#{33B} = #{44} = 0` of Proposition 12.10 along an execution of UP.

Everything that is not proved is a definition or a predicate and is listed in
the module gap list at the end of this docstring.

NOT FORMALIZED HERE:

* the extraction of a cycle from `rho(M) > 0` together with a lowest atom of
  it (the input `lemma127HasLowestCycleAtom`): this development has no cycle
  theory, only the circuit rank of Definition 3.13;
* Proposition 12.9(1), (2), (6), (7), (8) and the component counts of (3) and
  (4): these need the cluster decomposition of Definition 3.11, the particle
  lines `p(M_l')` and `r(M_l')`, and Proposition 10.4(5)-(7), (9);
* the `#{4} <= #comp(M)` and `#{33A} >= #cyc.comp(MD)/4` halves of
  Proposition 12.10, and the cutting-sequence case analysis of Lemma 12.6.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Connectedness of a selected atom set -/

/-- A selected atom set is connected when any two of its atoms are joined by a
bond path that never leaves the set.  This is the paper's "connected molecule"
in the hypothesis of Lemma 12.7, printed page 136. -/
def lemma127IsConnectedIn (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ a b : M.AtomIn A, M.SameBondComponentWithin A a b

/-- Bond connectivity inside a selected atom set persists in any larger atom
set: every bond used by a path inside `A` is still a bond inside `B`. -/
theorem lemma127_sameBondComponentWithin_mono (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {a b : M.AtomIn A}
    (h : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Membership in one bond component, stated for an atom of the ambient set. -/
theorem lemma127_mem_componentOfClass_iff (M : RawIncidence)
    (B : Finset M.Atom) (c : M.BondComponent B) (a : M.AtomIn B) :
    a.1 ∈ M.componentOfClass B c ↔ M.atomBondComponent B a = c := by
  rw [M.mem_componentOfClass]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨a.2, h⟩

/-- Two connected atoms lie in the same bond component. -/
theorem lemma127_atomBondComponent_eq (M : RawIncidence) (B : Finset M.Atom)
    {a b : M.AtomIn B} (h : M.SameBondComponentWithin B a b) :
    M.atomBondComponent B a = M.atomBondComponent B b :=
  (M.bondComponentMk_eq_iff B a b).mpr h

/-- A bond path inside `B` between atoms of one component never leaves that
component, so it is already a bond path inside the component. -/
theorem lemma127_same_within_componentOfClass (M : RawIncidence)
    (B : Finset M.Atom) (c : M.BondComponent B) {a b : M.AtomIn B}
    (h : M.SameBondComponentWithin B a b) :
    ∀ ha : a.1 ∈ M.componentOfClass B c,
      ∃ hb : b.1 ∈ M.componentOfClass B c,
        M.SameBondComponentWithin (M.componentOfClass B c) ⟨a.1, ha⟩
          ⟨b.1, hb⟩ := by
  induction h with
  | rel x y hxy =>
      intro hx
      have hxc := (M.lemma127_mem_componentOfClass_iff B c x).mp hx
      have hyc : M.atomBondComponent B y = c := by
        rw [← M.lemma127_atomBondComponent_eq B
          (Relation.EqvGen.rel x y hxy)]
        exact hxc
      exact ⟨(M.lemma127_mem_componentOfClass_iff B c y).mpr hyc,
        Relation.EqvGen.rel _ _ hxy⟩
  | refl x => exact fun hx => ⟨hx, Relation.EqvGen.refl _⟩
  | symm x y hxy ih =>
      intro hy
      have hyc := (M.lemma127_mem_componentOfClass_iff B c y).mp hy
      have hxc : M.atomBondComponent B x = c := by
        rw [M.lemma127_atomBondComponent_eq B hxy]
        exact hyc
      have hx := (M.lemma127_mem_componentOfClass_iff B c x).mpr hxc
      obtain ⟨_, hsame⟩ := ih hx
      exact ⟨hx, Relation.EqvGen.symm _ _ hsame⟩
  | trans x y z _ _ ihxy ihyz =>
      intro hx
      obtain ⟨hy, h₁⟩ := ihxy hx
      obtain ⟨hz, h₂⟩ := ihyz hy
      exact ⟨hz, Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- Every bond component of a selected atom set is connected. -/
theorem lemma127_isConnectedIn_componentOfClass (M : RawIncidence)
    (B : Finset M.Atom) (c : M.BondComponent B) :
    M.lemma127IsConnectedIn (M.componentOfClass B c) := by
  intro a b
  have haB : a.1 ∈ B := M.componentOfClass_subset B c a.2
  have hbB : b.1 ∈ B := M.componentOfClass_subset B c b.2
  have hac := (M.lemma127_mem_componentOfClass_iff B c ⟨a.1, haB⟩).mp a.2
  have hbc := (M.lemma127_mem_componentOfClass_iff B c ⟨b.1, hbB⟩).mp b.2
  have hsame : M.SameBondComponentWithin B ⟨a.1, haB⟩ ⟨b.1, hbB⟩ :=
    (M.bondComponentMk_eq_iff B ⟨a.1, haB⟩ ⟨b.1, hbB⟩).mp (hac.trans hbc.symm)
  obtain ⟨_, h⟩ := M.lemma127_same_within_componentOfClass B c hsame a.2
  exact h

/-- Every bond component of a selected atom set, taken through one of its
atoms, is connected. -/
theorem lemma127_isConnectedIn_componentOfAtomIn (M : RawIncidence)
    (B : Finset M.Atom) (a : M.AtomIn B) :
    M.lemma127IsConnectedIn (M.componentOfAtomIn B a) :=
  M.lemma127_isConnectedIn_componentOfClass B _

/-! ## The circuit rank of a connected set and of the empty set -/

/-- A nonempty connected atom set has exactly one component. -/
theorem lemma127_bondComponentNumber_eq_one (M : RawIncidence)
    {A : Finset M.Atom} (hconn : M.lemma127IsConnectedIn A) {a : M.Atom}
    (ha : a ∈ A) : M.bondComponentNumber A = 1 := by
  classical
  unfold bondComponentNumber
  rw [Fintype.card_eq_one_iff]
  refine ⟨M.atomBondComponent A ⟨a, ha⟩, ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro b
  exact (M.bondComponentMk_eq_iff A b ⟨a, ha⟩).mpr (hconn b ⟨a, ha⟩)

/-- The empty atom set has no components. -/
theorem lemma127_bondComponentNumber_empty (M : RawIncidence) :
    M.bondComponentNumber (∅ : Finset M.Atom) = 0 := by
  classical
  unfold bondComponentNumber
  rw [Fintype.card_eq_zero_iff]
  refine ⟨?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro b
  exact absurd b.2 (Finset.notMem_empty b.1)

/-- The empty atom set is a forest. -/
theorem lemma127_isForestIn_empty (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    M.IsForestIn hbond (∅ : Finset M.Atom) := by
  classical
  have hbonds : M.bondsWithin hbond (∅ : Finset M.Atom) = ∅ := by
    ext b
    simp [mem_bondsWithin]
  unfold IsForestIn recollisionNumber bondNumberWithin
  rw [hbonds, M.lemma127_bondComponentNumber_empty]
  simp

/-! ## Weakening the bound on the number of thin layers -/

/-- Lemma 12.7 divides `M` into at most `Gamma + 1` subsets; a division into
fewer subsets is also a division into at most `Gamma + 1` subsets.  This is
what lets the induction of the printed proof combine two splittings whose
bounds differ. -/
noncomputable def lemma127TreeSplittingMono (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {p q : ℕ}
    (s : M.TreeSplitting hbond A p) (hpq : p ≤ q) :
    M.TreeSplitting hbond A q where
  index := s.index
  index_pos := s.index_pos
  index_le := fun a ha => le_trans (s.index_le a ha) (by omega)
  forest := by
    intro k hk hk'
    by_cases hle : k ≤ p + 1
    · exact s.forest k hk hle
    · have hempty : (A.filter fun a => s.index a = k) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr ?_
        intro a ha
        have := s.index_le a ha
        omega
      rw [hempty]
      exact M.lemma127_isForestIn_empty hbond
  no_parent_upward := s.no_parent_upward

/-- A splitting of an atom set is a splitting of any atom set equal to it.
The printed proof uses this to read the splitting of `M_low` union `M_high`
as a splitting of `M`. -/
def lemma127TreeSplittingCongr (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom} (h : A = B)
    {p : ℕ} (s : M.TreeSplitting hbond A p) : M.TreeSplitting hbond B p :=
  h ▸ s

/-! ## Lemma 12.7: the sets `S_n`, `M_high` and `M_low` -/

/-- A parent bond both of whose endpoints lie in the selected atom set. -/
def lemma127ParentIn (M : RawIncidence) (A : Finset M.Atom) (a b : M.Atom) :
    Prop :=
  a ∈ A ∧ b ∈ A ∧ M.Parent a b

/-- **Lemma 12.7**, printed page 136:

> "Let `S_n` be the set of descendants of `n` (including `n` itself)".

Inside the selected atom set `A`: the atoms reachable from `n` by iteratively
taking children without ever leaving `A`.  The restriction to `A` is what makes
the printed statement "`S_n` is connected (every atom in `S_n` is connected to
`n` by a path completely within `S_n`)" true, and it is the reading the printed
induction needs, since the induction is applied to sub-molecules. -/
noncomputable def lemma127Descendants (M : RawIncidence) (A : Finset M.Atom)
    (n : M.Atom) : Finset M.Atom := by
  classical
  exact A.filter fun m => Relation.ReflTransGen (M.lemma127ParentIn A) n m

/-- Membership in `S_n`. -/
theorem lemma127_mem_descendants (M : RawIncidence) (A : Finset M.Atom)
    (n m : M.Atom) :
    m ∈ M.lemma127Descendants A n ↔
      m ∈ A ∧ Relation.ReflTransGen (M.lemma127ParentIn A) n m := by
  classical
  simp [lemma127Descendants]

/-- `S_n` is part of the selected atom set. -/
theorem lemma127_descendants_subset (M : RawIncidence) (A : Finset M.Atom)
    (n : M.Atom) : M.lemma127Descendants A n ⊆ A := by
  intro m hm
  exact ((M.lemma127_mem_descendants A n m).mp hm).1

/-- "`S_n` the set of descendants of `n` (including `n` itself)". -/
theorem lemma127_self_mem_descendants (M : RawIncidence) {A : Finset M.Atom}
    {n : M.Atom} (hn : n ∈ A) : n ∈ M.lemma127Descendants A n := by
  rw [M.lemma127_mem_descendants]
  exact ⟨hn, Relation.ReflTransGen.refl⟩

/-- A child inside `A` of an atom of `S_n` is again in `S_n`. -/
theorem lemma127_mem_descendants_of_parent (M : RawIncidence)
    {A : Finset M.Atom} {n b c : M.Atom} (hb : b ∈ M.lemma127Descendants A n)
    (hc : c ∈ A) (hparent : M.Parent b c) :
    c ∈ M.lemma127Descendants A n := by
  rw [M.lemma127_mem_descendants] at hb ⊢
  exact ⟨hc, hb.2.tail ⟨hb.1, hc, hparent⟩⟩

/-- Printed page 136: "`S_n` is connected (every atom in `S_n` is connected to
`n` by a path completely within `S_n`)". -/
theorem lemma127_descendant_connected (M : RawIncidence) {A : Finset M.Atom}
    {n : M.Atom} (hn : n ∈ A) {m : M.Atom}
    (hchain : Relation.ReflTransGen (M.lemma127ParentIn A) n m) :
    ∃ hm : m ∈ M.lemma127Descendants A n,
      M.SameBondComponentWithin (M.lemma127Descendants A n) ⟨m, hm⟩
        ⟨n, M.lemma127_self_mem_descendants hn⟩ := by
  induction hchain with
  | refl => exact ⟨M.lemma127_self_mem_descendants hn, Relation.EqvGen.refl _⟩
  | @tail b c hchain' hstep ih =>
      obtain ⟨hb, hsame⟩ := ih
      have hc : c ∈ M.lemma127Descendants A n :=
        M.lemma127_mem_descendants_of_parent hb hstep.2.1 hstep.2.2
      exact ⟨hc, Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inr hstep.2.2)) hsame⟩

/-- The atoms of `A` outside `S_n`, the ambient set of (12.12). -/
noncomputable def lemma127Outside (M : RawIncidence) (A : Finset M.Atom)
    (n : M.Atom) : Finset M.Atom :=
  A \ M.lemma127Descendants A n

/-- Membership outside `S_n`. -/
theorem lemma127_mem_outside (M : RawIncidence) (A : Finset M.Atom)
    (n m : M.Atom) :
    m ∈ M.lemma127Outside A n ↔ m ∈ A ∧ m ∉ M.lemma127Descendants A n := by
  simp [lemma127Outside]

/-- **(12.12)**, printed page 136, verbatim:

> "`M_high := {m in M : m is connected to n1 by a path not containing atoms in
> S_n}`"

A path not containing atoms of `S_n` is a bond path inside `A \ S_n`, so
`M_high` is exactly the connected component of `n1` in `A \ S_n`. -/
noncomputable def lemma127High (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) : Finset M.Atom :=
  M.componentOfAtomIn (M.lemma127Outside A n) ⟨n₁, h₁⟩

/-- Printed page 136: "`M_low := M \ M_high`". -/
noncomputable def lemma127Low (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) : Finset M.Atom :=
  A \ M.lemma127High A n n₁ h₁

/-- `M_high` avoids `S_n`. -/
theorem lemma127_high_subset_outside (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    M.lemma127High A n n₁ h₁ ⊆ M.lemma127Outside A n :=
  M.componentOfAtomIn_subset _ _

/-- `M_high` is part of the molecule. -/
theorem lemma127_high_subset (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    M.lemma127High A n n₁ h₁ ⊆ A := by
  intro m hm
  exact ((M.lemma127_mem_outside A n m).mp
    (M.lemma127_high_subset_outside A n n₁ h₁ hm)).1

/-- Printed page 136: "`n1 in M_high`". -/
theorem lemma127_mem_high_self (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    n₁ ∈ M.lemma127High A n n₁ h₁ :=
  M.mem_componentOfAtomIn_self _ _

/-- Membership in `M_high`. -/
theorem lemma127_mem_high (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ m : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    m ∈ M.lemma127High A n n₁ h₁ ↔
      ∃ hm : m ∈ M.lemma127Outside A n,
        M.SameBondComponentWithin (M.lemma127Outside A n) ⟨m, hm⟩ ⟨n₁, h₁⟩ :=
  M.mem_componentOfAtomIn _ _ _

/-- Printed page 136: "`S_n` is a subset of `M_low`". -/
theorem lemma127_descendants_subset_low (M : RawIncidence)
    (A : Finset M.Atom) (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    M.lemma127Descendants A n ⊆ M.lemma127Low A n n₁ h₁ := by
  intro m hm
  rw [lemma127Low, Finset.mem_sdiff]
  refine ⟨M.lemma127_descendants_subset A n hm, fun hhigh => ?_⟩
  exact ((M.lemma127_mem_outside A n m).mp
    (M.lemma127_high_subset_outside A n n₁ h₁ hhigh)).2 hm

/-- Printed page 136: "`|M| = |M_high| + |M_low|`", the covering half. -/
theorem lemma127_low_union_high (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    M.lemma127Low A n n₁ h₁ ∪ M.lemma127High A n n₁ h₁ = A :=
  Finset.sdiff_union_of_subset (M.lemma127_high_subset A n n₁ h₁)

/-- Printed page 136: "`|M| = |M_high| + |M_low|`", the disjointness half. -/
theorem lemma127_disjoint_low_high (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    Disjoint (M.lemma127Low A n n₁ h₁) (M.lemma127High A n n₁ h₁) :=
  Finset.sdiff_disjoint

/-- Printed page 136, verbatim:

> "if an atom `m1 in M_high` is connected to an atom `m2 in M_low` by a bond,
> then we must have `m2 in S_n` (otherwise `m1 in M_high` would imply
> `m2 in M_high`)." -/
theorem lemma127_mem_descendants_of_bondAdjacent (M : RawIncidence)
    {A : Finset M.Atom} {n n₁ m₁ m₂ : M.Atom}
    (h₁ : n₁ ∈ M.lemma127Outside A n)
    (hm₁ : m₁ ∈ M.lemma127High A n n₁ h₁)
    (hm₂ : m₂ ∈ M.lemma127Low A n n₁ h₁)
    (hadj : M.BondAdjacent m₁ m₂) : m₂ ∈ M.lemma127Descendants A n := by
  rw [lemma127Low, Finset.mem_sdiff] at hm₂
  by_contra hdesc
  have hout₂ : m₂ ∈ M.lemma127Outside A n :=
    (M.lemma127_mem_outside A n m₂).mpr ⟨hm₂.1, hdesc⟩
  obtain ⟨hout₁, hsame⟩ := (M.lemma127_mem_high A n n₁ m₁ h₁).mp hm₁
  refine hm₂.2 ((M.lemma127_mem_high A n n₁ m₂ h₁).mpr ⟨hout₂, ?_⟩)
  refine Relation.EqvGen.trans _ _ _ ?_ hsame
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel
    (⟨m₁, hout₁⟩ : M.AtomIn (M.lemma127Outside A n)) ⟨m₂, hout₂⟩ hadj)

/-- Printed page 136, verbatim:

> "This means `m1` must be a parent of `m2`, since otherwise `m1` is a child of
> `m2`, so `m2 in S_n` implies `m1 in S_n` which is a subset of `M_low`, which
> is impossible."

This is hypothesis (ii) of the recombination step, and it is Lemma 12.7(ii) for
the two-piece splitting. -/
theorem lemma127_not_parent_low_high (M : RawIncidence)
    {A : Finset M.Atom} {n n₁ : M.Atom} (h₁ : n₁ ∈ M.lemma127Outside A n) :
    ∀ a ∈ M.lemma127Low A n n₁ h₁, ∀ b ∈ M.lemma127High A n n₁ h₁,
      ¬ M.Parent a b := by
  intro a ha b hb hparent
  have hdesc : a ∈ M.lemma127Descendants A n :=
    M.lemma127_mem_descendants_of_bondAdjacent h₁ hb ha (Or.inr hparent)
  have hbdesc : b ∈ M.lemma127Descendants A n :=
    M.lemma127_mem_descendants_of_parent hdesc
      (M.lemma127_high_subset A n n₁ h₁ hb) hparent
  exact ((M.lemma127_mem_outside A n b).mp
    (M.lemma127_high_subset_outside A n n₁ h₁ hb)).2 hbdesc

/-! ## Lemma 12.7: `M_high` and `M_low` are connected -/

/-- `M_low` is part of the molecule. -/
theorem lemma127_low_subset (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    M.lemma127Low A n n₁ h₁ ⊆ A :=
  Finset.sdiff_subset

/-- Printed page 136, verbatim:

> "Clearly `M_high` is connected, because for any `m in M_high` and any `m'` on
> the path connecting `m` to `n1` defined by (12.12), we must also have
> `m' in M_high` by definition, so each atom in `M_high` is connected to
> `n1 in M_high` by a path completely within `M_high`." -/
theorem lemma127_isConnectedIn_high (M : RawIncidence) (A : Finset M.Atom)
    (n n₁ : M.Atom) (h₁ : n₁ ∈ M.lemma127Outside A n) :
    M.lemma127IsConnectedIn (M.lemma127High A n n₁ h₁) :=
  M.lemma127_isConnectedIn_componentOfAtomIn _ _

/-- The inductive step of the printed proof that `M_low` is connected: walking
along a bond path of `A` towards `n`, an atom of `M_low` either has its
successor in `M_low`, or its successor lies in `M_high`, in which case the atom
itself is already in `S_n` and reaches `n` inside `S_n`. -/
theorem lemma127_low_reaches_root (M : RawIncidence)
    {A : Finset M.Atom} {n n₁ : M.Atom} (hn : n ∈ A)
    (h₁ : n₁ ∈ M.lemma127Outside A n) {u : M.AtomIn A}
    (hreach : Relation.ReflTransGen (M.bondSimpleGraph A).Adj u ⟨n, hn⟩) :
    ∀ hu : u.1 ∈ M.lemma127Low A n n₁ h₁,
      M.SameBondComponentWithin (M.lemma127Low A n n₁ h₁) ⟨u.1, hu⟩
        ⟨n, M.lemma127_descendants_subset_low A n n₁ h₁
          (M.lemma127_self_mem_descendants hn)⟩ := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => Relation.EqvGen.refl _
  | @head a c h' _ ih =>
      intro hu
      have hadj : M.BondAdjacent a.1 c.1 :=
        ((M.bondSimpleGraph_adj A a c).mp h').2
      by_cases hch : c.1 ∈ M.lemma127High A n n₁ h₁
      · have hdesc : a.1 ∈ M.lemma127Descendants A n :=
          M.lemma127_mem_descendants_of_bondAdjacent h₁ hch hu
            (M.bondAdjacent_symm hadj)
        obtain ⟨_, hsame⟩ := M.lemma127_descendant_connected hn
          ((M.lemma127_mem_descendants A n a.1).mp hdesc).2
        exact M.lemma127_sameBondComponentWithin_mono
          (M.lemma127_descendants_subset_low A n n₁ h₁) hsame
      · have hclow : c.1 ∈ M.lemma127Low A n n₁ h₁ := by
          rw [lemma127Low, Finset.mem_sdiff]
          exact ⟨c.2, hch⟩
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel
          (⟨a.1, hu⟩ : M.AtomIn (M.lemma127Low A n n₁ h₁)) ⟨c.1, hclow⟩ hadj)
          (ih hclow)

/-- Printed page 136, verbatim:

> "Thus we know each `m in M_low \ S_n` is connected to an atom `p in S_n` by a
> path completely within `M_low`, but `S_n` is connected (every atom in `S_n`
> is connected to `n` by a path completely within `S_n`), so `M_low` is also
> connected." -/
theorem lemma127_isConnectedIn_low (M : RawIncidence) {A : Finset M.Atom}
    (hconn : M.lemma127IsConnectedIn A) {n n₁ : M.Atom} (hn : n ∈ A)
    (h₁ : n₁ ∈ M.lemma127Outside A n) :
    M.lemma127IsConnectedIn (M.lemma127Low A n n₁ h₁) := by
  have hroot : ∀ x : M.AtomIn (M.lemma127Low A n n₁ h₁),
      M.SameBondComponentWithin (M.lemma127Low A n n₁ h₁) x
        ⟨n, M.lemma127_descendants_subset_low A n n₁ h₁
          (M.lemma127_self_mem_descendants hn)⟩ := by
    intro x
    have hxA : x.1 ∈ A := M.lemma127_low_subset A n n₁ h₁ x.2
    have hreach : (M.bondSimpleGraph A).Reachable ⟨x.1, hxA⟩ ⟨n, hn⟩ :=
      (M.bondSimpleGraph_reachable_iff A ⟨x.1, hxA⟩ ⟨n, hn⟩).mpr
        (hconn ⟨x.1, hxA⟩ ⟨n, hn⟩)
    have hrt : Relation.ReflTransGen (M.bondSimpleGraph A).Adj
        ⟨x.1, hxA⟩ ⟨n, hn⟩ := by
      rw [← SimpleGraph.reachable_iff_reflTransGen]
      exact hreach
    exact M.lemma127_low_reaches_root hn h₁ hrt x.2
  intro a b
  exact Relation.EqvGen.trans _ _ _ (hroot a)
    (Relation.EqvGen.symm _ _ (hroot b))

/-! ## Lemma 12.7: the circuit rank drops -/

/-- Printed page 136, verbatim:

> "since there are at least two bonds between `M_high` and `M_low` (those
> connecting `n` to `n1` and `n2`), we see that
> `|B| >= |B_high| + |B_low| + 2`" -/
theorem lemma127_bondNumberWithin_add_two_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A low high : Finset M.Atom}
    (hcover : low ∪ high = A) (hdisj : Disjoint low high)
    {b₁ b₂ : M.BondEdge} (hne : b₁ ≠ b₂)
    (hp₁ : hbond.parentAtom b₁ ∈ high) (hc₁ : hbond.childAtom b₁ ∈ low)
    (hp₂ : hbond.parentAtom b₂ ∈ high) (hc₂ : hbond.childAtom b₂ ∈ low) :
    M.bondNumberWithin hbond low + M.bondNumberWithin hbond high + 2 ≤
      M.bondNumberWithin hbond A := by
  classical
  have hlowA : low ⊆ A := by
    rw [← hcover]; exact Finset.subset_union_left
  have hhighA : high ⊆ A := by
    rw [← hcover]; exact Finset.subset_union_right
  have hsubL : M.bondsWithin hbond low ⊆ M.bondsWithin hbond A := by
    intro b hb
    rw [M.mem_bondsWithin] at hb ⊢
    exact ⟨hlowA hb.1, hlowA hb.2⟩
  have hsubH : M.bondsWithin hbond high ⊆ M.bondsWithin hbond A := by
    intro b hb
    rw [M.mem_bondsWithin] at hb ⊢
    exact ⟨hhighA hb.1, hhighA hb.2⟩
  have hdisjB :
      Disjoint (M.bondsWithin hbond low) (M.bondsWithin hbond high) := by
    refine Finset.disjoint_left.mpr ?_
    intro b hbl hbh
    rw [M.mem_bondsWithin] at hbl hbh
    exact (Finset.disjoint_left.mp hdisj hbl.1) hbh.1
  have hb₁T : b₁ ∉ M.bondsWithin hbond low ∪ M.bondsWithin hbond high := by
    rw [Finset.mem_union]
    rintro (hb | hb) <;> rw [M.mem_bondsWithin] at hb
    · exact (Finset.disjoint_left.mp hdisj hb.1) hp₁
    · exact (Finset.disjoint_left.mp hdisj hc₁) hb.2
  have hb₂T : b₂ ∉ M.bondsWithin hbond low ∪ M.bondsWithin hbond high := by
    rw [Finset.mem_union]
    rintro (hb | hb) <;> rw [M.mem_bondsWithin] at hb
    · exact (Finset.disjoint_left.mp hdisj hb.1) hp₂
    · exact (Finset.disjoint_left.mp hdisj hc₂) hb.2
  have hsub : insert b₁ (insert b₂
      (M.bondsWithin hbond low ∪ M.bondsWithin hbond high)) ⊆
      M.bondsWithin hbond A := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · rw [M.mem_bondsWithin]; exact ⟨hhighA hp₁, hlowA hc₁⟩
    rcases Finset.mem_insert.mp hb' with rfl | hb''
    · rw [M.mem_bondsWithin]; exact ⟨hhighA hp₂, hlowA hc₂⟩
    rcases Finset.mem_union.mp hb'' with h | h
    · exact hsubL h
    · exact hsubH h
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hne h
      · exact hb₁T h),
    Finset.card_insert_of_notMem hb₂T,
    Finset.card_union_of_disjoint hdisjB] at hcard
  simpa only [bondNumberWithin] using by omega

/-- Printed page 136, verbatim:

> "`|M| = |M_high| + |M_low|`, `|B| >= |B_high| + |B_low| + 2` implies
> `rho(M_high) + rho(M_low) <= rho(M) - 1`" -/
theorem lemma127_recollisionNumber_drop (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A low high : Finset M.Atom}
    (hcover : low ∪ high = A) (hdisj : Disjoint low high)
    (hbonds : M.bondNumberWithin hbond low + M.bondNumberWithin hbond high +
      2 ≤ M.bondNumberWithin hbond A)
    (hlow : M.bondComponentNumber low = 1)
    (hhigh : M.bondComponentNumber high = 1)
    (hAcomp : M.bondComponentNumber A = 1) :
    M.recollisionNumber hbond low + M.recollisionNumber hbond high + 1 ≤
      M.recollisionNumber hbond A := by
  have hcards : low.card + high.card = A.card := by
    rw [← hcover, Finset.card_union_of_disjoint hdisj]
  unfold recollisionNumber
  rw [hlow, hhigh, hAcomp]
  omega

/-! ## Lemma 12.7: the induction on the circuit rank -/

/-- The input that the printed induction of Lemma 12.7 takes from cycle theory,
printed page 136, verbatim:

> "If `rho(M) > 0`, then `M` must contain a cycle of atoms.  Let a lowest atom
> in this cycle be `n`, which is adjacent to two atoms `n1` and `n2` in this
> cycle, then both `nj` must be parents of `n`."

together with the observation used immediately afterwards, "`n2` is in
`M_high` because any atom in the cycle other than `n` cannot belong to `S_n`",
which is what places `n2` in the component of `n1` inside `A \ S_n`.

This development has no theory of cycles of atoms, only the circuit rank of
Definition 3.13, so the passage from `rho(A) > 0` to such a triple `(n, n1,
n2)` is NOT proved here; it is this named predicate, and the theorems below
take it as an explicit hypothesis.  It is a statement about all connected atom
sets because the printed proof applies it again to `M_high` and `M_low`. -/
def lemma127HasLowestCycleAtom (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) : Prop :=
  ∀ A : Finset M.Atom, M.lemma127IsConnectedIn A →
    0 < M.recollisionNumber hbond A →
      ∃ n ∈ A, ∃ n₁ n₂ : M.Atom, n₁ ≠ n₂ ∧ M.Parent n₁ n ∧ M.Parent n₂ n ∧
        ∃ h₁ : n₁ ∈ M.lemma127Outside A n, n₂ ∈ M.lemma127High A n n₁ h₁

/-- The induction of the printed proof of Lemma 12.7, run on the circuit rank:
a connected atom set of circuit rank at most `k` splits into at most `k + 1`
thin layers. -/
theorem lemma127_nonempty_treeSplitting (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (hcycle : M.lemma127HasLowestCycleAtom hbond) :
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
      obtain ⟨n, hn, n₁, n₂, hne, hpar₁, hpar₂, h₁, hn₂⟩ := hcycle A hconn hpos
      have hnlow : n ∈ M.lemma127Low A n n₁ h₁ :=
        M.lemma127_descendants_subset_low A n n₁ h₁
          (M.lemma127_self_mem_descendants hn)
      have hhigh₁ : n₁ ∈ M.lemma127High A n n₁ h₁ :=
        M.lemma127_mem_high_self A n n₁ h₁
      have hcover := M.lemma127_low_union_high A n n₁ h₁
      have hdisj := M.lemma127_disjoint_low_high A n n₁ h₁
      have hconnlow := M.lemma127_isConnectedIn_low hconn hn h₁
      have hconnhigh := M.lemma127_isConnectedIn_high A n n₁ h₁
      obtain ⟨b₁, hb₁p, hb₁c⟩ :=
        (hbond.parent_iff_exists_bondEdge n₁ n).mp hpar₁
      obtain ⟨b₂, hb₂p, hb₂c⟩ :=
        (hbond.parent_iff_exists_bondEdge n₂ n).mp hpar₂
      have hbne : b₁ ≠ b₂ := by
        intro hEq
        exact hne (hb₁p.trans (by rw [hEq]; exact hb₂p.symm))
      have hbonds := M.lemma127_bondNumberWithin_add_two_le hbond hcover hdisj
        hbne (hb₁p ▸ hhigh₁) (hb₁c ▸ hnlow) (hb₂p ▸ hn₂) (hb₂c ▸ hnlow)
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

The conclusion is the structure `RawIncidence.TreeSplitting` of
`Boltzmann.Molecule.Cutting.RefinedLayers`: its `index` is the index `k`, its
`index_pos` and `index_le` are `1 <= k <= Gamma + 1`, its `forest` field is
clause (i) and its `no_parent_upward` field is clause (ii); the subsets are
pairwise disjoint and cover `M` by `TreeSplitting.disjoint_fibers` and
`TreeSplitting.biUnion_fibers`.

The only unproved input is `lemma127HasLowestCycleAtom`. -/
theorem lemma127 (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (hcycle : M.lemma127HasLowestCycleAtom hbond) (gamma : ℕ)
    {A : Finset M.Atom} (hconn : M.lemma127IsConnectedIn A)
    (hrho : M.recollisionNumber hbond A ≤ (gamma : ℤ)) :
    Nonempty (M.TreeSplitting hbond A gamma) :=
  M.lemma127_nonempty_treeSplitting hbond hcycle gamma A hconn hrho

/-- **Lemma 12.7**: the number of thin layers the lemma produces, "at most
`Gamma + 1` disjoint subsets `M^(k)` for `1 <= k <= gamma <= Gamma + 1`". -/
def lemma127ThinLayerCount (gamma : ℕ) : ℕ := gamma + 1

/-- The index of every atom in a splitting produced by Lemma 12.7 lies between
`1` and `lemma127ThinLayerCount Gamma`. -/
theorem lemma127_index_mem_range (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {A : Finset M.Atom} {gamma : ℕ}
    (s : M.TreeSplitting hbond A gamma) {a : M.Atom} (ha : a ∈ A) :
    1 ≤ s.index a ∧ s.index a ≤ lemma127ThinLayerCount gamma :=
  ⟨s.index_pos a ha, s.index_le a ha⟩

end RawIncidence

end Boltzmann.Molecule
