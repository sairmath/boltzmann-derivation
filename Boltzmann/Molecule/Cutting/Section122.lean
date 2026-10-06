module

public import Boltzmann.Molecule.Cutting.RefinedLayers
public import Boltzmann.Molecule.Cutting.RunHistory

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
  cycle-extraction input `lemma127HasLowestCycleAtom`; the same induction
  carries the connectedness of every thin layer, so the printed clause (i),
  "each `M^(k)` is a tree", is delivered in full by `fcn_lemma127_tree`;
* the two sub-cases of Lemma 12.6 (printed page 135) with the time estimate
  that makes the `{3}` molecule of the second sub-case good, and the split of a
  `{33A}` molecule into a `{3}` and a `{2}` molecule;
* the statement of Proposition 12.9(1)-(4) (printed page 137) as the structure
  `LayerData.Refinement.proposition129Counts`, together with the printed
  corollary of its clause (2), "in particular Lemma 12.7 is applicable in
  Definition 12.8", which is proved from Lemma 12.7 above, and the bound
  `#cyc.comp(A) <= rho(A)` that is the counting input to Proposition
  12.9(1)-(2);
* the statement of Proposition 12.10 (printed page 139) as the structure
  `proposition1210Conclusion`, its two clauses `#{33B} = #{44} = 0` proved
  along any execution of UP, and `#cyc.comp(MU) = 0` from its hypothesis (i);
* every exceptional count, operation cost and sub-case count these results
  introduce, as named quantities: `lemma126SubCaseCount`,
  `lemma126ExceptionBound`, `lemma127ThinLayerCount`,
  `proposition129ThinLayerCount`, `proposition129DeletedBound`,
  `proposition129ComponentRankBound`, `proposition129ThinComponentBound`,
  `proposition129LinesPerDeletedAtom`, `proposition129ExceptionBoundSeven`,
  `proposition129SingleLineDrop`, `proposition129ExceptionBoundEight` and
  `proposition1210ComponentsPerThirtyThreeA`.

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
  Proposition 12.10, and the cutting-sequence case analysis of Lemma 12.6
  (which atom of `{n, n'}` is cut first, and the final `{33B}` contradiction).
-/

@[expose] public section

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

/-- The connectedness predicate `RawIncidence.fcnIsConnectedIn` of
`Boltzmann.Molecule.Cutting.RefinedLayers`, which the `fibers_connected` field
of `RawIncidence.TreeSplitting` uses, is this very predicate; the two are
definitionally equal and are interchangeable everywhere below. -/
theorem fcn_isConnectedIn_iff_lemma127 (M : RawIncidence)
    (A : Finset M.Atom) :
    M.fcnIsConnectedIn A ↔ M.lemma127IsConnectedIn A :=
  Iff.rfl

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
  fibers_connected := s.fibers_connected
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
n2)` is not carried out here; it is this named predicate, and the theorems
below take it as an explicit hypothesis.  It is a statement about all connected
atom sets because the printed proof applies it again to `M_high` and `M_low`.

WARNING, AND WHERE THE REAL STATEMENT LIVES.  Read with `n1 != n2`, this
predicate is FALSE.  Take `A = {n, n1}` joined by two distinct bonds from `n1`
to `n`: then `A` is connected and `rho(A) = 2 - 2 + 1 = 1 > 0`, yet no atom of
`A` has two DISTINCT parents.  That configuration is an elementary recollision,
which nothing in the certificates of Definition 3.1 excludes.  The printed
proof never uses the distinctness of the two ATOMS; it uses only the
distinctness of the two BONDS, at "since there are at least two bonds between
M_high and M_low ... |B| >= |B_high| + |B_low| + 2", which is what
`lemma127_bondNumberWithin_add_two_le` below consumes.

That bond-level reading is PROVED, unconditionally, as
`RawIncidence.cyc127CycleAtBond` and `RawIncidence.cyc127_cycleAtBond` in
`Boltzmann.Molecule.Cutting.Lemma127Cycle`, and Lemma 12.7 itself is proved
there with no unproved input at all, as `RawIncidence.cyc127_lemma127`.  That
module also discharges this predicate verbatim, under the extra hypothesis
`cyc127NoDoubleBond` which the counterexample above shows to be necessary.
Prefer `cyc127_lemma127` to `lemma127` below. -/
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
        (TreeSplitting.ofForest M hbond hzero hconn) (Nat.zero_le k)⟩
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
`index_pos` and `index_le` are `1 <= k <= Gamma + 1`, its `forest` and
`fibers_connected` fields are together clause (i), "each `M^(k)` is a tree",
and its `no_parent_upward` field is clause (ii); the subsets are pairwise
disjoint and cover `M` by `TreeSplitting.disjoint_fibers` and
`TreeSplitting.biUnion_fibers`.  Clause (i) in the printed words is
`fcn_lemma127_tree` just below.

The only unproved input is `lemma127HasLowestCycleAtom`. -/
theorem lemma127 (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (hcycle : M.lemma127HasLowestCycleAtom hbond) (gamma : ℕ)
    {A : Finset M.Atom} (hconn : M.lemma127IsConnectedIn A)
    (hrho : M.recollisionNumber hbond A ≤ (gamma : ℤ)) :
    Nonempty (M.TreeSplitting hbond A gamma) :=
  M.lemma127_nonempty_treeSplitting hbond hcycle gamma A hconn hrho

/-- **Lemma 12.7(i)**, printed page 136, verbatim: "each `M^(k)` is a tree".

For every splitting produced by `lemma127` -- indeed for every
`RawIncidence.TreeSplitting` at all, since the `fibers_connected` field is
carried through `TreeSplitting.ofForest`, `TreeSplitting.glue`,
`lemma127TreeSplittingMono` and `lemma127TreeSplittingCongr` -- each subset
`M^(k) = {a in A : k(a) = k}` with `1 <= k <= Gamma + 1` is connected and has
circuit rank zero.  That conjunction is the printed "tree", and it is
`RawIncidence.fcnIsTreeIn` of `Boltzmann.Molecule.Cutting.RefinedLayers`. -/
theorem fcn_lemma127_tree (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {gamma : ℕ}
    (s : M.TreeSplitting hbond A gamma) {k : ℕ} (hk : 1 ≤ k)
    (hk' : k ≤ gamma + 1) :
    M.IsForestIn hbond (A.filter fun a => s.index a = k) ∧
      M.lemma127IsConnectedIn (A.filter fun a => s.index a = k) :=
  s.fcn_isTreeIn_fiber hk hk'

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

/-! ## Lemma 12.6: the two sub-cases -/

/-- **Lemma 12.6**, printed page 135, verbatim:

> "For each `{33A}` molecule `{n, n'}` obtained in any cutting sequence after
> any deletion of O-atoms, if the atom pair `{n, n'}` is not primitive in `M`
> before any operation, then by splitting into 2 sub-cases, we can either make
> this `{33A}` molecule good, or cut it into a good `{3}` and a normal `{2}`
> molecule."

This is the conclusion as a predicate on the piece.  The first disjunct is
"make this `{33A}` molecule good", Definition 9.4(3b).  The second is "cut it
into a good `{3}` and a normal `{2}` molecule": one atom `m` of the pair is cut
as free, giving a `{3}` molecule that is good by Definition 9.4(3a), and the
other atom `n` is then a `{2}` molecule, which is normal by Definition
9.4(1a). -/
def lemma126Outcome (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  M.GoodThirtyThreeA S A D ∨
    ∃ m n : M.Atom, m ≠ n ∧ A = {m, n} ∧
      M.GoodThree S {m} D ∧ M.PieceIsTwoAt (S.erase m) {n} n

/-- Lemma 12.6: the number of sub-cases, "by splitting into 2 sub-cases". -/
def lemma126SubCaseCount : ℕ := 2

/-- The first sub-case of the proof of Lemma 12.6, printed page 135:
"(i) `|t_n - t_n'| >= e^v`". -/
def lemma126CaseOne (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (n n' : M.Atom) : Prop :=
  D.epsUpsilon ≤ |D.t n - D.t n'|

/-- The second sub-case of the proof of Lemma 12.6, printed page 135:
"(ii) `|t_n - t_n'| <= e^v`". -/
def lemma126CaseTwo (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (n n' : M.Atom) : Prop :=
  |D.t n - D.t n'| ≤ D.epsUpsilon

/-- The splitting of Lemma 12.6 really has only the two printed sub-cases:
they are exhaustive, so `lemma126SubCaseCount` sub-cases suffice. -/
theorem lemma126_cases_exhaustive (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (n n' : M.Atom) :
    M.lemma126CaseOne D n n' ∨ M.lemma126CaseTwo D n n' :=
  (le_total D.epsUpsilon |D.t n - D.t n'|).imp id id

/-- **Lemma 12.6, sub-case (i)**, printed page 135, verbatim:

> "In case (i) the `{n, n'}` is already good by Definition 9.4"

This is Definition 9.4(3b)'s third alternative.  The `{33A}` half of the
conclusion holds, so the lemma's conclusion holds. -/
theorem lemma126_outcome_of_caseOne (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n n' : M.Atom} {d : ℕ} (D : M.SplittingData d)
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n ≠ n') (hA : A = {n, n'})
    (hdeg : M.pieceDegree S A n = 3) (hdeg' : M.pieceDegree S A n' = 3)
    (hcase : M.lemma126CaseOne D n n') : M.lemma126Outcome S A D :=
  Or.inl (M.goodThirtyThreeA_of_time_gap htop hbottom D h33A hne hA hdeg hdeg'
    hcase)

/-- **Lemma 12.6, sub-case (ii)**, printed page 135, verbatim:

> "Now we may cut either `n` or `n'` from `{n, n'}` as a `{3}` molecule such
> that the remaining atom becomes a `{2}` molecule (one of the two choices must
> be possible due to the definition of `{33A}` molecules)"

The existence of such a choice is exactly Definition 8.11's `{33A}` clause. -/
theorem lemma126_exists_two_after_cut (M : RawIncidence) {S A : Finset M.Atom}
    (h : M.PieceIsThirtyThreeA S A) :
    ∃ m n : M.Atom, m ≠ n ∧ A = {m, n} ∧ M.PieceIsTwo (S.erase m) {n} := by
  obtain ⟨_, m, n, hne, hA, htwo⟩ := h
  exact ⟨m, n, hne, hA, ⟨n, rfl, htwo⟩⟩

/-- **Lemma 12.6, sub-case (ii)**, the time estimate, printed page 135,
verbatim:

> "due to the ov-child relations we have
>   `t_n >= t_r >= t_q1 >= ... >= t_qr+1 = t_n'`,
> in particular `|t_n - t_n'| <= e^v` implies that
>   `|t_n - t_r| <= e^v`,   `|t_n' - t_r| <= e^v`."

The chain of ov-child relations is `RawIncidence.precedes_of_hasCOvChain` of
`Boltzmann.Molecule.Cutting.RefinedLayers`; here `hmono` is the statement that
the time variable of Definition 7.3(1) decreases along the order of Definition
3.5(2), and `r` is the intermediate atom of the printed chain. -/
theorem lemma126_time_gaps (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (hmono : ∀ a b : M.Atom, M.Precedes a b → D.t a ≤ D.t b)
    {n n' r : M.Atom} (hrn : M.Precedes r n) (hn'r : M.Precedes n' r)
    (hcase : M.lemma126CaseTwo D n n') :
    |D.t n - D.t r| ≤ D.epsUpsilon ∧ |D.t n' - D.t r| ≤ D.epsUpsilon := by
  have hlow : D.t n' ≤ D.t r := hmono n' r hn'r
  have hhigh : D.t r ≤ D.t n := hmono r n hrn
  have hpos : (0 : ℝ) ≤ D.epsUpsilon := le_of_lt D.epsUpsilon_pos
  have hgap : |D.t n - D.t n'| ≤ D.epsUpsilon := hcase
  constructor
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_trans (neg_nonpos_of_nonneg hpos) (sub_nonneg.mpr hhigh)
    · exact le_trans (le_trans (sub_le_sub_left hlow (D.t n))
        (le_abs_self _)) hgap
  · refine abs_le.mpr ⟨?_, ?_⟩
    · refine neg_le.mpr ?_
      rw [neg_sub]
      exact le_trans (le_trans (sub_le_sub_right hhigh (D.t n'))
        (le_abs_self _)) hgap
    · exact le_trans (sub_nonpos.mpr hlow) hpos

/-- **Lemma 12.6, sub-case (ii)**, printed page 135, verbatim:

> "then this `{3}` molecule will be good by Definition 9.4"

This is Definition 9.4(3a)'s first alternative `|t_n - t_n'| <= e^v`, with the
prior atom of the printed proof being the already cut atom `r`. -/
theorem lemma126_goodThree_of_prior_time_gap (M : RawIncidence)
    {S : Finset M.Atom} {m r : M.Atom} {d : ℕ} (D : M.SplittingData d)
    (hdeg : M.pieceDegree S {m} m = 3) {p₁ : M.Port}
    (hp₁ : M.PieceFixedEndAt S {m} m p₁) (hprior : M.PriorAtom D {m} r)
    (htime : |D.t m - D.t r| ≤ D.epsUpsilon) : M.GoodThree S {m} D :=
  ⟨m, rfl, hdeg, p₁, hp₁, Or.inl ⟨r, hprior, htime⟩⟩

/-- **Lemma 12.6, sub-case (ii)**: assembling the good `{3}` molecule and the
normal `{2}` molecule into the conclusion of the lemma. -/
theorem lemma126_outcome_of_caseTwo (M : RawIncidence) {S A : Finset M.Atom}
    {d : ℕ} (D : M.SplittingData d) {m n : M.Atom} (hne : m ≠ n)
    (hA : A = {m, n}) (hgood : M.GoodThree S {m} D)
    (htwo : M.PieceIsTwoAt (S.erase m) {n} n) : M.lemma126Outcome S A D :=
  Or.inr ⟨m, n, hne, hA, hgood, htwo⟩

/-- **Reduction 1**, printed page 135, verbatim:

> "With Propositions 12.3 and 12.5 and Lemma 12.6 proved, from now on, we may
> always assume in Proposition 9.7 that `|H| <= (C12*)^(-1) rho` and the number
> of disjoint strongly degenerate primitive pairs is at most
> `(C12*)^(-1) rho`.
>   Using also Lemma 12.6, we see that each `{33A}` molecule must be good with
> at most `(C12*)^(-1) rho` exceptions (these exceptions are when the
> corresponding atom pair is both strongly degenerate and primitive; if it is
> not strongly degenerate then we get a good molecule by Definition 9.4, if it
> is not primitive we get a good molecule by Lemma 12.6)."

The exceptional count Lemma 12.6 leaves is the number of disjoint strongly
degenerate primitive pairs, bounded by `(C12*)^(-1) rho`.  The constant `C12*`
and the parameter `rho` are the analytic parameters of Proposition 9.7, so the
bound is recorded here as a quantity depending on them. -/
noncomputable def lemma126ExceptionBound (cTwelve rho : ℝ) : ℝ :=
  cTwelve⁻¹ * rho

/-- Reduction 1 is an assumption on the molecule, not a theorem: it says that
the number of disjoint strongly degenerate primitive pairs is at most
`lemma126ExceptionBound C12* rho`, which is exactly the number of `{33A}`
molecules Lemma 12.6 may fail to make good. -/
def lemma126ReductionOne (cTwelve rho : ℝ) (pairs absH : ℝ) : Prop :=
  absH ≤ lemma126ExceptionBound cTwelve rho ∧
    pairs ≤ lemma126ExceptionBound cTwelve rho

/-! ## Proposition 12.9(1)-(2): cyclic components and the circuit rank -/

/-- Every bond component of a selected atom set is itself connected, hence has
exactly one component. -/
theorem proposition129_bondComponentNumber_componentOfClass (M : RawIncidence)
    (A : Finset M.Atom) (c : M.BondComponent A) :
    M.bondComponentNumber (M.componentOfClass A c) = 1 := by
  classical
  refine M.lemma127_bondComponentNumber_eq_one
    (M.lemma127_isConnectedIn_componentOfClass A c)
    (a := (Quotient.out c : M.AtomIn A).1) ?_
  refine (M.mem_componentOfClass A c _).mpr ⟨(Quotient.out c).2, ?_⟩
  exact Quotient.out_eq c

/-- **The counting input to Proposition 12.9(1)-(2)**, printed page 138,
verbatim:

> "Note first that the number of cyclic clusters in `M_l'` does not exceed
> `R_l'` (because each cyclic cluster contributes one to the value of
> `rho(M_l')`)."

and, printed page 138, for clause (2):

> "(2) follows from the fact that each component contains only one cyclic
> cluster (the other clusters are trees and do not add to the `rho` value, and
> joining the clusters by O-atoms also does not increase the `rho` value)."

Stated for bond components rather than for the clusters of Definition 3.11,
which this development does not have: the atoms and the bonds of a selected
set are partitioned by its components, each component has exactly one
component, so the circuit rank of the set is the sum of the circuit ranks of
its components; a cyclic component contributes at least one and no component
contributes a negative amount. -/
theorem proposition129_cyclicComponentNumber_le_recollisionNumber
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom) :
    (M.cyclicComponentNumber hbond A : ℤ) ≤ M.recollisionNumber hbond A := by
  classical
  have hone := M.proposition129_bondComponentNumber_componentOfClass A
  have hdisjA : ∀ c c' : M.BondComponent A, c ≠ c' →
      Disjoint (M.componentOfClass A c) (M.componentOfClass A c') := by
    intro c c' hne
    refine Finset.disjoint_left.mpr ?_
    intro a hac hac'
    obtain ⟨_, hc⟩ := (M.mem_componentOfClass A c a).mp hac
    obtain ⟨_, hc'⟩ := (M.mem_componentOfClass A c' a).mp hac'
    exact hne (hc.symm.trans hc')
  have hcardA : A.card =
      ∑ c : M.BondComponent A, (M.componentOfClass A c).card := by
    have hunion : A = Finset.univ.biUnion
        (fun c : M.BondComponent A => M.componentOfClass A c) := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro ha
        exact ⟨M.atomBondComponent A ⟨a, ha⟩,
          (M.mem_componentOfClass A _ a).mpr ⟨ha, rfl⟩⟩
      · rintro ⟨c, hc⟩
        exact M.componentOfClass_subset A c hc
    conv_lhs => rw [hunion]
    exact Finset.card_biUnion fun c _ c' _ hne => hdisjA c c' hne
  have hcardB : (M.bondsWithin hbond A).card =
      ∑ c : M.BondComponent A,
        (M.bondsWithin hbond (M.componentOfClass A c)).card := by
    have hunion : M.bondsWithin hbond A = Finset.univ.biUnion
        (fun c : M.BondComponent A =>
          M.bondsWithin hbond (M.componentOfClass A c)) := by
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hb
        rw [M.mem_bondsWithin] at hb
        have hadj : M.BondAdjacent (hbond.parentAtom b) (hbond.childAtom b) :=
          Or.inl ((hbond.parent_iff_exists_bondEdge _ _).mpr ⟨b, rfl, rfl⟩)
        refine ⟨M.atomBondComponent A ⟨hbond.parentAtom b, hb.1⟩, ?_⟩
        rw [M.mem_bondsWithin]
        refine ⟨(M.mem_componentOfClass A _ _).mpr ⟨hb.1, rfl⟩, ?_⟩
        refine (M.mem_componentOfClass A _ _).mpr ⟨hb.2, ?_⟩
        exact (M.bondComponentMk_eq_iff A ⟨hbond.childAtom b, hb.2⟩
          ⟨hbond.parentAtom b, hb.1⟩).mpr
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj))
      · rintro ⟨c, hc⟩
        rw [M.mem_bondsWithin] at hc ⊢
        exact ⟨M.componentOfClass_subset A c hc.1,
          M.componentOfClass_subset A c hc.2⟩
    conv_lhs => rw [hunion]
    refine Finset.card_biUnion fun c _ c' _ hne => ?_
    refine Finset.disjoint_left.mpr ?_
    intro b hb hb'
    rw [M.mem_bondsWithin] at hb hb'
    exact (Finset.disjoint_left.mp (hdisjA c c' hne) hb.1) hb'.1
  have hpoint : ∀ c : M.BondComponent A,
      (M.componentOfClass A c).card +
          (if M.IsCyclic hbond (M.componentOfClass A c) then 1 else 0) ≤
        (M.bondsWithin hbond (M.componentOfClass A c)).card + 1 := by
    intro c
    have hnn := M.recollisionNumber_nonneg hbond (M.componentOfClass A c)
    rw [M.recollisionNumber_eq_card_excess hbond _] at hnn
    unfold bondNumberWithin at hnn
    rw [hone c] at hnn
    by_cases hcyc : M.IsCyclic hbond (M.componentOfClass A c)
    · have hpos : 0 < M.recollisionNumber hbond (M.componentOfClass A c) := hcyc
      rw [M.recollisionNumber_eq_card_excess hbond _] at hpos
      unfold bondNumberWithin at hpos
      rw [hone c] at hpos
      rw [ite_eq_left hcyc]
      omega
    · rw [ite_eq_right hcyc]
      omega
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hpoint c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hcardA, ← hcardB,
    ← Finset.card_filter] at hsum
  have hconst : ∑ _c : M.BondComponent A, 1 = M.bondComponentNumber A := by
    unfold bondComponentNumber
    simp
  rw [hconst] at hsum
  have hcyccard : M.cyclicComponentNumber hbond A =
      (Finset.univ.filter fun c : M.BondComponent A =>
        M.IsCyclic hbond (M.componentOfClass A c)).card := by
    unfold cyclicComponentNumber
    congr 1
  rw [M.recollisionNumber_eq_card_excess hbond A, hcyccard]
  unfold bondNumberWithin
  omega

/-! ## Proposition 12.10 -/

/-- **Proposition 12.10**, printed page 139, verbatim:

> "Clearly each `{33A}` molecule can be so obtained by at most 4 components (as
> each particle line can intersect at most one component of `MD`, see Remark
> 10.5), so we get `#{33A} >= #cyc.comp(MD)/4`."

The number of components of `MD` that one `{33A}` molecule can account for. -/
def proposition1210ComponentsPerThirtyThreeA : ℕ := 4

/-- **Proposition 12.10**, printed page 139, verbatim:

> "Suppose `M` is a full molecule divided into two subsets `MU` and `MD`, such
> that (i) `MU` is a forest, and (ii) no atom in `MD` is parent of atom in
> `MU`.  Define `#comp(M)` to be the number of components of `M`, and define
> `#cyc.comp(MD)` to be the number of components of `MD` that contains a cycle
> within this component.  Then, see Figure 48, after applying the algorithm UP,
> we have that `#{33B} = #{44} = 0`, and
>   `#{4} <= #comp(M)`,    and    `#{33A} >= #cyc.comp(MD)/4`."      (12.13)

The hypotheses are the structure `RawIncidence.UpDownSplit` of
`Boltzmann.Molecule.Cutting.RefinedLayers`.  This structure is the conclusion
(12.13), as a statement about the four counts produced by an execution of UP.
The division by `4` is cleared: `#{33A} >= #cyc.comp(MD)/4` is recorded as
`#cyc.comp(MD) <= 4 * #{33A}`, which is what the printed proof establishes
("each `{33A}` molecule can be so obtained by at most 4 components").

The first two clauses are proved below along any execution of UP; the last two
are NOT proved: `#{4} <= #comp(M)` is the counting half of Proposition 12.2(2),
and `#cyc.comp(MD) <= 4 * #{33A}` rests on a cycle-extraction argument ("choose
a cycle `theta` within `A` ... let `n` be the one among these endpoints that is
cut after all the other endpoints") and on Remark 10.5, neither of which is
available here.

NO MODULE BUILDS THIS RECORD.  `Boltzmann.Molecule.Cutting.Proposition1210`
delivers Proposition 12.10 WITHOUT its `#{33A}` bound: its `p1210_conclusion`
states exhaustiveness of an indexed execution, `#{33B} = 0`, `#{44} = 0` and
`#{4} <= #comp(M)`, and deliberately does not assemble this structure, because
the fourth field would have to be supplied as a hypothesis of the very theorem
that claims it.  The record is kept as the statement of (12.13) for a future
worker; it is not evidence that (12.13) holds. -/
structure proposition1210Conclusion (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (down : Finset M.Atom)
    (countThirtyThreeB countFortyFour countFour countThirtyThreeA : ℕ) :
    Prop where
  /-- "`#{33B} = 0`". -/
  thirtyThreeB_eq_zero : countThirtyThreeB = 0
  /-- "`#{44} = 0`". -/
  fortyFour_eq_zero : countFortyFour = 0
  /-- "`#{4} <= #comp(M)`". -/
  four_le_componentNumber : countFour ≤ M.bondComponentNumber M.atomFinset
  /-- "`#{33A} >= #cyc.comp(MD)/4`", cleared of the division. -/
  cyclicComponentNumber_le : M.cyclicComponentNumber hbond down ≤
    proposition1210ComponentsPerThirtyThreeA * countThirtyThreeA

/-- **Proposition 12.10, `#{44} = 0`**, printed page 139:

> "The statements about `#{33B}`, `#{44}` and `#{4}` already follow from
> Proposition 12.2."

No piece cut at any step reachable from a state carrying the invariants is a
`{44}` molecule. -/
theorem proposition1210_not_pieceIsFortyFour (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st st₀ : UpState M} {A : Finset M.Atom} {st₀' : UpState M}
    (hrun : M.UpRun st st₀) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hstep : M.UpStep st₀ A st₀')
    (hA : A.Nonempty) : ¬ M.PieceIsFortyFour st₀.remaining A := by
  obtain ⟨hinv₀, hmono₀⟩ :=
    M.upRun_invariants hpath hacyclic hreg htop hbottom hrun hinv hmono
  exact M.upStep_not_pieceIsFortyFour hpath hacyclic hreg htop hbottom h104
    hstep hinv₀ hmono₀ hA

/-- **Proposition 12.10, `#{33B} = 0`**, printed page 139.  No piece cut at any
step reachable from a state carrying the invariants is a `{33B}` molecule. -/
theorem proposition1210_not_pieceIsThirtyThreeB (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st st₀ : UpState M} {A : Finset M.Atom} {st₀' : UpState M}
    (hrun : M.UpRun st st₀) (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st) (hstep : M.UpStep st₀ A st₀')
    (hA : A.Nonempty) : ¬ M.PieceIsThirtyThreeB st₀.remaining A := by
  obtain ⟨hinv₀, hmono₀⟩ :=
    M.upRun_invariants hpath hacyclic hreg htop hbottom hrun hinv hmono
  exact M.upStep_not_pieceIsThirtyThreeB hpath hacyclic hreg htop hbottom h104
    hstep hinv₀ hmono₀ hA

/-- A forest has no cyclic component.  This is Proposition 12.10's hypothesis
(i) "`MU` is a forest" in the form the count `#cyc.comp` uses: all the cyclic
components of `M` that the proof has to account for lie in `MD`. -/
theorem proposition1210_cyclicComponentNumber_eq_zero_of_isForestIn
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (h : M.IsForestIn hbond A) :
    M.cyclicComponentNumber hbond A = 0 := by
  have hle :=
    M.proposition129_cyclicComponentNumber_le_recollisionNumber hbond A
  unfold IsForestIn at h
  rw [h] at hle
  omega

/-- Proposition 12.10 for the upper half of an `UpDownSplit`: hypothesis (i)
forces `#cyc.comp(MU) = 0`. -/
theorem proposition1210_cyclicComponentNumber_up_eq_zero (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.UpDownSplit hbond up down) :
    M.cyclicComponentNumber hbond up = 0 :=
  M.proposition1210_cyclicComponentNumber_eq_zero_of_isForestIn hbond
    h.upIsForest

/-- Proposition 12.10's count `#cyc.comp(MD)` is bounded by the circuit rank of
`MD`.  This is the quantitative form in which the lower bound on `#{33A}` is
used in the proof of Proposition 12.11. -/
theorem proposition1210_cyclicComponentNumber_down_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (down : Finset M.Atom) :
    (M.cyclicComponentNumber hbond down : ℤ) ≤
      M.recollisionNumber hbond down :=
  M.proposition129_cyclicComponentNumber_le_recollisionNumber hbond down

/-! ## The counts of Proposition 12.9 and Definition 12.8 -/

/-- **Definition 12.8**, printed page 137: "the atoms in `M~_l'` are divided
into at most `Gamma + 2` disjoint subsets, each of them indicated by a refined
layer number".  The thin layers of one original layer are indexed by
`0, 1, ..., Gamma + 1`. -/
def proposition129ThinLayerCount (gamma : ℕ) : ℕ := gamma + 2

/-- Definition 12.8 uses one more thin layer than Lemma 12.7 produces, namely
the special thin layer `(l', 0)` of Definition 12.8(1). -/
theorem proposition129_thinLayerCount_eq (gamma : ℕ) :
    proposition129ThinLayerCount gamma = lemma127ThinLayerCount gamma + 1 :=
  rfl

/-- **Proposition 12.9(1)**, printed page 137: "The number of O-atoms deleted
in the process is at most `R_l' := rho(M_l')`." -/
def proposition129DeletedBound (rhoLayer : ℕ) : ℕ := rhoLayer

/-- **Proposition 12.9(2)**, printed page 137: "each component `Q` of `M_l'`
that contains a cyclic cluster satisfies `rho(Q) <= Gamma`". -/
def proposition129ComponentRankBound (gamma : ℕ) : ℕ := gamma

/-- **Proposition 12.9(3)**, printed page 137: each `M~_(l',k)` with
`1 <= k <= Gamma + 1` "has at most `R_l'` connected components". -/
def proposition129ThinComponentBound (rhoLayer : ℕ) : ℕ := rhoLayer

/-- **Proposition 12.9(7)**, printed page 138, verbatim: "The only exceptions
are those containing one of the deleted O-atoms, but the number of these
particle lines is at most `2 R_l'` as each O-atom belongs to at most two
particle lines." -/
def proposition129LinesPerDeletedAtom : ℕ := 2

/-- **Proposition 12.9(7)**, printed page 137: "With at most `2 R_l'`
exceptions, for each particle line `p` in `p(M_l')` ..." -/
def proposition129ExceptionBoundSeven (rhoLayer : ℕ) : ℕ := 2 * rhoLayer

/-- The bound of Proposition 12.9(7) is exactly "two particle lines per deleted
O-atom" times the bound of Proposition 12.9(1). -/
theorem proposition129_exceptionBoundSeven_eq (rhoLayer : ℕ) :
    proposition129ExceptionBoundSeven rhoLayer =
      proposition129LinesPerDeletedAtom *
        proposition129DeletedBound rhoLayer :=
  rfl

/-- **Proposition 12.9(8)**, printed page 138, verbatim: "adding back one
O-atom at most reduces the number of single particle lines by 2". -/
def proposition129SingleLineDrop : ℕ := 2

/-- **Proposition 12.9(8)**, printed page 138: "Recall `R = sum over l' of
R_l'`.  For each `l' < l`, with at most `2R` exceptions ..." -/
def proposition129ExceptionBoundEight (bigR : ℕ) : ℕ := 2 * bigR

/-- The bound of Proposition 12.9(8) is "two single particle lines per O-atom
added back" times the total number `R` of deleted O-atoms. -/
theorem proposition129_exceptionBoundEight_eq (bigR : ℕ) :
    proposition129ExceptionBoundEight bigR =
      proposition129SingleLineDrop * bigR :=
  rfl

end RawIncidence

namespace LayerData

variable {M : RawIncidence}

namespace Refinement

variable {data : LayerData M}

/-! ## Proposition 12.9(1)-(4) -/

/-- **Proposition 12.9(1)-(4)**, printed page 137, verbatim:

> "If we perform the layer refining for `l'` as in Definition 12.8, then
>   (1) The number of O-atoms deleted in the process is at most
>       `R_l' := rho(M_l')`.
>   (2) After deleting the O-atoms, each component `Q` of `M_l'` that contains
>       a cyclic cluster satisfies `rho(Q) <= Gamma`, in particular Lemma 12.7
>       is applicable in Definition 12.8.
>   (3) Each `M~_(l',k)` (where `1 <= k <= Gamma + 1`) is a forest, and has at
>       most `R_l'` connected components.
>   (4) `M~_(l',0)` is a forest, and the number of components of `M~_(l',0)` is
>       not more than the number of components of `M_l'` before refining."

This structure is the conjunction of clauses (1)-(4), with `rhoLayer` standing
for `R_l'` and `gamma` for `Gamma`.  "Component containing a cyclic cluster" is
read as "cyclic component", exactly as in `Refinement` of
`Boltzmann.Molecule.Cutting.RefinedLayers`, because this development does not
carry the cluster decomposition of Definition 3.11; under Proposition 10.4(3)
the two notions agree.

None of the four clauses is proved here: all four are statements about the
deletion process of Definition 12.8(1), which cannot be run without the cluster
decomposition.  What *is* proved, from clause (2), is the printed corollary "in
particular Lemma 12.7 is applicable in Definition 12.8", see
`proposition129_lemma127_applicable` below. -/
structure proposition129Counts (R : data.Refinement)
    (hbond : M.BondOrientationWellFormed) (gamma : ℕ)
    (layer : AtomLayer data.bounds) (rhoLayer : ℕ) : Prop where
  /-- Clause (1). -/
  deleted_card_le :
    R.deleted.card ≤ RawIncidence.proposition129DeletedBound rhoLayer
  /-- Clause (2). -/
  component_rank_le : ∀ (a : M.Atom) (ha : a ∈ R.survivingLayer layer),
    M.IsCyclic hbond (M.componentOfAtomIn (R.survivingLayer layer) ⟨a, ha⟩) →
      M.recollisionNumber hbond
          (M.componentOfAtomIn (R.survivingLayer layer) ⟨a, ha⟩) ≤
        (RawIncidence.proposition129ComponentRankBound gamma : ℤ)
  /-- Clause (3), the forest half, and clause (4), the forest half. -/
  thin_isForest : ∀ k : ℕ, k ≤ gamma + 1 →
    M.IsForestIn hbond (R.atomsAtThin ⟨layer, k⟩)
  /-- Clause (3), the component count. -/
  thin_componentNumber_le : ∀ k : ℕ, 1 ≤ k → k ≤ gamma + 1 →
    M.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
      RawIncidence.proposition129ThinComponentBound rhoLayer
  /-- Clause (4), the component count. -/
  zero_componentNumber_le :
    M.bondComponentNumber (R.atomsAtThin ⟨layer, 0⟩) ≤
      M.bondComponentNumber (data.atomsAt layer)

/-- **Proposition 12.9(2)**, printed page 137: "in particular Lemma 12.7 is
applicable in Definition 12.8".

Given clause (2) and the cycle-extraction input of Lemma 12.7, every cyclic
component of a refined layer really does split into at most `Gamma + 1` thin
layers, which is what Definition 12.8(2) asks for. -/
theorem proposition129_lemma127_applicable (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (hcycle : M.lemma127HasLowestCycleAtom hbond) {data : LayerData M}
    {R : data.Refinement} {gamma : ℕ} {layer : AtomLayer data.bounds}
    {rhoLayer : ℕ} (hc : R.proposition129Counts hbond gamma layer rhoLayer)
    {a : M.Atom} (ha : a ∈ R.survivingLayer layer)
    (hcyclic : M.IsCyclic hbond
      (M.componentOfAtomIn (R.survivingLayer layer) ⟨a, ha⟩)) :
    Nonempty (M.TreeSplitting hbond
      (M.componentOfAtomIn (R.survivingLayer layer) ⟨a, ha⟩) gamma) :=
  M.lemma127 hbond hcycle gamma
    (M.lemma127_isConnectedIn_componentOfAtomIn _ _)
    (hc.component_rank_le a ha hcyclic)

/-- **Proposition 12.9(3)-(4)**: a thin layer has no cyclic component, since it
is a forest. -/
theorem proposition129_cyclicComponentNumber_thin_eq_zero (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {data : LayerData M}
    {R : data.Refinement} {gamma : ℕ} {layer : AtomLayer data.bounds}
    {rhoLayer : ℕ} (hc : R.proposition129Counts hbond gamma layer rhoLayer)
    {k : ℕ} (hk : k ≤ gamma + 1) :
    M.cyclicComponentNumber hbond (R.atomsAtThin ⟨layer, k⟩) = 0 :=
  M.proposition1210_cyclicComponentNumber_eq_zero_of_isForestIn hbond
    (hc.thin_isForest k hk)

end Refinement

end LayerData

end Boltzmann.Molecule
