module

public import Boltzmann.Molecule.Cutting.Cut

/-!
# Definitions 8.9 and 8.10: splitting into sub-cases and operation sequences

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed page 70.

The context for both definitions is Remark 8.8, printed page 70:

> "Remark 8.8.  Note that, deleting O-atoms (Definition 8.1) does not affect
> the correspondence between molecular and physical pictures under topological
> reduction.  However, after cutting, this correspondence will break down, and
> we will only talk in the molecule language afterwards (for example notions
> like `p` will only be referring to particle lines as in Definition 3.1 (2)),
> instead of physical particles."

and the paragraph that introduces splitting, printed page 70:

> "We now discuss the operation of splitting into sub-cases.  This is not an
> operation on the molecule `M` but rather an operation on the domain of
> integration (or equivalently on the support of `Q`) in the integral (7.6).
> In reality, it is used to classify the various degenerate and non-degenerate
> cases witch will require different strategy in the algorithm (cf. Remark
> 9.5)."

> "Definition 8.9.  In splitting, we do not change `M` but split the support of
> `Q` in (7.6) as follows: decompose `1` into finitely many indicator functions
> `1 = ∑_j 1_{S_j}`, and decompose `Q = ∑_j Q 1_{S_j}`.  Each of these terms
> corresponds to a sub-case where we make extra restrictions on the support of
> `Q` provided by the conditions defining `S_j`.  Examples of such defining
> conditions include `|x_e − x_{e′}| ≥ λ` (or oppositely
> `|x_e − x_{e′}| ≤ λ`), `|v_e − v_{e′}| ≥ λ` or `|t_n − t_{n′}| ≥ λ` (or
> opposite) etc., where `(e, e′)` are any two given edges, `(n, n′)` are any
> two given atoms, and `λ` is any given quantity, cf. the definition of good
> molecules in Definition 9.4."

> "Now we define the notion of operation sequences, which are sequences
> consisting of operations of deleting, cutting and splitting:"

> "Definition 8.10 (Operation sequence).  Given a molecule `M` and `Q`, define
> an operation sequence to be a sequence of operations acting on `M` or `Q`,
> such that each one is either cutting a subset of `M` as in Definition 8.3, or
> deleting an O-atom in `M` as in Definition 8.1, or splitting into finitely
> many sub-cases (by decomposing `1` into indicator functions) as in Definition
> 8.9.  We require that all the deletings must occur before all the cuttings
> (splittings can occur anywhere in the sequence).  If an operation sequence
> does not contain splitting, then we call it a cutting sequence."

## What is formalized here

This module is purely syntactic: it is the *operation grammar* of Definition
8.10, not its semantics.  No operation acts on anything here; a cutting only
records the subset `A ⊆ M` it would cut as free, a deleting only records the
O-atom it would delete, and a splitting only records the decomposition of `1`
it would perform.

*Definition 8.9.*  The combinatorial content of "decompose `1` into finitely
many indicator functions `1 = ∑_j 1_{S_j}`" is that the sets `S_j` form a
finite partition of the domain of integration: the sum of the indicators is
the constant function `1`, so every configuration lies in exactly one `S_j`.
Equivalently, and this is the representation chosen here, a splitting is a map
`subCase` from configurations to a finite index type, with
`S_j = subCase ⁻¹' {j}`.  Coverage and disjointness are then *theorems*
(`Splitting.exists_part`, `Splitting.part_unique`,
`Splitting.existsUnique_part`, `Splitting.sum_indicator_eq_one`) rather than
assumed fields, which is why the structure carries the classifying map and not
the family of sets.  The domain of integration itself is left abstract: the
paper's defining conditions (`|x_e − x_{e′}| ≥ λ` and so on) are conditions on
a point of that domain, and nothing below depends on which conditions are used.

*Definition 8.10.*  `Operation` is the three-constructor grammar, an
`OperationSequence` is a list of operations, `DeletionsBeforeCuttings` is the
requirement that all deletings occur before all cuttings, stated directly as a
condition on positions, and `IsCuttingSequence` adds the absence of splittings.
Two clean characterisations of `DeletionsBeforeCuttings` are proved: a pairwise
one (no cutting ever precedes a deleting) and a normal-form one (the sequence
splits as a cutting-free prefix followed by a deleting-free suffix).  That
"splittings can occur anywhere in the sequence" is recorded by
`deletionsBeforeCuttings_insert_splitting`.

Note that Definition 8.10 requires the ordering condition of *every* operation
sequence, a cutting sequence included; `IsCuttingSequence` therefore conjoins
the ordering condition with the absence of splittings, and the absence of
splittings alone does not imply it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}
variable {Config : Type*}

/-! ## Definition 8.9: splitting into sub-cases -/

/-- **Definition 8.9** (splitting into sub-cases), printed page 70.

> "In splitting, we do not change `M` but split the support of `Q` in (7.6) as
> follows: decompose `1` into finitely many indicator functions
> `1 = ∑_j 1_{S_j}`, and decompose `Q = ∑_j Q 1_{S_j}`."

`Config` is the domain of integration of `Q` in (7.6), left abstract: the
paper's defining conditions such as `|x_e − x_{e′}| ≥ λ` are conditions on a
point of that domain and play no combinatorial role.

A decomposition of the constant function `1` into `numCases` indicator
functions is exactly an assignment of one sub-case to every configuration:
the sets are recovered as `S_j = subCase ⁻¹' {j}` by `Splitting.Part`.  Storing
the classifying map rather than the family of sets is what makes the coverage
statement provable instead of assumed. -/
structure Splitting (Config : Type*) where
  /-- The number of sub-cases, that is, the number of indicator functions the
  constant function `1` is decomposed into. -/
  numCases : ℕ
  /-- The sub-case a configuration belongs to. -/
  subCase : Config → Fin numCases

/-- The set `S_j` of Definition 8.9: the configurations that belong to the
`j`-th sub-case of the splitting. -/
def Splitting.Part (s : Splitting Config) (j : Fin s.numCases) (c : Config) :
    Prop :=
  s.subCase c = j

/-- The indicator function `1_{S_j}` of Definition 8.9. -/
def Splitting.indicator (s : Splitting Config) (j : Fin s.numCases)
    (c : Config) : ℕ :=
  if s.subCase c = j then 1 else 0

/-- The indicator of `S_j` is `1` exactly on `S_j`. -/
theorem Splitting.indicator_eq_one_iff (s : Splitting Config)
    (j : Fin s.numCases) (c : Config) :
    s.indicator j c = 1 ↔ s.Part j c := by
  unfold Splitting.indicator Splitting.Part
  by_cases h : s.subCase c = j
  · simp [h]
  · simp [h]

/-- The indicator of `S_j` is `0` exactly off `S_j`. -/
theorem Splitting.indicator_eq_zero_iff (s : Splitting Config)
    (j : Fin s.numCases) (c : Config) :
    s.indicator j c = 0 ↔ ¬ s.Part j c := by
  unfold Splitting.indicator Splitting.Part
  by_cases h : s.subCase c = j
  · simp [h]
  · simp [h]

/-- **Coverage for Definition 8.9.**  Every configuration lies in at least one
sub-case of a splitting.  This is a theorem, not a field of `Splitting`. -/
theorem Splitting.exists_part (s : Splitting Config) (c : Config) :
    ∃ j : Fin s.numCases, s.Part j c :=
  ⟨s.subCase c, rfl⟩

/-- **Disjointness for Definition 8.9.**  A configuration lies in at most one
sub-case of a splitting. -/
theorem Splitting.part_unique (s : Splitting Config) (c : Config)
    {j k : Fin s.numCases} (hj : s.Part j c) (hk : s.Part k c) : j = k :=
  hj.symm.trans hk

/-- **Definition 8.9, combinatorial content.**  Every configuration lies in
exactly one sub-case of a splitting. -/
theorem Splitting.existsUnique_part (s : Splitting Config) (c : Config) :
    ∃! j : Fin s.numCases, s.Part j c :=
  ⟨s.subCase c, rfl, fun _ hk => s.part_unique c hk rfl⟩

/-- **Definition 8.9, the identity `1 = ∑_j 1_{S_j}`.**  At every configuration
the indicator functions of the sub-cases sum to `1`. -/
theorem Splitting.sum_indicator_eq_one (s : Splitting Config) (c : Config) :
    ∑ j : Fin s.numCases, s.indicator j c = 1 := by
  have h : ∑ j : Fin s.numCases, s.indicator j c
      = s.indicator (s.subCase c) c := by
    refine Finset.sum_eq_single (s.subCase c) (fun j _ hj => ?_)
      (fun hmem => absurd (Finset.mem_univ (s.subCase c)) hmem)
    exact (s.indicator_eq_zero_iff j c).2 (fun hp => hj hp.symm)
  rw [h, (s.indicator_eq_one_iff (s.subCase c) c).2 rfl]

/-- A splitting of a nonempty domain of integration has at least one sub-case:
the decomposition `1 = ∑_j 1_{S_j}` cannot be an empty sum. -/
theorem Splitting.numCases_pos (s : Splitting Config) (c : Config) :
    0 < s.numCases :=
  (s.subCase c).pos

/-! ## Definition 8.10: the operation grammar -/

/-- **Definition 8.10** (operation sequence), printed page 70, the grammar of a
single operation.

> "define an operation sequence to be a sequence of operations acting on `M` or
> `Q`, such that each one is either cutting a subset of `M` as in Definition
> 8.3, or deleting an O-atom in `M` as in Definition 8.1, or splitting into
> finitely many sub-cases (by decomposing `1` into indicator functions) as in
> Definition 8.9."

This is syntax only: a `cutting` records the subset it would cut as free, a
`deleting` records the O-atom it would delete together with the proof that the
atom is indeed an O-atom, and a `splitting` records the decomposition of `1` it
would perform.  Nothing here acts on `M` or on `Q`. -/
inductive Operation (M : RawIncidence) (Config : Type*) where
  /-- Cutting the subset `A` as free, and `M \ A` as fixed (Definition 8.3). -/
  | cutting (A : Finset M.Atom) : Operation M Config
  /-- Deleting the O-atom `n` (Definition 8.1). -/
  | deleting (n : M.Atom) (hn : M.atomKind n = AtomKind.O) :
      Operation M Config
  /-- Splitting into finitely many sub-cases (Definition 8.9). -/
  | splitting (s : Splitting Config) : Operation M Config

/-- The operation is a cutting of a subset, as in Definition 8.3. -/
def Operation.IsCutting : Operation M Config → Prop
  | .cutting _ => True
  | .deleting _ _ => False
  | .splitting _ => False

/-- The operation is a deleting of an O-atom, as in Definition 8.1. -/
def Operation.IsDeleting : Operation M Config → Prop
  | .cutting _ => False
  | .deleting _ _ => True
  | .splitting _ => False

/-- The operation is a splitting into sub-cases, as in Definition 8.9. -/
def Operation.IsSplitting : Operation M Config → Prop
  | .cutting _ => False
  | .deleting _ _ => False
  | .splitting _ => True

/-- A cutting is a cutting. -/
theorem Operation.isCutting_cutting (A : Finset M.Atom) :
    (Operation.cutting A : Operation M Config).IsCutting :=
  trivial

/-- A deleting is a deleting. -/
theorem Operation.isDeleting_deleting (n : M.Atom)
    (hn : M.atomKind n = AtomKind.O) :
    (Operation.deleting n hn : Operation M Config).IsDeleting :=
  trivial

/-- A splitting is a splitting. -/
theorem Operation.isSplitting_splitting (s : Splitting Config) :
    (Operation.splitting s : Operation M Config).IsSplitting :=
  trivial

/-- A splitting is not a cutting. -/
theorem Operation.not_isCutting_splitting (s : Splitting Config) :
    ¬ (Operation.splitting s : Operation M Config).IsCutting :=
  fun h => False.elim h

/-- A splitting is not a deleting. -/
theorem Operation.not_isDeleting_splitting (s : Splitting Config) :
    ¬ (Operation.splitting s : Operation M Config).IsDeleting :=
  fun h => False.elim h

/-- No operation is both a cutting and a deleting. -/
theorem Operation.not_isDeleting_of_isCutting {o : Operation M Config}
    (h : o.IsCutting) : ¬ o.IsDeleting := by
  cases o with
  | cutting _ => intro hd; exact False.elim hd
  | deleting _ _ => exact False.elim h
  | splitting _ => exact False.elim h

/-- **Definition 8.10**, printed page 70: an operation sequence is a sequence
of operations, each of which is a cutting, a deleting or a splitting.  The
ordering requirement of Definition 8.10 is `DeletionsBeforeCuttings`, imposed
separately. -/
abbrev OperationSequence (M : RawIncidence) (Config : Type*) :=
  List (Operation M Config)

/-! ## The ordering requirement of Definition 8.10 -/

/-- The sequence contains no cutting. -/
def NoCutting (l : OperationSequence M Config) : Prop :=
  ∀ o ∈ l, ¬ o.IsCutting

/-- The sequence contains no deleting. -/
def NoDeleting (l : OperationSequence M Config) : Prop :=
  ∀ o ∈ l, ¬ o.IsDeleting

/-- The sequence contains no splitting. -/
def NoSplitting (l : OperationSequence M Config) : Prop :=
  ∀ o ∈ l, ¬ o.IsSplitting

/-- **Definition 8.10**, the ordering requirement, printed page 70:

> "We require that all the deletings must occur before all the cuttings
> (splittings can occur anywhere in the sequence)."

Stated directly on positions: whenever position `i` carries a deleting and
position `j` carries a cutting, `i` comes strictly before `j`. -/
def DeletionsBeforeCuttings (l : OperationSequence M Config) : Prop :=
  ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
    (l[i]'hi).IsDeleting → (l[j]'hj).IsCutting → i < j

/-- The pairwise relation "the earlier operation is not a cutting followed by a
later deleting". -/
def NoCuttingThenDeleting (a b : Operation M Config) : Prop :=
  ¬ (a.IsCutting ∧ b.IsDeleting)

/-- If the earlier operation is not a cutting, the pairwise constraint holds. -/
theorem noCuttingThenDeleting_of_not_isCutting {a b : Operation M Config}
    (h : ¬ a.IsCutting) : NoCuttingThenDeleting a b :=
  fun hand => h hand.1

/-- If the later operation is not a deleting, the pairwise constraint holds. -/
theorem noCuttingThenDeleting_of_not_isDeleting {a b : Operation M Config}
    (h : ¬ b.IsDeleting) : NoCuttingThenDeleting a b :=
  fun hand => h hand.2

/-- **The ordering requirement of Definition 8.10, pairwise form.**  All
deletings occur before all cuttings exactly when no cutting appears before any
deleting. -/
theorem deletionsBeforeCuttings_iff_pairwise (l : OperationSequence M Config) :
    DeletionsBeforeCuttings l ↔ l.Pairwise NoCuttingThenDeleting := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij hand
    exact absurd (h j i hj hi hand.2 hand.1) (Nat.not_lt.2 (Nat.le_of_lt hij))
  · intro h i j hi hj hdel hcut
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · subst heq
      exact absurd hdel (Operation.not_isDeleting_of_isCutting hcut)
    · exact absurd ⟨hcut, hdel⟩ (h j i hj hi hgt)

/-- Half of the normal-form characterisation: a sequence in which no cutting
precedes a deleting splits as a cutting-free prefix followed by a
deleting-free suffix. -/
theorem exists_append_of_pairwise (l : OperationSequence M Config) :
    l.Pairwise NoCuttingThenDeleting →
      ∃ l₁ l₂ : OperationSequence M Config,
        l = l₁ ++ l₂ ∧ NoCutting l₁ ∧ NoDeleting l₂ := by
  induction l with
  | nil =>
      intro _
      exact ⟨[], [], rfl, fun o ho => by simp at ho, fun o ho => by simp at ho⟩
  | cons a t ih =>
      intro h
      rw [List.pairwise_cons] at h
      obtain ⟨hcross, htail⟩ := h
      obtain ⟨t₁, t₂, rfl, h₁, h₂⟩ := ih htail
      by_cases hac : a.IsCutting
      · refine ⟨[], a :: (t₁ ++ t₂), rfl, fun o ho => by simp at ho, ?_⟩
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho'
        · exact Operation.not_isDeleting_of_isCutting hac
        · exact fun hd => hcross o ho' ⟨hac, hd⟩
      · refine ⟨a :: t₁, t₂, rfl, ?_, h₂⟩
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho'
        · exact hac
        · exact h₁ o ho'

/-- Half of the normal-form characterisation: a cutting-free prefix followed by
a deleting-free suffix has no cutting preceding a deleting. -/
theorem pairwise_of_noCutting_of_noDeleting
    {l₁ l₂ : OperationSequence M Config} (h₁ : NoCutting l₁)
    (h₂ : NoDeleting l₂) : (l₁ ++ l₂).Pairwise NoCuttingThenDeleting := by
  refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
  · exact List.pairwise_of_forall_mem_list
      (fun a ha _ _ => noCuttingThenDeleting_of_not_isCutting (h₁ a ha))
  · exact List.pairwise_of_forall_mem_list
      (fun _ _ b hb => noCuttingThenDeleting_of_not_isDeleting (h₂ b hb))
  · exact fun a ha _ _ => noCuttingThenDeleting_of_not_isCutting (h₁ a ha)

/-- **The ordering requirement of Definition 8.10, normal form.**  All
deletings occur before all cuttings exactly when the sequence splits as a
cutting-free prefix followed by a deleting-free suffix.  The splitting point is
not unique, which is the precise sense in which "splittings can occur anywhere
in the sequence". -/
theorem deletionsBeforeCuttings_iff_append (l : OperationSequence M Config) :
    DeletionsBeforeCuttings l ↔
      ∃ l₁ l₂ : OperationSequence M Config,
        l = l₁ ++ l₂ ∧ NoCutting l₁ ∧ NoDeleting l₂ := by
  rw [deletionsBeforeCuttings_iff_pairwise]
  refine ⟨exists_append_of_pairwise l, ?_⟩
  rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
  exact pairwise_of_noCutting_of_noDeleting h₁ h₂

/-- The empty sequence satisfies the ordering requirement. -/
theorem deletionsBeforeCuttings_nil :
    DeletionsBeforeCuttings ([] : OperationSequence M Config) := by
  intro i _ hi _ _ _
  exact absurd hi (Nat.not_lt.2 (Nat.zero_le i))

/-- A sequence without cuttings satisfies the ordering requirement. -/
theorem deletionsBeforeCuttings_of_noCutting {l : OperationSequence M Config}
    (h : NoCutting l) : DeletionsBeforeCuttings l :=
  (deletionsBeforeCuttings_iff_append l).2 ⟨l, [], (List.append_nil l).symm, h,
    fun o ho => by simp at ho⟩

/-- A sequence without deletings satisfies the ordering requirement. -/
theorem deletionsBeforeCuttings_of_noDeleting {l : OperationSequence M Config}
    (h : NoDeleting l) : DeletionsBeforeCuttings l :=
  (deletionsBeforeCuttings_iff_append l).2 ⟨[], l, rfl,
    fun o ho => by simp at ho, h⟩

/-- The ordering requirement passes to subsequences. -/
theorem DeletionsBeforeCuttings.sublist {l l' : OperationSequence M Config}
    (h : DeletionsBeforeCuttings l) (hs : List.Sublist l' l) :
    DeletionsBeforeCuttings l' :=
  (deletionsBeforeCuttings_iff_pairwise l').2
    (((deletionsBeforeCuttings_iff_pairwise l).1 h).sublist hs)

/-- **"Splittings can occur anywhere in the sequence."**  Inserting a splitting
at an arbitrary position of a sequence satisfying the ordering requirement
yields a sequence satisfying the ordering requirement. -/
theorem deletionsBeforeCuttings_insert_splitting
    {l₁ l₂ : OperationSequence M Config} (s : Splitting Config)
    (h : DeletionsBeforeCuttings (l₁ ++ l₂)) :
    DeletionsBeforeCuttings (l₁ ++ Operation.splitting s :: l₂) := by
  rw [deletionsBeforeCuttings_iff_pairwise] at h ⊢
  rw [List.pairwise_append] at h
  obtain ⟨h₁, h₂, hcross⟩ := h
  refine List.pairwise_append.2 ⟨h₁, ?_, ?_⟩
  · refine List.pairwise_cons.2 ⟨fun b _ => ?_, h₂⟩
    exact noCuttingThenDeleting_of_not_isCutting
      (Operation.not_isCutting_splitting s)
  · intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact noCuttingThenDeleting_of_not_isDeleting
        (Operation.not_isDeleting_splitting s)
    · exact hcross a ha b hb'

/-! ## Cutting sequences -/

/-- **Definition 8.10**, printed page 70:

> "If an operation sequence does not contain splitting, then we call it a
> cutting sequence."

A cutting sequence is an operation sequence, so it carries the ordering
requirement of Definition 8.10 as well as the absence of splittings. -/
def IsCuttingSequence (l : OperationSequence M Config) : Prop :=
  NoSplitting l ∧ DeletionsBeforeCuttings l

/-- A cutting sequence contains no splitting. -/
theorem IsCuttingSequence.noSplitting {l : OperationSequence M Config}
    (h : IsCuttingSequence l) : NoSplitting l :=
  h.1

/-- A cutting sequence satisfies the ordering requirement of Definition 8.10,
that all deletings occur before all cuttings. -/
theorem IsCuttingSequence.deletionsBeforeCuttings
    {l : OperationSequence M Config} (h : IsCuttingSequence l) :
    DeletionsBeforeCuttings l :=
  h.2

/-- A splitting-free sequence without cuttings is a cutting sequence. -/
theorem isCuttingSequence_of_noSplitting_of_noCutting
    {l : OperationSequence M Config} (hs : NoSplitting l) (hc : NoCutting l) :
    IsCuttingSequence l :=
  ⟨hs, deletionsBeforeCuttings_of_noCutting hc⟩

/-- A splitting-free sequence without deletings is a cutting sequence. -/
theorem isCuttingSequence_of_noSplitting_of_noDeleting
    {l : OperationSequence M Config} (hs : NoSplitting l) (hd : NoDeleting l) :
    IsCuttingSequence l :=
  ⟨hs, deletionsBeforeCuttings_of_noDeleting hd⟩

/-- The empty sequence is a cutting sequence. -/
theorem isCuttingSequence_nil :
    IsCuttingSequence ([] : OperationSequence M Config) :=
  ⟨fun o ho => by simp at ho, deletionsBeforeCuttings_nil⟩

/-- A subsequence of a cutting sequence is a cutting sequence. -/
theorem IsCuttingSequence.sublist {l l' : OperationSequence M Config}
    (h : IsCuttingSequence l) (hs : List.Sublist l' l) :
    IsCuttingSequence l' :=
  ⟨fun o ho => h.1 o (hs.mem ho), h.2.sublist hs⟩

end RawIncidence

end Boltzmann.Molecule
