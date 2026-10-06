module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailSubsets
public import Boltzmann.Statistical.ConfigurationAppend

/-!
# Root-fixed permutations between physical tail subsets

Equation (5.37) compares retained non-root label subsets of the same
cardinality.  This file constructs the exact coordinate permutation needed
for that comparison.  A chosen equivalence between two fixed-cardinality
subsets of `Fin n` is extended to a permutation of `Fin n`; the resulting
permutation is then extended across the block decomposition
`Fin (s + n) = Fin s + Fin n`.  Every root coordinate is fixed pointwise,
and the first tail subset is carried onto the second.

The construction is also transported to the paper's literal one-based
particle labels.  Its action on full configurations is a measurable
equivalence preserving the exact finite product phase volume, so
integrability and integration are invariant under the induced coordinate
change.

The selected subset equivalence is the increasing enumeration, so it is
order preserving on the first subset.  That is a statement about labels and
coordinates only.  This file proves no molecule-level relabeling
certificate: it does not build a `Definition57OrderPreservingNonrootRelabeling`,
whose within-component clause is the repository's formalization of
footnote 8 to Definition 5.7(2c) and ranges over particle lines and a
same-component relation.  It also does not assert that a Penrose operator
term, molecule term, or equation-(5.32) integral is covariant under this
permutation, and it does not collapse the subset sum in equation (5.37).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-! ## A permutation between two fixed-cardinality tail subsets -/

/-- The finite carrier of tail subsets with a prescribed cardinality. -/
abbrev Definition537FixedCardTailSubset (n q : ℕ) :=
  {subset : Finset (Fin n) //
    subset ∈ Finset.powersetCard q (Finset.univ : Finset (Fin n))}

/-- Every member of the fixed-cardinality tail carrier has the prescribed
cardinality. -/
theorem definition537FixedCardTailSubset_card
    {n q : ℕ} (subset : Definition537FixedCardTailSubset n q) :
    subset.1.card = q := by
  exact (Finset.mem_powersetCard.mp subset.2).2

/-! ## The normalized equation-(5.37) tail subset -/

/-- The normalized tail subset consists of the first `m-s` points of
`Fin n`.  The range condition is exactly the paper inequality
`m-s ≤ n`. -/
def definition537NormalizedTailSubset
    (n m s : ℕ) (nonroot_le : m - s ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin (m - s))).map
    (Fin.castLEEmb nonroot_le)

/-- Membership in the normalized tail subset means that the zero-based tail
coordinate is strictly below `m-s`. -/
@[simp]
theorem definition537_mem_normalizedTailSubset_iff
    {n m s : ℕ} (nonroot_le : m - s ≤ n) (index : Fin n) :
    index ∈ definition537NormalizedTailSubset n m s nonroot_le ↔
      index.1 < m - s := by
  rw [definition537NormalizedTailSubset, Finset.mem_map]
  constructor
  · rintro ⟨source, _source_mem, source_eq⟩
    have values_eq : source.1 = index.1 := by
      simpa using congrArg Fin.val source_eq
    omega
  · intro index_lt
    let source : Fin (m - s) := ⟨index.1, index_lt⟩
    refine ⟨source, Finset.mem_univ source, ?_⟩
    apply Fin.ext
    rfl

/-- The normalized tail subset has exactly `m-s` elements. -/
theorem definition537NormalizedTailSubset_card
    {n m s : ℕ} (nonroot_le : m - s ≤ n) :
    (definition537NormalizedTailSubset n m s nonroot_le).card = m - s := by
  rw [definition537NormalizedTailSubset, Finset.card_map]
  simp

/-- The normalized tail subset is an admissible member of the precise
fixed-cardinality family in equation (5.37). -/
theorem definition537NormalizedTailSubset_mem_powersetCard
    {n m s : ℕ} (nonroot_le : m - s ≤ n) :
    definition537NormalizedTailSubset n m s nonroot_le ∈
      Finset.powersetCard (m - s)
        (Finset.univ : Finset (Fin n)) := by
  rw [definition537_mem_nonrootPowersetCard_iff]
  exact definition537NormalizedTailSubset_card nonroot_le

/-- The normalized tail subset packaged as a fixed-cardinality subset, so
it can be used directly as the target of the root-fixed permutation. -/
def definition537NormalizedFixedCardTailSubset
    (n m s : ℕ) (nonroot_le : m - s ≤ n) :
    Definition537FixedCardTailSubset n (m - s) :=
  ⟨definition537NormalizedTailSubset n m s nonroot_le,
    definition537NormalizedTailSubset_mem_powersetCard nonroot_le⟩

/-- Under the existing one-based physical-label embedding, the normalized
tail subset is exactly the integer interval `[s+1,m]`. -/
theorem definition537NormalizedTailSubset_physicalImage_eq_Icc
    {n m s : ℕ} (nonroot_le : m - s ≤ n) :
    (definition537NormalizedTailSubset n m s nonroot_le).map
        (definition537PhysicalTailLabelEmbedding s n) =
      Finset.Icc (s + 1) m := by
  ext label
  constructor
  · intro label_mem
    rw [Finset.mem_map] at label_mem
    obtain ⟨index, index_mem, rfl⟩ := label_mem
    have index_lt :=
      (definition537_mem_normalizedTailSubset_iff nonroot_le index).mp
        index_mem
    simp only [definition537PhysicalTailLabelEmbedding_apply,
      Finset.mem_Icc]
    omega
  · intro label_mem
    have bounds := Finset.mem_Icc.mp label_mem
    let index : Fin n := ⟨label - (s + 1), by omega⟩
    have index_mem :
        index ∈ definition537NormalizedTailSubset n m s nonroot_le := by
      apply (definition537_mem_normalizedTailSubset_iff
        nonroot_le index).mpr
      change label - (s + 1) < m - s
      omega
    rw [Finset.mem_map]
    refine ⟨index, index_mem, ?_⟩
    simp only [definition537PhysicalTailLabelEmbedding_apply, index]
    omega

/-- Adding the pointwise-fixed root interval `[1,s]` to the normalized tail
interval gives exactly the normalized physical particle set `[1,m]`.
The hypothesis `s ≤ m` is the root-count range condition from the paper. -/
theorem definition537_Icc_union_normalizedTailPhysicalImage_eq_Icc
    {n m s : ℕ} (s_le_m : s ≤ m) (nonroot_le : m - s ≤ n) :
    Finset.Icc 1 s ∪
        (definition537NormalizedTailSubset n m s nonroot_le).map
          (definition537PhysicalTailLabelEmbedding s n) =
      Finset.Icc 1 m := by
  rw [definition537NormalizedTailSubset_physicalImage_eq_Icc nonroot_le]
  ext label
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- The order isomorphism between two tail subsets of the same prescribed
cardinality: the composite of their two increasing enumerations.

Definition 5.7(2c) on locked page 41 transports the Penrose operator only
along relabelings that preserve the order of particle labels within each
component, which footnote 8 on the same page states as: if two particles
lie in the same component and one has the larger label before relabeling,
the same holds after relabeling.  Locked page 49 restricts `p(M)` to
`[|M|_p]` by appeal to that clause; it fixes the set of non-root labels and
explicitly not the label of each individual particle, so it does not single
out any one bijection.

The previous selection was `Finset.equivOfCardEq`, which is `Trunc.out` of a
truncated equivalence: nothing about its order behaviour is provable either
way.  Selecting the increasing enumeration instead makes the order
statements below provable.  No uniqueness or minimality of this choice is
claimed or formalized here. -/
def definition537TailSubsetOrderIso
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q) :
    first.1 ≃o second.1 :=
  (first.1.orderIsoOfFin
      (definition537FixedCardTailSubset_card first)).symm.trans
    (second.1.orderIsoOfFin (definition537FixedCardTailSubset_card second))

/-- The selected equivalence between two tail subsets of the same
prescribed cardinality: the increasing bijection above.  The membership and
mapping statements below are proved from the subset equivalence alone and
are unchanged by this selection; the order statements below are the ones
that use it. -/
def definition537TailSubsetEquiv
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q) :
    first.1 ≃ second.1 :=
  (definition537TailSubsetOrderIso first second).toEquiv

/-- The selected subset equivalence is strictly increasing on the tail
coordinates.  This is the exact order condition required by footnote 8 to
Definition 5.7(2c) on locked page 41. -/
theorem definition537TailSubsetEquiv_lt_iff
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q)
    (source target : first.1) :
    ((definition537TailSubsetEquiv first second source : Fin n) <
        (definition537TailSubsetEquiv first second target : Fin n)) ↔
      (source : Fin n) < (target : Fin n) := by
  rw [definition537TailSubsetEquiv]
  exact (definition537TailSubsetOrderIso first second).lt_iff_lt

/-- Extend the selected subset equivalence to a permutation of the complete
tail carrier `Fin n`. -/
def definition537TailSubsetPermutation
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q) :
    Equiv.Perm (Fin n) :=
  (definition537TailSubsetEquiv first second).extendSubtype

/-- The tail permutation sends every point of the first subset into the
second subset. -/
theorem definition537TailSubsetPermutation_mem
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q)
    (index : Fin n) (index_mem : index ∈ first.1) :
    definition537TailSubsetPermutation first second index ∈ second.1 := by
  exact Equiv.extendSubtype_mem
    (definition537TailSubsetEquiv first second) index index_mem

/-- The selected tail permutation carries the first finite subset exactly
onto the second. -/
theorem definition537TailSubsetPermutation_map_eq
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q) :
    first.1.map
        (definition537TailSubsetPermutation first second).toEmbedding =
      second.1 := by
  apply Finset.eq_of_subset_of_card_le
  · intro index index_mem
    rw [Finset.mem_map] at index_mem
    obtain ⟨source, source_mem, rfl⟩ := index_mem
    exact definition537TailSubsetPermutation_mem first second source
      source_mem
  · rw [Finset.card_map]
    exact ((definition537FixedCardTailSubset_card second).trans
      (definition537FixedCardTailSubset_card first).symm).le

/-- The selected tail permutation is strictly increasing on the first
subset.  This is footnote 8 to Definition 5.7(2c), locked page 41, read at
the level of zero-based tail coordinates. -/
theorem definition537TailSubsetPermutation_lt_iff_of_mem
    {n q : ℕ} (first second : Definition537FixedCardTailSubset n q)
    {source target : Fin n} (source_mem : source ∈ first.1)
    (target_mem : target ∈ first.1) :
    (definition537TailSubsetPermutation first second source <
        definition537TailSubsetPermutation first second target) ↔
      source < target := by
  rw [definition537TailSubsetPermutation,
    Equiv.extendSubtype_apply_of_mem
      (definition537TailSubsetEquiv first second) source source_mem,
    Equiv.extendSubtype_apply_of_mem
      (definition537TailSubsetEquiv first second) target target_mem]
  exact definition537TailSubsetEquiv_lt_iff first second
    ⟨source, source_mem⟩ ⟨target, target_mem⟩

/-! ## Extension across the root and tail blocks -/

/-- Extend a tail permutation to `Fin (s+n)` by the identity on the first
`s` root labels. -/
def definition537RootFixedTailSubsetPermutation
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    Equiv.Perm (Fin (s + n)) :=
  finSumFinEquiv.symm |>.trans
    ((Equiv.refl (Fin s)).sumCongr
      (definition537TailSubsetPermutation first second)) |>.trans
    finSumFinEquiv

/-- Every root coordinate is fixed pointwise by the extended permutation. -/
@[simp]
theorem definition537RootFixedTailSubsetPermutation_castAdd
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (root : Fin s) :
    definition537RootFixedTailSubsetPermutation s first second
        (Fin.castAdd n root) =
      Fin.castAdd n root := by
  simp [definition537RootFixedTailSubsetPermutation]

/-- On the tail block, the extended permutation acts by the selected tail
permutation and does not mix root and tail coordinates. -/
@[simp]
theorem definition537RootFixedTailSubsetPermutation_natAdd
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (index : Fin n) :
    definition537RootFixedTailSubsetPermutation s first second
        (Fin.natAdd s index) =
      Fin.natAdd s
        (definition537TailSubsetPermutation first second index) := by
  simp [definition537RootFixedTailSubsetPermutation]

/-- The zero-based embedding of the `n` tail coordinates into the ambient
`s+n` coordinates. -/
def definition537AmbientTailEmbedding (s n : ℕ) :
    Fin n ↪ Fin (s + n) :=
  Fin.natAddEmb s

/-- The root-fixed ambient permutation carries the embedded first tail
subset exactly onto the embedded second tail subset. -/
theorem definition537RootFixedTailSubsetPermutation_map_eq
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    (first.1.map (definition537AmbientTailEmbedding s n)).map
        (definition537RootFixedTailSubsetPermutation
          s first second).toEmbedding =
      second.1.map (definition537AmbientTailEmbedding s n) := by
  have embedding_commutes :
      (definition537AmbientTailEmbedding s n).trans
          (definition537RootFixedTailSubsetPermutation
            s first second).toEmbedding =
        (definition537TailSubsetPermutation first second).toEmbedding.trans
          (definition537AmbientTailEmbedding s n) := by
    ext index
    exact congrArg Fin.val
      (definition537RootFixedTailSubsetPermutation_natAdd
        s first second index)
  calc
    (first.1.map (definition537AmbientTailEmbedding s n)).map
        (definition537RootFixedTailSubsetPermutation
          s first second).toEmbedding =
        first.1.map
          ((definition537AmbientTailEmbedding s n).trans
            (definition537RootFixedTailSubsetPermutation
              s first second).toEmbedding) :=
      Finset.map_map _ _ _
    _ = first.1.map
          ((definition537TailSubsetPermutation first second).toEmbedding.trans
            (definition537AmbientTailEmbedding s n)) := by
      rw [embedding_commutes]
    _ = (first.1.map
          (definition537TailSubsetPermutation first second).toEmbedding).map
            (definition537AmbientTailEmbedding s n) :=
      (Finset.map_map _ _ _).symm
    _ = second.1.map (definition537AmbientTailEmbedding s n) := by
      rw [definition537TailSubsetPermutation_map_eq first second]

/-! ## Literal one-based physical labels -/

/-- Transport the root-fixed zero-based permutation to the paper's literal
one-based particle-label carrier `[s+n]`. -/
def definition537OneBasedRootFixedTailSubsetPermutation
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    Equiv.Perm (Definition46ParticleLabel (s + n)) :=
  (definition46ParticleLabelEquivFin (s + n)).trans
    ((definition537RootFixedTailSubsetPermutation s first second).trans
      (definition46ParticleLabelEquivFin (s + n)).symm)

/-- The literal one-based label of a zero-based tail coordinate. -/
def definition537OneBasedTailEmbedding (s n : ℕ) :
    Fin n ↪ Definition46ParticleLabel (s + n) :=
  (definition537AmbientTailEmbedding s n).trans
    (definition46ParticleLabelEquivFin (s + n)).symm.toEmbedding

/-- The one-based tail embedding has the paper value `s+1+i`. -/
@[simp]
theorem definition537OneBasedTailEmbedding_value
    {s n : ℕ} (index : Fin n) :
    (definition537OneBasedTailEmbedding s n index).1 =
      s + 1 + index.1 := by
  change (Fin.natAdd s index).1 + 1 = s + 1 + index.1
  change s + index.1 + 1 = s + 1 + index.1
  omega

/-- Conjugating the ambient zero-based permutation gives its exact action
on every literal one-based particle label. -/
theorem definition537OneBasedRootFixedTailSubsetPermutation_apply_symm
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (index : Fin (s + n)) :
    definition537OneBasedRootFixedTailSubsetPermutation s first second
        ((definition46ParticleLabelEquivFin (s + n)).symm index) =
      (definition46ParticleLabelEquivFin (s + n)).symm
        (definition537RootFixedTailSubsetPermutation
          s first second index) := by
  change
    (definition46ParticleLabelEquivFin (s + n)).symm
        (definition537RootFixedTailSubsetPermutation s first second
          (definition46ParticleLabelEquivFin (s + n)
            ((definition46ParticleLabelEquivFin (s + n)).symm index))) =
      _
  rw [(definition46ParticleLabelEquivFin (s + n)).apply_symm_apply]

/-- Every literal one-based root label is fixed pointwise. -/
@[simp]
theorem definition537OneBasedRootFixedTailSubsetPermutation_root
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (root : Fin s) :
    definition537OneBasedRootFixedTailSubsetPermutation s first second
        ((definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.castAdd n root)) =
      (definition46ParticleLabelEquivFin (s + n)).symm
        (Fin.castAdd n root) := by
  rw [definition537OneBasedRootFixedTailSubsetPermutation_apply_symm,
    definition537RootFixedTailSubsetPermutation_castAdd]

/-- On literal one-based tail labels, the physical permutation acts by the
selected permutation of `Fin n`. -/
@[simp]
theorem definition537OneBasedRootFixedTailSubsetPermutation_tail
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (index : Fin n) :
    definition537OneBasedRootFixedTailSubsetPermutation s first second
        (definition537OneBasedTailEmbedding s n index) =
      definition537OneBasedTailEmbedding s n
        (definition537TailSubsetPermutation first second index) := by
  change
    definition537OneBasedRootFixedTailSubsetPermutation s first second
        ((definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.natAdd s index)) =
      (definition46ParticleLabelEquivFin (s + n)).symm
        (Fin.natAdd s
          (definition537TailSubsetPermutation first second index))
  rw [definition537OneBasedRootFixedTailSubsetPermutation_apply_symm,
    definition537RootFixedTailSubsetPermutation_natAdd]

/-- The literal one-based value of a root label. -/
@[simp]
theorem definition537OneBasedRootLabel_value {s n : ℕ} (root : Fin s) :
    ((definition46ParticleLabelEquivFin (s + n)).symm
      (Fin.castAdd n root)).1 = root.1 + 1 := rfl

/-- A one-based particle label is retained by the equation-(5.37)
normalization when it is a root label or the label of a tail coordinate of
the first subset.

This predicate is parametric in an arbitrary fixed-cardinality tail subset
and asserts nothing by itself about a molecule.  At a strict retained class
it is identified with membership in that class's physical label set by
`definition537OneBasedRetainedLabel_iff_mem_physicalRetainedLabelSet`, and
only through that identification does it describe the paper's `p(M)`. -/
def Definition537OneBasedRetainedLabel
    (s : ℕ) {n q : ℕ} (first : Definition537FixedCardTailSubset n q)
    (label : Definition46ParticleLabel (s + n)) : Prop :=
  (∃ root : Fin s, label =
      (definition46ParticleLabelEquivFin (s + n)).symm
        (Fin.castAdd n root)) ∨
    (∃ index : Fin n, index ∈ first.1 ∧
      label = definition537OneBasedTailEmbedding s n index)

/-- The equation-(5.37) normalization preserves the strict order of the
retained one-based particle labels.  All three cases are covered: two root
labels, two tail labels, and the mixed case; the tail case holds because
the selected subset equivalence is the increasing enumeration.

This is a statement about particle labels and the ambient permutation.  It
is not the repository's formalization of footnote 8 to Definition 5.7(2c),
which is the `order_within_component` field of
`Definition57OrderPreservingNonrootRelabeling` and is stated for particle
lines of a molecule related by `Definition57LinesInSameComponent`.  Nothing
here produces such a certificate, and no entailment between the two is
claimed: doing so would require realizing this permutation as a relabeling
of a molecule and identifying its lines' labels with the retained labels. -/
theorem definition537OneBasedRootFixedTailSubsetPermutation_lt_iff_of_retained
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    {source target : Definition46ParticleLabel (s + n)}
    (source_retained : Definition537OneBasedRetainedLabel s first source)
    (target_retained : Definition537OneBasedRetainedLabel s first target) :
    ((definition537OneBasedRootFixedTailSubsetPermutation
          s first second source).1 <
        (definition537OneBasedRootFixedTailSubsetPermutation
          s first second target).1) ↔
      source.1 < target.1 := by
  rcases source_retained with ⟨sourceRoot, rfl⟩ | ⟨sourceTail, source_mem, rfl⟩ <;>
    rcases target_retained with ⟨targetRoot, rfl⟩ | ⟨targetTail, target_mem, rfl⟩
  · rw [definition537OneBasedRootFixedTailSubsetPermutation_root,
      definition537OneBasedRootFixedTailSubsetPermutation_root]
  · rw [definition537OneBasedRootFixedTailSubsetPermutation_root,
      definition537OneBasedRootFixedTailSubsetPermutation_tail,
      definition537OneBasedRootLabel_value,
      definition537OneBasedTailEmbedding_value,
      definition537OneBasedTailEmbedding_value]
    have root_lt : sourceRoot.1 < s := sourceRoot.2
    constructor
    · intro _
      omega
    · intro _
      omega
  · rw [definition537OneBasedRootFixedTailSubsetPermutation_tail,
      definition537OneBasedRootFixedTailSubsetPermutation_root,
      definition537OneBasedRootLabel_value,
      definition537OneBasedTailEmbedding_value,
      definition537OneBasedTailEmbedding_value]
    have root_lt : targetRoot.1 < s := targetRoot.2
    constructor
    · intro absurd_lt
      omega
    · intro absurd_lt
      omega
  · rw [definition537OneBasedRootFixedTailSubsetPermutation_tail,
      definition537OneBasedRootFixedTailSubsetPermutation_tail,
      definition537OneBasedTailEmbedding_value,
      definition537OneBasedTailEmbedding_value,
      definition537OneBasedTailEmbedding_value,
      definition537OneBasedTailEmbedding_value]
    have tail_iff :=
      definition537TailSubsetPermutation_lt_iff_of_mem first second
        source_mem target_mem
    rw [Fin.lt_def] at tail_iff
    constructor
    · intro value_lt
      have base_lt :
          (definition537TailSubsetPermutation first second sourceTail).1 <
            (definition537TailSubsetPermutation first second targetTail).1 := by
        omega
      have index_lt : sourceTail < targetTail := tail_iff.mp base_lt
      rw [Fin.lt_def] at index_lt
      omega
    · intro value_lt
      have index_lt : sourceTail < targetTail := by
        rw [Fin.lt_def]
        omega
      have base_lt :=
        tail_iff.mpr index_lt
      omega

/-- The exact one-based finite label set represented by a zero-based tail
subset. -/
def definition537OneBasedTailSubset
    (s n : ℕ) (subset : Finset (Fin n)) :
    Finset (Definition46ParticleLabel (s + n)) :=
  subset.map (definition537OneBasedTailEmbedding s n)

/-- The literal one-based physical permutation carries the first tail label
set exactly onto the second. -/
theorem definition537OneBasedRootFixedTailSubsetPermutation_map_eq
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    (definition537OneBasedTailSubset s n first.1).map
        (definition537OneBasedRootFixedTailSubsetPermutation
          s first second).toEmbedding =
      definition537OneBasedTailSubset s n second.1 := by
  have embedding_commutes :
      (definition537OneBasedTailEmbedding s n).trans
          (definition537OneBasedRootFixedTailSubsetPermutation
            s first second).toEmbedding =
        (definition537TailSubsetPermutation first second).toEmbedding.trans
          (definition537OneBasedTailEmbedding s n) := by
    ext index
    exact congrArg Subtype.val
      (definition537OneBasedRootFixedTailSubsetPermutation_tail
        s first second index)
  calc
    (definition537OneBasedTailSubset s n first.1).map
        (definition537OneBasedRootFixedTailSubsetPermutation
          s first second).toEmbedding =
        first.1.map
          ((definition537OneBasedTailEmbedding s n).trans
            (definition537OneBasedRootFixedTailSubsetPermutation
              s first second).toEmbedding) :=
      Finset.map_map _ _ _
    _ = first.1.map
          ((definition537TailSubsetPermutation first second).toEmbedding.trans
            (definition537OneBasedTailEmbedding s n)) := by
      rw [embedding_commutes]
    _ = (first.1.map
          (definition537TailSubsetPermutation first second).toEmbedding).map
            (definition537OneBasedTailEmbedding s n) :=
      (Finset.map_map _ _ _).symm
    _ = definition537OneBasedTailSubset s n second.1 := by
      rw [definition537TailSubsetPermutation_map_eq first second]
      rfl

/-! ## Configuration reindexing and exact phase volume -/

/-- Relabel a literal one-based full configuration by the root-fixed
physical tail permutation.  The inverse is built into the measurable
equivalence. -/
def definition537OneBasedTailConfigurationMeasurableEquiv
    (d s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    Definition51FullConfiguration d (s + n) ≃ᵐ
      Definition51FullConfiguration d (s + n) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Definition46ParticleLabel (s + n) ↦ Boltzmann.PhasePoint d)
    (definition537OneBasedRootFixedTailSubsetPermutation
      s first second).symm

/-- The induced configuration map is precomposition by the physical
permutation. -/
@[simp]
theorem definition537OneBasedTailConfigurationMeasurableEquiv_apply
    {d s n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (configuration : Definition51FullConfiguration d (s + n))
    (label : Definition46ParticleLabel (s + n)) :
    definition537OneBasedTailConfigurationMeasurableEquiv
        d s first second configuration label =
      configuration
        (definition537OneBasedRootFixedTailSubsetPermutation
          s first second label) := by
  simp [definition537OneBasedTailConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Root coordinates of a full configuration are unchanged by the induced
coordinate relabeling. -/
@[simp]
theorem definition537OneBasedTailConfigurationMeasurableEquiv_root
    {d s n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (configuration : Definition51FullConfiguration d (s + n))
    (root : Fin s) :
    definition537OneBasedTailConfigurationMeasurableEquiv
        d s first second configuration
        ((definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.castAdd n root)) =
      configuration
        ((definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.castAdd n root)) := by
  rw [definition537OneBasedTailConfigurationMeasurableEquiv_apply,
    definition537OneBasedRootFixedTailSubsetPermutation_root]

/-- Tail coordinates of a full configuration are reindexed by the selected
tail permutation. -/
@[simp]
theorem definition537OneBasedTailConfigurationMeasurableEquiv_tail
    {d s n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (configuration : Definition51FullConfiguration d (s + n))
    (index : Fin n) :
    definition537OneBasedTailConfigurationMeasurableEquiv
        d s first second configuration
        (definition537OneBasedTailEmbedding s n index) =
      configuration
        (definition537OneBasedTailEmbedding s n
          (definition537TailSubsetPermutation first second index)) := by
  rw [definition537OneBasedTailConfigurationMeasurableEquiv_apply,
    definition537OneBasedRootFixedTailSubsetPermutation_tail]

/-- The one-based configuration relabeling agrees exactly with the existing
zero-based configuration relabeling after the standard physical-label
adapter. -/
theorem definition537OneBasedTailConfiguration_zeroBased
    {d s n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (configuration : Definition51FullConfiguration d (s + n)) :
    definition51FullConfigurationEquiv d (s + n)
        (definition537OneBasedTailConfigurationMeasurableEquiv
          d s first second configuration) =
      Boltzmann.Statistical.relabelConfiguration
        (definition537RootFixedTailSubsetPermutation s first second)
        (definition51FullConfigurationEquiv d (s + n) configuration) := by
  funext index
  simp only [definition51FullConfigurationEquiv_apply,
    Boltzmann.Statistical.relabelConfiguration_apply,
    definition537OneBasedTailConfigurationMeasurableEquiv_apply]
  rw [definition537OneBasedRootFixedTailSubsetPermutation_apply_symm]

/-- Root-fixed physical tail relabeling preserves the exact finite product
phase volume on literal one-based full configurations. -/
theorem
    measurePreserving_definition537OneBasedTailConfigurationMeasurableEquiv
    (d s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) :
    MeasurePreserving
      (definition537OneBasedTailConfigurationMeasurableEquiv
        d s first second) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Definition46ParticleLabel (s + n) ↦ Boltzmann.PhasePoint d)
    (definition537OneBasedRootFixedTailSubsetPermutation
      s first second).symm

/-- Integrability is unchanged by the root-fixed physical tail coordinate
relabeling. -/
theorem
    definition537_integrable_comp_oneBasedTailConfigurationMeasurableEquiv_iff
    (d s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (integrand : Definition51FullConfiguration d (s + n) → ℝ) :
    Integrable
        (fun configuration ↦ integrand
          (definition537OneBasedTailConfigurationMeasurableEquiv
            d s first second configuration)) ↔
      Integrable integrand := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition537OneBasedTailConfigurationMeasurableEquiv
      d s first second).integrable_comp_emb
      (definition537OneBasedTailConfigurationMeasurableEquiv
        d s first second).measurableEmbedding
      (g := integrand)

/-- Integration is unchanged by the root-fixed physical tail coordinate
relabeling. -/
theorem definition537_integral_comp_oneBasedTailConfigurationMeasurableEquiv
    (d s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (integrand : Definition51FullConfiguration d (s + n) → ℝ) :
    (∫ configuration : Definition51FullConfiguration d (s + n),
        integrand
          (definition537OneBasedTailConfigurationMeasurableEquiv
            d s first second configuration) ∂volume) =
      ∫ configuration : Definition51FullConfiguration d (s + n),
        integrand configuration ∂volume := by
  exact
    (measurePreserving_definition537OneBasedTailConfigurationMeasurableEquiv
      d s first second).integral_comp' integrand

end

end Boltzmann.HardSphere
