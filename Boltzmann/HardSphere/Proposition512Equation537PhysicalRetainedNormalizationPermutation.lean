module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailPermutation

/-!
# Normalizing physical labels of strict retained classes

For a regular or exact-error strict retained class in the ambient sector
`s+n`, the quotient-level physical labels determine a genuine subset of
`Fin n` with cardinality `|M|_p-s`.  This file specializes the root-fixed
tail permutation to that actual subset and the normalized subset consisting
of the first `|M|_p-s` tail coordinates.

The resulting permutation fixes every label in `[1,s]`, carries the retained
non-root label set `p(M) \ [1,s]` onto `[s+1,|M|_p]`, and, under the explicit
range condition `s ≤ |M|_p`, carries the complete retained label set onto
`[1,|M|_p]`.  All statements use quotient-descended label sets and particle
counts; no representative of the strict retained quotient is selected.

The permutation outside the ambient physical label interval is an arbitrary
extension.  The bijection between equal-cardinality tail subsets is the
increasing enumeration, so on the class's own label set the normalization
preserves the strict order of physical labels.  That order statement is
about labels only: no molecule-level relabeling certificate, and in
particular no `Definition57OrderPreservingNonrootRelabeling`, is built here,
and no molecule, Penrose operator, density, or integrand covariance is
asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## Quotient-derived source and normalized target -/

/-- The quotient-derived retained non-root count cannot exceed the ambient
tail size. -/
theorem definition537PhysicalRetainedNonrootCount_le_ambientTail
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    definition537PhysicalRetainedParticleCount retained - s ≤ n := by
  have cardinalBound := Finset.card_le_univ
    (definition537PhysicalNonrootTailSubset retained)
  rw [definition537PhysicalNonrootTailSubset_card] at cardinalBound
  simpa using cardinalBound

/-- The actual quotient-derived tail subset, packaged in the generic
fixed-cardinality carrier. -/
def definition537PhysicalRetainedFixedCardTailSubset
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition537FixedCardTailSubset n
      (definition537PhysicalRetainedParticleCount retained - s) :=
  ⟨definition537PhysicalNonrootTailSubset retained,
    definition537PhysicalNonrootTailSubset_mem_powersetCard retained⟩

/-- The normalized first `|M|_p-s` tail coordinates, packaged with the same
fixed cardinality as the actual quotient-derived tail subset. -/
def definition537PhysicalRetainedNormalizedTailSubset
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition537FixedCardTailSubset n
      (definition537PhysicalRetainedParticleCount retained - s) :=
  definition537NormalizedFixedCardTailSubset n
    (definition537PhysicalRetainedParticleCount retained) s
    (definition537PhysicalRetainedNonrootCount_le_ambientTail retained)

/-! ## The quotient-specialized permutations -/

/-- The selected tail permutation from the actual retained non-root labels
to the normalized first `|M|_p-s` tail coordinates. -/
def definition537PhysicalRetainedTailNormalizationPermutation
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) : Equiv.Perm (Fin n) :=
  definition537TailSubsetPermutation
    (definition537PhysicalRetainedFixedCardTailSubset retained)
    (definition537PhysicalRetainedNormalizedTailSubset retained)

/-- The corresponding permutation of the zero-based ambient carrier.  It is
the identity on the root block `Fin s`. -/
def definition537PhysicalRetainedRootFixedNormalizationPermutation
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) : Equiv.Perm (Fin (s + n)) :=
  definition537RootFixedTailSubsetPermutation s
    (definition537PhysicalRetainedFixedCardTailSubset retained)
    (definition537PhysicalRetainedNormalizedTailSubset retained)

/-- The same root-fixed permutation on the paper's literal one-based
particle-label carrier `[s+n]`. -/
def definition537PhysicalRetainedOneBasedNormalizationPermutation
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Equiv.Perm (Definition46ParticleLabel (s + n)) :=
  definition537OneBasedRootFixedTailSubsetPermutation s
    (definition537PhysicalRetainedFixedCardTailSubset retained)
    (definition537PhysicalRetainedNormalizedTailSubset retained)

/-- Extend the one-based ambient permutation to a permutation of `ℕ`.
Only its action on `[1,s+n]` is used below; its action outside that interval
is intentionally unspecified. -/
def definition537PhysicalRetainedNormalizationPermutation
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) : Equiv.Perm ℕ :=
  (definition537PhysicalRetainedOneBasedNormalizationPermutation
    retained).extendSubtype

/-- On an ambient one-based particle label, the extension to `ℕ` agrees
exactly with the one-based root-fixed permutation. -/
theorem definition537PhysicalRetainedNormalizationPermutation_apply_ambient
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (label : Definition46ParticleLabel (s + n)) :
    definition537PhysicalRetainedNormalizationPermutation retained label.1 =
      (definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained label).1 := by
  exact Equiv.extendSubtype_apply_of_mem
    (definition537PhysicalRetainedOneBasedNormalizationPermutation retained)
    label.1 label.2

/-! ## Pointwise root and tail action -/

/-- Every literal root label in `[1,s]` is fixed by the normalization
permutation. -/
theorem definition537PhysicalRetainedNormalizationPermutation_fixes_root
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    {label : ℕ} (label_mem : label ∈ Finset.Icc 1 s) :
    definition537PhysicalRetainedNormalizationPermutation retained label =
      label := by
  have bounds := Finset.mem_Icc.mp label_mem
  let root : Fin s := ⟨label - 1, by omega⟩
  let ambientLabel : Definition46ParticleLabel (s + n) := ⟨label, by
    simp only [Finset.mem_Icc]
    omega⟩
  have ambientLabel_eq :
      ambientLabel =
        (definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.castAdd n root) := by
    apply Subtype.ext
    simp only [definition46ParticleLabelEquivFin_symm_apply,
      definition46FinToParticleLabel]
    change label = root.1 + 1
    simp only [root]
    omega
  calc
    definition537PhysicalRetainedNormalizationPermutation retained label =
        (definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained ambientLabel).1 :=
      definition537PhysicalRetainedNormalizationPermutation_apply_ambient
        retained ambientLabel
    _ = ambientLabel.1 := by
      rw [ambientLabel_eq]
      exact congrArg Subtype.val
        (definition537OneBasedRootFixedTailSubsetPermutation_root s
          (definition537PhysicalRetainedFixedCardTailSubset retained)
          (definition537PhysicalRetainedNormalizedTailSubset retained) root)
    _ = label := rfl

/-- On the physical tail embedding, the normalization permutation acts by
the quotient-specialized tail permutation. -/
theorem
    definition537PhysicalRetainedNormalizationPermutation_tailEmbedding
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (index : Fin n) :
    definition537PhysicalRetainedNormalizationPermutation retained
        (definition537PhysicalTailLabelEmbedding s n index) =
      definition537PhysicalTailLabelEmbedding s n
        (definition537PhysicalRetainedTailNormalizationPermutation
          retained index) := by
  let label := definition537OneBasedTailEmbedding s n index
  have label_value : label.1 =
      definition537PhysicalTailLabelEmbedding s n index := by
    exact definition537OneBasedTailEmbedding_value index
  calc
    definition537PhysicalRetainedNormalizationPermutation retained
        (definition537PhysicalTailLabelEmbedding s n index) =
        definition537PhysicalRetainedNormalizationPermutation retained
          label.1 := by rw [label_value]
    _ = (definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained label).1 :=
      definition537PhysicalRetainedNormalizationPermutation_apply_ambient
        retained label
    _ = (definition537OneBasedTailEmbedding s n
          (definition537PhysicalRetainedTailNormalizationPermutation
            retained index)).1 := by
      exact congrArg Subtype.val
        (definition537OneBasedRootFixedTailSubsetPermutation_tail s
          (definition537PhysicalRetainedFixedCardTailSubset retained)
          (definition537PhysicalRetainedNormalizedTailSubset retained) index)
    _ = definition537PhysicalTailLabelEmbedding s n
          (definition537PhysicalRetainedTailNormalizationPermutation
            retained index) := by
      exact definition537OneBasedTailEmbedding_value _

/-! ## Exact finite-set normalization -/

/-- The normalization permutation fixes the complete root interval as a
finite set. -/
theorem definition537PhysicalRetainedNormalizationPermutation_map_Icc_root
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    (Finset.Icc 1 s).map
        (definition537PhysicalRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc 1 s := by
  apply Finset.eq_of_subset_of_card_le
  · intro label label_mem
    rw [Finset.mem_map] at label_mem
    obtain ⟨source, source_mem, rfl⟩ := label_mem
    change definition537PhysicalRetainedNormalizationPermutation retained
        source ∈ Finset.Icc 1 s
    rw [definition537PhysicalRetainedNormalizationPermutation_fixes_root
      retained source_mem]
    exact source_mem
  · rw [Finset.card_map]

/-- The actual quotient-level non-root label set is carried exactly onto
the normalized interval `[s+1,|M|_p]`. -/
theorem
    definition537PhysicalRetainedNormalizationPermutation_map_nonrootLabelSet
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    (definition537PhysicalRetainedLabelSet retained \ Finset.Icc 1 s).map
        (definition537PhysicalRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc (s + 1)
        (definition537PhysicalRetainedParticleCount retained) := by
  let source := definition537PhysicalRetainedFixedCardTailSubset retained
  let target := definition537PhysicalRetainedNormalizedTailSubset retained
  have embedding_commutes :
      (definition537PhysicalTailLabelEmbedding s n).trans
          (definition537PhysicalRetainedNormalizationPermutation
            retained).toEmbedding =
        (definition537PhysicalRetainedTailNormalizationPermutation
          retained).toEmbedding.trans
          (definition537PhysicalTailLabelEmbedding s n) := by
    ext index
    exact definition537PhysicalRetainedNormalizationPermutation_tailEmbedding
      retained index
  have tail_map :
      (definition537PhysicalNonrootTailSubset retained).map
          (definition537PhysicalRetainedTailNormalizationPermutation
            retained).toEmbedding =
        target.1 := by
    simpa [source, target,
      definition537PhysicalRetainedTailNormalizationPermutation,
      definition537PhysicalRetainedFixedCardTailSubset,
      definition537PhysicalRetainedNormalizedTailSubset] using
      (definition537TailSubsetPermutation_map_eq source target)
  calc
    (definition537PhysicalRetainedLabelSet retained \ Finset.Icc 1 s).map
        (definition537PhysicalRetainedNormalizationPermutation
          retained).toEmbedding =
        ((definition537PhysicalNonrootTailSubset retained).map
          (definition537PhysicalTailLabelEmbedding s n)).map
            (definition537PhysicalRetainedNormalizationPermutation
              retained).toEmbedding := by
      rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff]
    _ = (definition537PhysicalNonrootTailSubset retained).map
          ((definition537PhysicalTailLabelEmbedding s n).trans
            (definition537PhysicalRetainedNormalizationPermutation
              retained).toEmbedding) :=
      Finset.map_map _ _ _
    _ = (definition537PhysicalNonrootTailSubset retained).map
          ((definition537PhysicalRetainedTailNormalizationPermutation
            retained).toEmbedding.trans
              (definition537PhysicalTailLabelEmbedding s n)) := by
      rw [embedding_commutes]
    _ = ((definition537PhysicalNonrootTailSubset retained).map
          (definition537PhysicalRetainedTailNormalizationPermutation
            retained).toEmbedding).map
              (definition537PhysicalTailLabelEmbedding s n) :=
      (Finset.map_map _ _ _).symm
    _ = target.1.map
          (definition537PhysicalTailLabelEmbedding s n) := by
      rw [tail_map]
    _ = Finset.Icc (s + 1)
          (definition537PhysicalRetainedParticleCount retained) := by
      exact definition537NormalizedTailSubset_physicalImage_eq_Icc
        (definition537PhysicalRetainedNonrootCount_le_ambientTail retained)

/-- Under the explicit root-count range condition, the complete
quotient-level retained physical label set is carried exactly onto the
normalized initial interval `[1,|M|_p]`. -/
theorem definition537PhysicalRetainedNormalizationPermutation_map_labelSet
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    (definition537PhysicalRetainedLabelSet retained).map
        (definition537PhysicalRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc 1 (definition537PhysicalRetainedParticleCount retained) := by
  have root_subset :=
    definition537_Icc_subset_physicalRetainedLabelSet retained
  have labelSet_decomposition :
      definition537PhysicalRetainedLabelSet retained =
        Finset.Icc 1 s ∪
          (definition537PhysicalRetainedLabelSet retained \ Finset.Icc 1 s) := by
    ext label
    constructor
    · intro label_mem
      by_cases root_mem : label ∈ Finset.Icc 1 s
      · exact Finset.mem_union_left _ root_mem
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨label_mem, root_mem⟩)
    · intro label_mem
      rcases Finset.mem_union.mp label_mem with root_mem | nonroot_mem
      · exact root_subset root_mem
      · exact (Finset.mem_sdiff.mp nonroot_mem).1
  rw [labelSet_decomposition, Finset.map_union,
    definition537PhysicalRetainedNormalizationPermutation_map_Icc_root,
    definition537PhysicalRetainedNormalizationPermutation_map_nonrootLabelSet]
  ext label
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-! ## Regular and exact-error strict-retained specializations -/

/-- The normalization permutation for an actual regular strict retained
quotient. -/
def definition537PhysicalRegularRetainedNormalizationPermutation
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) ell s parameters) : Equiv.Perm ℕ :=
  definition537PhysicalRetainedNormalizationPermutation retained.1

/-- A regular strict retained non-root label set is normalized to
`[s+1,|M|_p]`. -/
theorem
    definition537PhysicalRegularRetainedNormalizationPermutation_map_nonrootLabelSet
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) ell s parameters) :
    (definition537PhysicalRetainedLabelSet retained.1 \ Finset.Icc 1 s).map
        (definition537PhysicalRegularRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc (s + 1)
        (definition537PhysicalRetainedParticleCount retained.1) :=
  definition537PhysicalRetainedNormalizationPermutation_map_nonrootLabelSet
    retained.1

/-- The regular normalization permutation fixes every root label. -/
theorem definition537PhysicalRegularRetainedNormalizationPermutation_fixes_root
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) ell s parameters)
    {label : ℕ} (label_mem : label ∈ Finset.Icc 1 s) :
    definition537PhysicalRegularRetainedNormalizationPermutation retained
        label = label :=
  definition537PhysicalRetainedNormalizationPermutation_fixes_root
    retained.1 label_mem

/-- The regular normalization permutation fixes the root interval as a
finite set. -/
theorem
    definition537PhysicalRegularRetainedNormalizationPermutation_map_Icc_root
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) ell s parameters) :
    (Finset.Icc 1 s).map
        (definition537PhysicalRegularRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc 1 s :=
  definition537PhysicalRetainedNormalizationPermutation_map_Icc_root
    retained.1

/-- Under `s ≤ |M|_p`, the complete regular strict-retained physical
label set is normalized to `[1,|M|_p]`. -/
theorem definition537PhysicalRegularRetainedNormalizationPermutation_map_labelSet
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained.1) :
    (definition537PhysicalRetainedLabelSet retained.1).map
        (definition537PhysicalRegularRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc 1
        (definition537PhysicalRetainedParticleCount retained.1) :=
  definition537PhysicalRetainedNormalizationPermutation_map_labelSet
    retained.1 s_le_particleCount

/-- The normalization permutation for an actual exact-error strict retained
quotient. -/
def definition537PhysicalErrorRetainedNormalizationPermutation
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      (s + n) ell s parameters) : Equiv.Perm ℕ :=
  definition537PhysicalRetainedNormalizationPermutation retained.1

/-- An exact-error strict retained non-root label set is normalized to
`[s+1,|M|_p]`. -/
theorem
    definition537PhysicalErrorRetainedNormalizationPermutation_map_nonrootLabelSet
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      (s + n) ell s parameters) :
    (definition537PhysicalRetainedLabelSet retained.1 \ Finset.Icc 1 s).map
        (definition537PhysicalErrorRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc (s + 1)
        (definition537PhysicalRetainedParticleCount retained.1) :=
  definition537PhysicalRetainedNormalizationPermutation_map_nonrootLabelSet
    retained.1

/-- The exact-error normalization permutation fixes every root label. -/
theorem definition537PhysicalErrorRetainedNormalizationPermutation_fixes_root
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      (s + n) ell s parameters)
    {label : ℕ} (label_mem : label ∈ Finset.Icc 1 s) :
    definition537PhysicalErrorRetainedNormalizationPermutation retained
        label = label :=
  definition537PhysicalRetainedNormalizationPermutation_fixes_root
    retained.1 label_mem

/-- The exact-error normalization permutation fixes the root interval as a
finite set. -/
theorem
    definition537PhysicalErrorRetainedNormalizationPermutation_map_Icc_root
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      (s + n) ell s parameters) :
    (Finset.Icc 1 s).map
        (definition537PhysicalErrorRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc 1 s :=
  definition537PhysicalRetainedNormalizationPermutation_map_Icc_root
    retained.1

/-- Under `s ≤ |M|_p`, the complete exact-error strict-retained physical
label set is normalized to `[1,|M|_p]`. -/
theorem definition537PhysicalErrorRetainedNormalizationPermutation_map_labelSet
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained.1) :
    (definition537PhysicalRetainedLabelSet retained.1).map
        (definition537PhysicalErrorRetainedNormalizationPermutation
          retained).toEmbedding =
      Finset.Icc 1
        (definition537PhysicalRetainedParticleCount retained.1) :=
  definition537PhysicalRetainedNormalizationPermutation_map_labelSet
    retained.1 s_le_particleCount

/-! ## The retained labels are exactly the paper's `p(M)` -/

/-- At a strict retained class, the abstract retained-label predicate of the
tail-permutation layer is exactly membership in the class's physical label
set.  This is the identification that lets the label-order statement of the
tail layer be read as a statement about `p(M)`. -/
theorem definition537OneBasedRetainedLabel_iff_mem_physicalRetainedLabelSet
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (label : Definition46ParticleLabel (s + n)) :
    Definition537OneBasedRetainedLabel s
        (definition537PhysicalRetainedFixedCardTailSubset retained) label ↔
      label.1 ∈ definition537PhysicalRetainedLabelSet retained := by
  have label_bounds := Finset.mem_Icc.mp label.2
  constructor
  · rintro (⟨root, rfl⟩ | ⟨index, index_mem, rfl⟩)
    · refine definition537_Icc_subset_physicalRetainedLabelSet retained ?_
      rw [definition537OneBasedRootLabel_value]
      have root_lt : root.1 < s := root.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have tail_mem :=
        (definition537_mem_physicalNonrootTailSubset_iff retained index).mp
          index_mem
      rw [definition537OneBasedTailEmbedding_value]
      exact tail_mem
  · intro label_mem
    by_cases root_case : label.1 ≤ s
    · refine Or.inl ⟨⟨label.1 - 1, by omega⟩, ?_⟩
      apply Subtype.ext
      rw [definition537OneBasedRootLabel_value]
      show label.1 = label.1 - 1 + 1
      omega
    · refine Or.inr ⟨⟨label.1 - (s + 1), by omega⟩, ?_, ?_⟩
      · refine (definition537_mem_physicalNonrootTailSubset_iff retained _).mpr ?_
        have value_eq : s + 1 + (label.1 - (s + 1)) = label.1 := by omega
        rw [value_eq]
        exact label_mem
      · apply Subtype.ext
        rw [definition537OneBasedTailEmbedding_value]
        show label.1 = s + 1 + (label.1 - (s + 1))
        omega

/-- Footnote 8 to Definition 5.7(2c), locked page 41, stated on the physical
label set of a strict retained class: the equation-(5.37) normalization
preserves the strict order of the class's own particle labels.

This is a statement about physical labels and the ambient normalization
permutation.  It is not the repository's molecule-level footnote-8
certificate `Definition57OrderPreservingNonrootRelabeling`, which ranges
over particle lines and a same-component relation; realizing this
permutation as such a certificate is not performed here. -/
theorem definition537PhysicalRetainedOneBasedNormalizationPermutation_lt_iff_of_mem_labelSet
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    {source target : Definition46ParticleLabel (s + n)}
    (source_mem :
      source.1 ∈ definition537PhysicalRetainedLabelSet retained)
    (target_mem :
      target.1 ∈ definition537PhysicalRetainedLabelSet retained) :
    ((definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained source).1 <
        (definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained target).1) ↔
      source.1 < target.1 :=
  definition537OneBasedRootFixedTailSubsetPermutation_lt_iff_of_retained
    s _ _
    ((definition537OneBasedRetainedLabel_iff_mem_physicalRetainedLabelSet
      retained source).mpr source_mem)
    ((definition537OneBasedRetainedLabel_iff_mem_physicalRetainedLabelSet
      retained target).mpr target_mem)

end

end Boltzmann.HardSphere
