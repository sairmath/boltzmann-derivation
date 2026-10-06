module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRetainedNormalizationPermutation
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedFlow

/-!
# Normalization coordinates for a strict physical retained class

The root-fixed permutation selected after equation (5.37) carries the
quotient-descended retained particle subset onto the initial one-based
interval `[1, |M|_p]`.  This file restricts that ambient permutation to the
retained and discarded label carriers.  It then lifts both restrictions to
measurable equivalences of the corresponding selected and complementary
configuration spaces.

The direction is explicit.  If `pi` is the ambient label permutation and
`e : source labels equiv normalized labels` is its restriction, the induced
configuration map sends a source configuration `z` to the normalized
configuration `b maps to z (e.symm b)`.  Its inverse therefore reads a
normalized configuration at `pi a` on a source label `a`.

All finite-product phase volumes are preserved exactly, so integrability and
integration transport through both coordinate changes.  These are carrier
statements only.  No density, flow, molecule, or Penrose covariance is
asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-! ## The normalized selected and discarded particle subsets -/

/-- The normalized retained subset inside the ambient one-based carrier.
Its members are precisely the physical labels in `[1, |M|_p]`. -/
def definition538PhysicalRetainedNormalizedParticleSubset
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) : Definition51ParticleSubset (s + n) :=
  Finset.univ.filter fun label ↦
    label.1 ∈ Finset.Icc 1
      (definition537PhysicalRetainedParticleCount retained)

@[simp]
theorem definition538_mem_physicalRetainedNormalizedParticleSubset_iff
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (label : Definition46ParticleLabel (s + n)) :
    label ∈ definition538PhysicalRetainedNormalizedParticleSubset retained ↔
      label.1 ∈ Finset.Icc 1
        (definition537PhysicalRetainedParticleCount retained) := by
  simp [definition538PhysicalRetainedNormalizedParticleSubset]

/-- The normalized discarded subset is the literal ambient complement of
the normalized retained initial interval. -/
def definition538PhysicalRetainedNormalizedDiscardedParticleSubset
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) : Definition51ParticleSubset (s + n) :=
  Finset.univ.filter fun label ↦
    label ∉ definition538PhysicalRetainedNormalizedParticleSubset retained

@[simp]
theorem definition538_mem_physicalRetainedNormalizedDiscardedParticleSubset_iff
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (label : Definition46ParticleLabel (s + n)) :
    label ∈
        definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained ↔
      label.1 ∉ Finset.Icc 1
        (definition537PhysicalRetainedParticleCount retained) := by
  simp [definition538PhysicalRetainedNormalizedDiscardedParticleSubset]

/-- The intrinsic retained particle count lies in the ambient sector.  This
records the ambient range needed for the literal interval `[1, |M|_p]`. -/
theorem definition538PhysicalRetainedParticleCount_le_ambient
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    definition537PhysicalRetainedParticleCount retained ≤ s + n := by
  have card_le := Finset.card_le_card
    (definition537PhysicalRetainedLabelSet_subset_Icc retained)
  rw [definition537PhysicalRetainedLabelSet_card retained] at card_le
  simpa using card_le

/-- With the ambient range displayed explicitly, the normalized retained
particle subset has exactly `|M|_p` labels. -/
theorem definition538PhysicalRetainedNormalizedParticleSubset_card
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (particleCount_le_ambient :
      definition537PhysicalRetainedParticleCount retained ≤ s + n) :
    (definition538PhysicalRetainedNormalizedParticleSubset retained).card =
      definition537PhysicalRetainedParticleCount retained := by
  let m := definition537PhysicalRetainedParticleCount retained
  let valueEmbedding : Definition46ParticleLabel m ↪
      Definition46ParticleLabel (s + n) :=
    ⟨fun label ↦ ⟨label.1, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp label.2).1,
          le_trans (Finset.mem_Icc.mp label.2).2
            particleCount_le_ambient⟩⟩,
      by
        intro first second equal
        apply Subtype.ext
        exact congrArg
          (fun label : Definition46ParticleLabel (s + n) ↦ label.1) equal⟩
  have map_eq :
      (Finset.univ : Finset (Definition46ParticleLabel m)).map
          valueEmbedding =
        definition538PhysicalRetainedNormalizedParticleSubset retained := by
    ext label
    constructor
    · intro label_mem
      rw [Finset.mem_map] at label_mem
      obtain ⟨source, _source_mem, rfl⟩ := label_mem
      simp only [definition538PhysicalRetainedNormalizedParticleSubset,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact source.2
    · intro label_mem
      have interval_mem : label.1 ∈ Finset.Icc 1 m := by
        simpa [definition538PhysicalRetainedNormalizedParticleSubset] using
          label_mem
      let source : Definition46ParticleLabel m := ⟨label.1, interval_mem⟩
      rw [Finset.mem_map]
      refine ⟨source, Finset.mem_univ source, ?_⟩
      apply Subtype.ext
      rfl
  rw [← map_eq, Finset.card_map]
  simp [m]

/-! ## Exact restriction of the ambient normalization permutation -/

/-- Membership in the retained subset is transported pointwise to
membership in the normalized initial interval.  The explicit hypothesis is
the paper range `s ≤ |M|_p`. -/
theorem
    definition538PhysicalRetainedNormalizationPermutation_mem_iff
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition46ParticleLabel (s + n)) :
    label ∈ definition538PhysicalRetainedParticleSubset retained ↔
      definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained label ∈
        definition538PhysicalRetainedNormalizedParticleSubset retained := by
  rw [definition538_mem_physicalRetainedParticleSubset_iff,
    definition538_mem_physicalRetainedNormalizedParticleSubset_iff]
  let permutation :=
    definition537PhysicalRetainedNormalizationPermutation retained
  have map_eq :=
    definition537PhysicalRetainedNormalizationPermutation_map_labelSet
      retained s_le_particleCount
  have ambient_apply :=
    definition537PhysicalRetainedNormalizationPermutation_apply_ambient
      retained label
  constructor
  · intro label_mem
    have mapped_mem : permutation label.1 ∈
        (definition537PhysicalRetainedLabelSet retained).map
          permutation.toEmbedding :=
      Finset.mem_map.mpr ⟨label.1, label_mem, rfl⟩
    rw [map_eq] at mapped_mem
    rw [ambient_apply] at mapped_mem
    exact mapped_mem
  · intro normalized_mem
    have mapped_mem : permutation label.1 ∈
        Finset.Icc 1
          (definition537PhysicalRetainedParticleCount retained) := by
      rw [ambient_apply]
      exact normalized_mem
    rw [← map_eq, Finset.mem_map] at mapped_mem
    obtain ⟨source, source_mem, source_eq⟩ := mapped_mem
    have source_eq_label : source = label.1 :=
      permutation.injective source_eq
    simpa [source_eq_label] using source_mem

/-- The one-based normalization permutation maps the quotient-descended
retained particle subset exactly onto the normalized initial interval. -/
theorem definition538PhysicalRetainedNormalizationPermutation_map_subset
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    (definition538PhysicalRetainedParticleSubset retained).map
        (definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained).toEmbedding =
      definition538PhysicalRetainedNormalizedParticleSubset retained := by
  ext label
  rw [Finset.mem_map]
  constructor
  · rintro ⟨source, source_mem, rfl⟩
    exact
      (definition538PhysicalRetainedNormalizationPermutation_mem_iff
        retained s_le_particleCount source).mp source_mem
  · intro target_mem
    let permutation :=
      definition537PhysicalRetainedOneBasedNormalizationPermutation retained
    let source := permutation.symm label
    have normalized_source : permutation source = label :=
      permutation.apply_symm_apply label
    refine ⟨source, ?_, normalized_source⟩
    apply
      (definition538PhysicalRetainedNormalizationPermutation_mem_iff
        retained s_le_particleCount source).mpr
    simpa [permutation, source] using target_mem

/-- The same ambient permutation maps the discarded complement exactly
onto the normalized discarded complement. -/
theorem
    definition538PhysicalRetainedNormalizationPermutation_map_discardedSubset
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    (definition538PhysicalRetainedComplementParticleSubset retained).map
        (definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained).toEmbedding =
      definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained := by
  ext label
  rw [Finset.mem_map]
  constructor
  · rintro ⟨source, source_mem, rfl⟩
    have source_not_mem :
        source ∉ definition538PhysicalRetainedParticleSubset retained := by
      simpa [definition538PhysicalRetainedComplementParticleSubset] using
        source_mem
    have target_not_mem :
        definition537PhysicalRetainedOneBasedNormalizationPermutation
            retained source ∉
          definition538PhysicalRetainedNormalizedParticleSubset retained :=
      mt
        (definition538PhysicalRetainedNormalizationPermutation_mem_iff
          retained s_le_particleCount source).mpr
        source_not_mem
    simpa [definition538PhysicalRetainedNormalizedDiscardedParticleSubset]
      using target_not_mem
  · intro target_mem
    let permutation :=
      definition537PhysicalRetainedOneBasedNormalizationPermutation retained
    let source := permutation.symm label
    have normalized_source : permutation source = label :=
      permutation.apply_symm_apply label
    refine ⟨source, ?_, normalized_source⟩
    have target_not_mem :
        label ∉ definition538PhysicalRetainedNormalizedParticleSubset
          retained := by
      simpa [definition538PhysicalRetainedNormalizedDiscardedParticleSubset]
        using target_mem
    have source_not_mem :
        source ∉ definition538PhysicalRetainedParticleSubset retained := by
      intro source_mem
      have :=
        (definition538PhysicalRetainedNormalizationPermutation_mem_iff
          retained s_le_particleCount source).mp source_mem
      exact target_not_mem (by simpa [permutation, source] using this)
    simpa [definition538PhysicalRetainedComplementParticleSubset] using
      source_not_mem

/-- Pointwise membership transport for the two literal discarded particle
subsets. -/
theorem
    definition538PhysicalRetainedNormalizationPermutation_discarded_mem_iff
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition46ParticleLabel (s + n)) :
    label ∈ definition538PhysicalRetainedComplementParticleSubset retained ↔
      definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained label ∈
        definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained := by
  simpa [definition538PhysicalRetainedComplementParticleSubset,
    definition538PhysicalRetainedNormalizedDiscardedParticleSubset] using
    not_congr
      (definition538PhysicalRetainedNormalizationPermutation_mem_iff
        retained s_le_particleCount label)

/-! ## Selected and complementary label equivalences -/

/-- Restrict the one-based normalization permutation to the retained label
carrier. -/
def definition538PhysicalRetainedSelectedLabelNormalizationEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    Definition51SubsetLabel
        (definition538PhysicalRetainedParticleSubset retained) ≃
      Definition51SubsetLabel
        (definition538PhysicalRetainedNormalizedParticleSubset retained) :=
  Equiv.subtypeEquiv
    (definition537PhysicalRetainedOneBasedNormalizationPermutation retained)
    (definition538PhysicalRetainedNormalizationPermutation_mem_iff
      retained s_le_particleCount)

@[simp]
theorem definition538PhysicalRetainedSelectedLabelNormalizationEquiv_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedParticleSubset retained)) :
    (definition538PhysicalRetainedSelectedLabelNormalizationEquiv
        retained s_le_particleCount label).1 =
      definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained label.1 :=
  rfl

@[simp]
theorem definition538PhysicalRetainedSelectedLabelNormalizationEquiv_symm_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedParticleSubset retained)) :
    ((definition538PhysicalRetainedSelectedLabelNormalizationEquiv
        retained s_le_particleCount).symm label).1 =
      (definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained).symm label.1 :=
  rfl

/-- Restrict the ambient permutation to the two explicit discarded
particle subsets.  This is the literal subtype equivalence complementary to
the retained-subset equivalence. -/
def definition538PhysicalRetainedDiscardedSubsetLabelNormalizationEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    Definition51SubsetLabel
        (definition538PhysicalRetainedComplementParticleSubset retained) ≃
      Definition51SubsetLabel
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) :=
  Equiv.subtypeEquiv
    (definition537PhysicalRetainedOneBasedNormalizationPermutation retained)
    (definition538PhysicalRetainedNormalizationPermutation_discarded_mem_iff
      retained s_le_particleCount)

@[simp]
theorem
    definition538PhysicalRetainedDiscardedSubsetLabelNormalizationEquiv_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedComplementParticleSubset retained)) :
    (definition538PhysicalRetainedDiscardedSubsetLabelNormalizationEquiv
        retained s_le_particleCount label).1 =
      definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained label.1 :=
  rfl

@[simp]
theorem
    definition538PhysicalRetainedDiscardedSubsetLabelNormalizationEquiv_symm_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained)) :
    ((definition538PhysicalRetainedDiscardedSubsetLabelNormalizationEquiv
        retained s_le_particleCount).symm label).1 =
      (definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained).symm label.1 :=
  rfl

/-- Restrict the same permutation to the complementary label carriers. -/
def definition538PhysicalRetainedComplementLabelNormalizationEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    Definition51ComplementLabel
        (definition538PhysicalRetainedParticleSubset retained) ≃
      Definition51ComplementLabel
        (definition538PhysicalRetainedNormalizedParticleSubset retained) :=
  Equiv.subtypeEquiv
    (definition537PhysicalRetainedOneBasedNormalizationPermutation retained)
    (fun label ↦ not_congr
      (definition538PhysicalRetainedNormalizationPermutation_mem_iff
        retained s_le_particleCount label))

@[simp]
theorem definition538PhysicalRetainedComplementLabelNormalizationEquiv_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedParticleSubset retained)) :
    (definition538PhysicalRetainedComplementLabelNormalizationEquiv
        retained s_le_particleCount label).1 =
      definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained label.1 :=
  rfl

@[simp]
theorem definition538PhysicalRetainedComplementLabelNormalizationEquiv_symm_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedNormalizedParticleSubset retained)) :
    ((definition538PhysicalRetainedComplementLabelNormalizationEquiv
        retained s_le_particleCount).symm label).1 =
      (definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained).symm label.1 :=
  rfl

/-! ## Measurable configuration equivalences -/

/-- Push a retained selected configuration to normalized coordinates. -/
def definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    Definition51PartialConfiguration d
        (definition538PhysicalRetainedParticleSubset retained) ≃ᵐ
      Definition51PartialConfiguration d
        (definition538PhysicalRetainedNormalizedParticleSubset retained) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedParticleSubset retained) ↦
        Boltzmann.PhasePoint d)
    (definition538PhysicalRetainedSelectedLabelNormalizationEquiv
      retained s_le_particleCount)

/-- At a normalized retained label, the pushed configuration reads the
source coordinate at the inverse label permutation. -/
@[simp]
theorem
    definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedParticleSubset retained))
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedParticleSubset retained)) :
    definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount configuration label =
      configuration
        ((definition538PhysicalRetainedSelectedLabelNormalizationEquiv
          retained s_le_particleCount).symm label) := by
  simp [definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- The inverse selected-coordinate map reads a normalized configuration at
the forward image of a source retained label. -/
@[simp]
theorem
    definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv_symm_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedParticleSubset retained))
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedParticleSubset retained)) :
    (definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount).symm configuration label =
      configuration
        (definition538PhysicalRetainedSelectedLabelNormalizationEquiv
          retained s_le_particleCount label) := by
  change
    (Equiv.piCongrLeft
      (fun _ : Definition51SubsetLabel
        (definition538PhysicalRetainedNormalizedParticleSubset retained) ↦
          Boltzmann.PhasePoint d)
      (definition538PhysicalRetainedSelectedLabelNormalizationEquiv
        retained s_le_particleCount)).symm configuration label = _
  exact Equiv.piCongrLeft_symm_apply _ _ _ _

/-- Push a discarded configuration to the normalized discarded carrier. -/
def definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    Definition51ComplementConfiguration d
        (definition538PhysicalRetainedParticleSubset retained) ≃ᵐ
      Definition51ComplementConfiguration d
        (definition538PhysicalRetainedNormalizedParticleSubset retained) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Definition51ComplementLabel
      (definition538PhysicalRetainedNormalizedParticleSubset retained) ↦
        Boltzmann.PhasePoint d)
    (definition538PhysicalRetainedComplementLabelNormalizationEquiv
      retained s_le_particleCount)

@[simp]
theorem
    definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedParticleSubset retained))
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedNormalizedParticleSubset retained)) :
    definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount configuration label =
      configuration
        ((definition538PhysicalRetainedComplementLabelNormalizationEquiv
          retained s_le_particleCount).symm label) := by
  simp [definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

@[simp]
theorem
    definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv_symm_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedParticleSubset retained))
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedParticleSubset retained)) :
    (definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount).symm configuration label =
      configuration
        (definition538PhysicalRetainedComplementLabelNormalizationEquiv
          retained s_le_particleCount label) := by
  change
    (Equiv.piCongrLeft
      (fun _ : Definition51ComplementLabel
        (definition538PhysicalRetainedNormalizedParticleSubset retained) ↦
          Boltzmann.PhasePoint d)
      (definition538PhysicalRetainedComplementLabelNormalizationEquiv
        retained s_le_particleCount)).symm configuration label = _
  exact Equiv.piCongrLeft_symm_apply _ _ _ _

/-! ## Compatibility with the ambient configuration permutation -/

/-- The quotient-specialized root-fixed normalization on full physical
configurations.  Its direction is the paper pullback `z maps to z circ pi`.
-/
def definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters) :
    Definition51FullConfiguration d (s + n) ≃ᵐ
      Definition51FullConfiguration d (s + n) :=
  definition537OneBasedTailConfigurationMeasurableEquiv d s
    (definition537PhysicalRetainedFixedCardTailSubset retained)
    (definition537PhysicalRetainedNormalizedTailSubset retained)

/-- Pointwise orientation of the quotient-specialized full-configuration
normalization: the output at `a` reads the input at `pi a`. -/
@[simp]
theorem
    definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (configuration : Definition51FullConfiguration d (s + n))
    (label : Definition46ParticleLabel (s + n)) :
    definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv
        d retained configuration label =
      configuration
        (definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained label) := by
  exact definition537OneBasedTailConfigurationMeasurableEquiv_apply
    (definition537PhysicalRetainedFixedCardTailSubset retained)
    (definition537PhysicalRetainedNormalizedTailSubset retained)
    configuration label

/-- Splitting the pulled-back full configuration over the source retained
subset is exactly inverse transport of the target normalized selected and
complementary restrictions. -/
theorem
    definition538PhysicalRetainedSplitConfiguration_normalization_commutes
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51FullConfiguration d (s + n)) :
    definition51SplitConfiguration
        (definition538PhysicalRetainedParticleSubset retained)
        (definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv
          d retained configuration) =
      ((definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount).symm
        (definition51RestrictConfiguration
          (definition538PhysicalRetainedNormalizedParticleSubset retained)
          configuration),
       (definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount).symm
        (definition51RestrictComplementConfiguration
          (definition538PhysicalRetainedNormalizedParticleSubset retained)
          configuration)) := by
  apply Prod.ext
  · funext label
    change
      definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv
          d retained configuration label.1 =
        (definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount).symm
          (definition51RestrictConfiguration
            (definition538PhysicalRetainedNormalizedParticleSubset retained)
            configuration) label
    rw [definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv_apply,
      definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv_symm_apply]
    rfl
  · funext label
    change
      definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv
          d retained configuration label.1 =
        (definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount).symm
          (definition51RestrictComplementConfiguration
            (definition538PhysicalRetainedNormalizedParticleSubset retained)
            configuration) label
    rw [definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv_apply,
      definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv_symm_apply]
    rfl

/-- Merging normalized selected and discarded coordinates and then pulling
back by the full permutation agrees with inverse coordinate transport
followed by merging over the source retained subset. -/
theorem
    definition538PhysicalRetainedMergeConfiguration_normalization_commutes
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (selected : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedParticleSubset retained))
    (discarded : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedParticleSubset retained)) :
    definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv
        d retained
        (definition51MergeConfiguration
          (definition538PhysicalRetainedNormalizedParticleSubset retained)
          selected discarded) =
      definition51MergeConfiguration
        (definition538PhysicalRetainedParticleSubset retained)
        ((definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount).symm selected)
        ((definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount).symm discarded) := by
  let sourceSubset := definition538PhysicalRetainedParticleSubset retained
  let targetSubset :=
    definition538PhysicalRetainedNormalizedParticleSubset retained
  let selectedEquiv :=
    definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount
  let complementEquiv :=
    definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount
  apply (definition51SplitConfiguration sourceSubset).injective
  rw [definition538PhysicalRetainedSplitConfiguration_normalization_commutes
    retained s_le_particleCount]
  have target_split :=
    (definition51SplitConfiguration targetSubset).apply_symm_apply
      (selected, discarded)
  have target_selected := congrArg Prod.fst target_split
  have target_discarded := congrArg Prod.snd target_split
  have source_split :=
    (definition51SplitConfiguration sourceSubset).apply_symm_apply
      (selectedEquiv.symm selected, complementEquiv.symm discarded)
  change
    (selectedEquiv.symm
        (definition51RestrictConfiguration targetSubset
          (definition51MergeConfiguration targetSubset selected discarded)),
      complementEquiv.symm
        (definition51RestrictComplementConfiguration targetSubset
          (definition51MergeConfiguration targetSubset selected discarded))) =
      definition51SplitConfiguration sourceSubset
        (definition51MergeConfiguration sourceSubset
          (selectedEquiv.symm selected) (complementEquiv.symm discarded))
  have target_selected' :
      definition51RestrictConfiguration targetSubset
          (definition51MergeConfiguration targetSubset selected discarded) =
        selected := by
    change
      ((definition51SplitConfiguration targetSubset)
          ((definition51SplitConfiguration targetSubset).symm
            (selected, discarded))).1 = selected
    exact target_selected
  have target_discarded' :
      definition51RestrictComplementConfiguration targetSubset
          (definition51MergeConfiguration targetSubset selected discarded) =
        discarded := by
    change
      ((definition51SplitConfiguration targetSubset)
          ((definition51SplitConfiguration targetSubset).symm
            (selected, discarded))).2 = discarded
    exact target_discarded
  rw [target_selected', target_discarded']
  exact source_split.symm

/-! ## Exact phase-volume and integral transport -/

/-- Selected-coordinate normalization preserves finite product phase
volume exactly. -/
theorem
    measurePreserving_definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    MeasurePreserving
      (definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedParticleSubset retained) ↦
        Boltzmann.PhasePoint d)
    (definition538PhysicalRetainedSelectedLabelNormalizationEquiv
      retained s_le_particleCount)

/-- Complement-coordinate normalization preserves finite product phase
volume exactly. -/
theorem
    measurePreserving_definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    MeasurePreserving
      (definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Definition51ComplementLabel
      (definition538PhysicalRetainedNormalizedParticleSubset retained) ↦
        Boltzmann.PhasePoint d)
    (definition538PhysicalRetainedComplementLabelNormalizationEquiv
      retained s_le_particleCount)

/-- Integrability is invariant under retained selected-coordinate
normalization. -/
theorem
    definition538_integrable_comp_physicalRetainedSelectedConfigurationNormalization_iff
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (integrand : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedParticleSubset retained) → ℝ) :
    Integrable
        (fun configuration : Definition51PartialConfiguration d
            (definition538PhysicalRetainedParticleSubset retained) ↦
          integrand
            (definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
              d retained s_le_particleCount configuration)) ↔
      Integrable integrand := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount).integrable_comp_emb
      (definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount).measurableEmbedding
      (g := integrand)

/-- Integration is invariant under retained selected-coordinate
normalization. -/
theorem
    definition538_integral_comp_physicalRetainedSelectedConfigurationNormalization
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (integrand : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedParticleSubset retained) → ℝ) :
    (∫ configuration : Definition51PartialConfiguration d
        (definition538PhysicalRetainedParticleSubset retained),
      integrand
        (definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount configuration) ∂volume) =
      ∫ configuration : Definition51PartialConfiguration d
        (definition538PhysicalRetainedNormalizedParticleSubset retained),
        integrand configuration ∂volume := by
  exact
    (measurePreserving_definition538PhysicalRetainedSelectedConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount).integral_comp' integrand

/-- Integrability is invariant under normalization of discarded
coordinates. -/
theorem
    definition538_integrable_comp_physicalRetainedComplementConfigurationNormalization_iff
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (integrand : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedParticleSubset retained) → ℝ) :
    Integrable
        (fun configuration : Definition51ComplementConfiguration d
            (definition538PhysicalRetainedParticleSubset retained) ↦
          integrand
            (definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
              d retained s_le_particleCount configuration)) ↔
      Integrable integrand := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount).integrable_comp_emb
      (definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount).measurableEmbedding
      (g := integrand)

/-- Integration is invariant under normalization of discarded
coordinates. -/
theorem
    definition538_integral_comp_physicalRetainedComplementConfigurationNormalization
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (integrand : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedParticleSubset retained) → ℝ) :
    (∫ configuration : Definition51ComplementConfiguration d
        (definition538PhysicalRetainedParticleSubset retained),
      integrand
        (definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount configuration) ∂volume) =
      ∫ configuration : Definition51ComplementConfiguration d
        (definition538PhysicalRetainedNormalizedParticleSubset retained),
        integrand configuration ∂volume := by
  exact
    (measurePreserving_definition538PhysicalRetainedComplementConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount).integral_comp' integrand

end

end Boltzmann.HardSphere
