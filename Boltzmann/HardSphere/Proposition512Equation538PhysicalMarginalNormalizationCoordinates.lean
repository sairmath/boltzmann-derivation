module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedNormalizationCoordinates

/-!
# Direct normalization coordinates for the physical marginal split

In the physical marginal occurring in equation (5.38), the selected subset
`lambda` is the set of particles discarded from a strict retained class.  Its
complement is therefore the retained configuration.  This file expresses the
root-fixed normalization permutation directly in those two carriers.

The source selected subset is
`definition538PhysicalRetainedComplementParticleSubset retained`, and the
target selected subset is
`definition538PhysicalRetainedNormalizedDiscardedParticleSubset retained`.
The induced configuration maps run from source coordinates to normalized
coordinates.  Thus their value at a normalized label is the source value at
the inverse ambient permutation.

The full-configuration equivalence already used for normalization has the
opposite semantic direction: its forward map is precomposition by the ambient
permutation.  Consequently the merge formula below uses its inverse.  All
coordinate changes preserve finite-product phase volume exactly.  No density,
flow, molecule, Penrose, or integrand covariance statement is made here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-! ## Label equivalences for the marginal split -/

/-- The selected labels in the physical marginal are precisely the discarded
labels.  Their normalization equivalence is the explicit discarded-subset
restriction constructed from the ambient root-fixed permutation. -/
def definition538PhysicalMarginalDiscardedLabelNormalizationEquiv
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
  definition538PhysicalRetainedDiscardedSubsetLabelNormalizationEquiv
    retained s_le_particleCount

@[simp]
theorem definition538PhysicalMarginalDiscardedLabelNormalizationEquiv_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedComplementParticleSubset retained)) :
    (definition538PhysicalMarginalDiscardedLabelNormalizationEquiv
        retained s_le_particleCount label).1 =
      definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained label.1 :=
  rfl

@[simp]
theorem
    definition538PhysicalMarginalDiscardedLabelNormalizationEquiv_symm_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained)) :
    ((definition538PhysicalMarginalDiscardedLabelNormalizationEquiv
        retained s_le_particleCount).symm label).1 =
      (definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained).symm label.1 :=
  rfl

/-- Restrict the same ambient permutation to the complements of the two
discarded subsets.  These are the retained-label carriers in the actual
marginal split. -/
def definition538PhysicalMarginalRetainedLabelNormalizationEquiv
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    Definition51ComplementLabel
        (definition538PhysicalRetainedComplementParticleSubset retained) ≃
      Definition51ComplementLabel
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) :=
  Equiv.subtypeEquiv
    (definition537PhysicalRetainedOneBasedNormalizationPermutation retained)
    (fun label ↦ not_congr
      (definition538PhysicalRetainedNormalizationPermutation_discarded_mem_iff
        retained s_le_particleCount label))

@[simp]
theorem definition538PhysicalMarginalRetainedLabelNormalizationEquiv_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedComplementParticleSubset retained)) :
    (definition538PhysicalMarginalRetainedLabelNormalizationEquiv
        retained s_le_particleCount label).1 =
      definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained label.1 :=
  rfl

@[simp]
theorem definition538PhysicalMarginalRetainedLabelNormalizationEquiv_symm_apply
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained)) :
    ((definition538PhysicalMarginalRetainedLabelNormalizationEquiv
        retained s_le_particleCount).symm label).1 =
      (definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained).symm label.1 :=
  rfl

/-! ## Direct configuration equivalences -/

/-- Normalize the selected discarded configuration in the physical marginal
split. -/
def definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    Definition51PartialConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained) ≃ᵐ
      Definition51PartialConfiguration d
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained) ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalDiscardedLabelNormalizationEquiv
      retained s_le_particleCount)

/-- A normalized discarded coordinate reads the source coordinate at the
inverse ambient permutation. -/
@[simp]
theorem
    definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained))
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained)) :
    definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount configuration label =
      configuration
        ((definition538PhysicalMarginalDiscardedLabelNormalizationEquiv
          retained s_le_particleCount).symm label) := by
  simp [definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- The inverse discarded-coordinate map reads a normalized configuration at
the forward image of a source discarded label. -/
@[simp]
theorem
    definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv_symm_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained))
    (label : Definition51SubsetLabel
      (definition538PhysicalRetainedComplementParticleSubset retained)) :
    (definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount).symm configuration label =
      configuration
        (definition538PhysicalMarginalDiscardedLabelNormalizationEquiv
          retained s_le_particleCount label) := by
  change
    (Equiv.piCongrLeft
      (fun _ : Definition51SubsetLabel
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) ↦ Boltzmann.PhasePoint d)
      (definition538PhysicalMarginalDiscardedLabelNormalizationEquiv
        retained s_le_particleCount)).symm configuration label = _
  exact Equiv.piCongrLeft_symm_apply _ _ _ _

/-- Normalize the complementary retained configuration in the physical
marginal split. -/
def definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained) ≃ᵐ
      Definition51ComplementConfiguration d
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Definition51ComplementLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained) ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalRetainedLabelNormalizationEquiv
      retained s_le_particleCount)

/-- A normalized retained coordinate reads the source retained coordinate at
the inverse ambient permutation. -/
@[simp]
theorem
    definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained))
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained)) :
    definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount configuration label =
      configuration
        ((definition538PhysicalMarginalRetainedLabelNormalizationEquiv
          retained s_le_particleCount).symm label) := by
  simp [definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- The inverse retained-coordinate map reads a normalized configuration at
the forward image of a source retained label. -/
@[simp]
theorem
    definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv_symm_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained))
    (label : Definition51ComplementLabel
      (definition538PhysicalRetainedComplementParticleSubset retained)) :
    (definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount).symm configuration label =
      configuration
        (definition538PhysicalMarginalRetainedLabelNormalizationEquiv
          retained s_le_particleCount label) := by
  change
    (Equiv.piCongrLeft
      (fun _ : Definition51ComplementLabel
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained) ↦ Boltzmann.PhasePoint d)
      (definition538PhysicalMarginalRetainedLabelNormalizationEquiv
        retained s_le_particleCount)).symm configuration label = _
  exact Equiv.piCongrLeft_symm_apply _ _ _ _

/-! ## Compatibility with the full normalization -/

/-- The inverse full normalization sends a source configuration to normalized
coordinates by precomposition with the inverse ambient permutation. -/
@[simp]
theorem
    definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv_symm_apply
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (configuration : Definition51FullConfiguration d (s + n))
    (label : Definition46ParticleLabel (s + n)) :
    (definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv
        d retained).symm configuration label =
      configuration
        ((definition537PhysicalRetainedOneBasedNormalizationPermutation
          retained).symm label) := by
  change
    (Equiv.piCongrLeft
      (fun _ : Definition46ParticleLabel (s + n) ↦ Boltzmann.PhasePoint d)
      (definition537PhysicalRetainedOneBasedNormalizationPermutation
        retained).symm).symm configuration label = _
  exact Equiv.piCongrLeft_symm_apply _ _ _ _

/-- Exact source-to-normalized merge compatibility for the actual marginal
split.  The selected input is the discarded configuration and the
complementary input is the retained configuration. -/
theorem definition538PhysicalMarginalMergeConfiguration_normalization_commutes
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (discardedConfiguration : Definition51PartialConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained))
    (retainedConfiguration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset retained)) :
    (definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv
        d retained).symm
        (definition51MergeConfiguration
          (definition538PhysicalRetainedComplementParticleSubset retained)
          discardedConfiguration retainedConfiguration) =
      definition51MergeConfiguration
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained)
        (definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount discardedConfiguration)
        (definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount retainedConfiguration) := by
  funext label
  rw [definition538PhysicalRetainedFullConfigurationNormalizationMeasurableEquiv_symm_apply]
  by_cases target_mem :
      label ∈
        definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained
  · have source_mem :
        (definition537PhysicalRetainedOneBasedNormalizationPermutation
            retained).symm label ∈
          definition538PhysicalRetainedComplementParticleSubset retained := by
      apply
        (definition538PhysicalRetainedNormalizationPermutation_discarded_mem_iff
          retained s_le_particleCount
          ((definition537PhysicalRetainedOneBasedNormalizationPermutation
            retained).symm label)).mpr
      simpa using target_mem
    rw [definition51MergeConfiguration_apply_mem _ _ _ _ source_mem,
      definition51MergeConfiguration_apply_mem _ _ _ _ target_mem,
      definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv_apply]
    congr 1
  · have source_not_mem :
        (definition537PhysicalRetainedOneBasedNormalizationPermutation
            retained).symm label ∉
          definition538PhysicalRetainedComplementParticleSubset retained := by
      intro source_mem
      have normalized_mem :=
        (definition538PhysicalRetainedNormalizationPermutation_discarded_mem_iff
          retained s_le_particleCount
          ((definition537PhysicalRetainedOneBasedNormalizationPermutation
            retained).symm label)).mp source_mem
      exact target_mem (by simpa using normalized_mem)
    rw [definition51MergeConfiguration_apply_not_mem _ _ _ _ source_not_mem,
      definition51MergeConfiguration_apply_not_mem _ _ _ _ target_mem,
      definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv_apply]
    congr 1

/-! ## Exact phase-volume and integral transport -/

/-- Direct normalization of the selected discarded coordinates preserves
finite-product phase volume. -/
theorem
    measurePreserving_definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    MeasurePreserving
      (definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Definition51SubsetLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained) ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalDiscardedLabelNormalizationEquiv
      retained s_le_particleCount)

/-- Direct normalization of the complementary retained coordinates preserves
finite-product phase volume. -/
theorem
    measurePreserving_definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
    (d : ℕ) {ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained) :
    MeasurePreserving
      (definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Definition51ComplementLabel
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained) ↦ Boltzmann.PhasePoint d)
    (definition538PhysicalMarginalRetainedLabelNormalizationEquiv
      retained s_le_particleCount)

/-- Integrability is invariant under direct normalization of the selected
discarded coordinates. -/
theorem
    definition538_integrable_comp_physicalMarginalDiscardedConfigurationNormalization_iff
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (integrand : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained) → ℝ) :
    Integrable
        (fun configuration : Definition51PartialConfiguration d
            (definition538PhysicalRetainedComplementParticleSubset retained) ↦
          integrand
            (definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
              d retained s_le_particleCount configuration)) ↔
      Integrable integrand := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount).integrable_comp_emb
      (definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount).measurableEmbedding
      (g := integrand)

/-- Integration is invariant under direct normalization of the selected
discarded coordinates. -/
theorem
    definition538_integral_comp_physicalMarginalDiscardedConfigurationNormalization
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (integrand : Definition51PartialConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained) → ℝ) :
    (∫ configuration : Definition51PartialConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained),
      integrand
        (definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount configuration) ∂volume) =
      ∫ configuration : Definition51PartialConfiguration d
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained), integrand configuration ∂volume := by
  exact
    (measurePreserving_definition538PhysicalMarginalDiscardedConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount).integral_comp' integrand

/-- Integrability is invariant under direct normalization of the
complementary retained coordinates. -/
theorem
    definition538_integrable_comp_physicalMarginalRetainedConfigurationNormalization_iff
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (integrand : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained) → ℝ) :
    Integrable
        (fun configuration : Definition51ComplementConfiguration d
            (definition538PhysicalRetainedComplementParticleSubset retained) ↦
          integrand
            (definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
              d retained s_le_particleCount configuration)) ↔
      Integrable integrand := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount).integrable_comp_emb
      (definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
        d retained s_le_particleCount).measurableEmbedding
      (g := integrand)

/-- Integration is invariant under direct normalization of the complementary
retained coordinates. -/
theorem
    definition538_integral_comp_physicalMarginalRetainedConfigurationNormalization
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (s_le_particleCount :
      s ≤ definition537PhysicalRetainedParticleCount retained)
    (integrand : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
        retained) → ℝ) :
    (∫ configuration : Definition51ComplementConfiguration d
        (definition538PhysicalRetainedComplementParticleSubset retained),
      integrand
        (definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
          d retained s_le_particleCount configuration) ∂volume) =
      ∫ configuration : Definition51ComplementConfiguration d
        (definition538PhysicalRetainedNormalizedDiscardedParticleSubset
          retained), integrand configuration ∂volume := by
  exact
    (measurePreserving_definition538PhysicalMarginalRetainedConfigurationNormalizationMeasurableEquiv
      d retained s_le_particleCount).integral_comp' integrand

end

end Boltzmann.HardSphere
