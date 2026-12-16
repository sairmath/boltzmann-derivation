module

public import Boltzmann.Statistical.ConfigurationAppend
public import Boltzmann.Molecule.BareExtendedFiniteHistoryNullImage
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence

/-!
# Physical relabeling and outer-null images

The existing physical action is precomposition by a permutation of `Fin N`.
Its inverse therefore gives the image-volume identity for arbitrary sets,
without a measurability assumption on those sets. This is stronger than
an input-side almost-everywhere statement and is used on both sides of
the original-fiber comparison.

The existing fixed-query E null-image theorem is exposed for every particle
count by the empty physical collision-word incidence, whose line count is
definitionally `N`. Positivity is derived from the unchanged Alexander
context. The E map has its existing identity fallback; no assertion about
arbitrary bad-state fallback images is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open MeasureTheory

/-- The existing physical relabeling is a measurable embedding. -/
theorem measurableEmbedding_relabelConfiguration
    {d N : ℕ} (permutation : Equiv.Perm (Fin N)) :
    MeasurableEmbedding (relabelConfiguration (d := d) permutation) := by
  have same : (configurationRelabelMeasurableEquiv (d := d) permutation :
      Configuration d N → Configuration d N) = relabelConfiguration permutation := by
    funext initial
    exact configurationRelabelMeasurableEquiv_apply permutation initial
  rw [← same]
  exact (configurationRelabelMeasurableEquiv permutation).measurableEmbedding

/-- Physical relabeling preserves the outer volume of every set, including
sets for which no measurability certificate is supplied. -/
theorem volume_relabelConfiguration_image
    {d N : ℕ} (permutation : Equiv.Perm (Fin N))
    (source : Set (Configuration d N)) :
    volume (relabelConfiguration permutation '' source) = volume source := by
  have image : relabelConfiguration permutation '' source =
      relabelConfiguration permutation.symm ⁻¹' source := by
    ext initial
    constructor
    · rintro ⟨original, member, rfl⟩
      simpa only [Set.mem_preimage, relabelConfiguration_symm] using member
    · intro member
      refine ⟨relabelConfiguration permutation.symm initial, member, ?_⟩
      simpa only [Equiv.symm_symm] using
        relabelConfiguration_symm permutation.symm initial
  rw [image]
  exact (measurePreserving_relabelConfiguration permutation.symm).measure_preimage_emb
    (measurableEmbedding_relabelConfiguration permutation.symm) source

/-- In particular, relabeling sends arbitrary outer-null sets to outer-null
sets; the same statement applies to the inverse physical permutation. -/
theorem volume_relabelConfiguration_image_eq_zero
    {d N : ℕ} (permutation : Equiv.Perm (Fin N))
    (source : Set (Configuration d N)) (null : volume source = 0) :
    volume (relabelConfiguration permutation '' source) = 0 := by
  rw [volume_relabelConfiguration_image, null]

end Boltzmann.Statistical

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

/-- The established fixed-query identity-fallback E null-image law for an
arbitrary physical particle count, with positivity from the existing context. -/
theorem volume_extendedAEFlowMap_image_eq_zero_physicalLabels
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (exceptional : Set (Configuration d N))
    (null : volume exceptional = 0) :
    volume (input.extendedAERealization.flowMap query '' exceptional) = 0 := by
  let M := physicalCollisionWordRawIncidence (N := N) []
  have dimensionPositive : 0 < d :=
    lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) context.dimension_at_least_two
  exact input.volume_extendedAEFlowMap_image_eq_zero (M := M)
    dimensionPositive context.epsilon_pos query exceptional null

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
