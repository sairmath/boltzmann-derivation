module

public import Boltzmann.HardSphere.PartialDynamics
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Measure-preserving subset configuration coordinates

The proof of Proposition 5.12 repeatedly changes between the literal
one-based configuration carrier of Definition 5.1, the zero-based carrier
used by the modified dynamics, and the selected/complementary coordinate
blocks determined by a particle subset.  This file records those changes of
coordinates as measurable equivalences and proves that they preserve the
exact product Lebesgue volume.

The splitting theorem is unconditional.  It is the specialization of
mathlib's finite-product decomposition to membership in a literal particle
subset, so no additional measure-factorization boundary is required.
Nothing in this file asserts a dynamical compatibility, a Fubini theorem for
an infinite operator series, or any molecule-label reindexing.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-! ## A measurable form of the generic finite-label adapter -/

/-- The canonical finite-label adapter as a measurable equivalence. -/
noncomputable def canonicalFiniteLabelConfigurationMeasurableEquiv
    (d : ℕ) (Label : Type*) [Fintype Label] :
    FiniteLabelConfiguration d Label ≃ᵐ
      Boltzmann.Configuration d (Fintype.card Label) where
  toEquiv := canonicalFiniteLabelConfigurationEquiv d Label
  measurable_toFun := by
    change Measurable
      (fun z : FiniteLabelConfiguration d Label ↦
        fun i ↦ z ((Fintype.equivFin Label).symm i))
    fun_prop
  measurable_invFun := by
    change Measurable
      (fun z : Boltzmann.Configuration d (Fintype.card Label) ↦
        fun label ↦ z (Fintype.equivFin Label label))
    fun_prop

@[simp]
theorem canonicalFiniteLabelConfigurationMeasurableEquiv_apply
    (d : ℕ) (Label : Type*) [Fintype Label]
    (z : FiniteLabelConfiguration d Label) :
    canonicalFiniteLabelConfigurationMeasurableEquiv d Label z =
      canonicalFiniteLabelConfigurationEquiv d Label z :=
  rfl

theorem canonicalFiniteLabelConfigurationMeasurableEquiv_coe
    (d : ℕ) (Label : Type*) [Fintype Label] :
    (canonicalFiniteLabelConfigurationMeasurableEquiv d Label :
        FiniteLabelConfiguration d Label →
          Boltzmann.Configuration d (Fintype.card Label)) =
      canonicalFiniteLabelConfigurationEquiv d Label := by
  funext z
  rfl

/-- The underlying canonical finite-label adapter is a measurable
embedding. -/
theorem measurableEmbedding_canonicalFiniteLabelConfigurationEquiv
    (d : ℕ) (Label : Type*) [Fintype Label] :
    MeasurableEmbedding (canonicalFiniteLabelConfigurationEquiv d Label) := by
  rw [← canonicalFiniteLabelConfigurationMeasurableEquiv_coe d Label]
  exact (canonicalFiniteLabelConfigurationMeasurableEquiv d Label).measurableEmbedding

/-- Canonical finite-label reindexing preserves product phase volume. -/
theorem measurePreserving_canonicalFiniteLabelConfigurationEquiv
    (d : ℕ) (Label : Type*) [Fintype Label] :
    MeasurePreserving (canonicalFiniteLabelConfigurationEquiv d Label) := by
  have source := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin (Fintype.card Label) ↦ Boltzmann.PhasePoint d)
    (Fintype.equivFin Label)
  refine source.congr
    (measurableEmbedding_canonicalFiniteLabelConfigurationEquiv
      d Label).measurable ?_
  filter_upwards [] with z
  funext i
  simp [canonicalFiniteLabelConfigurationEquiv,
    finiteLabelConfigurationEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-! ## Full one-based and zero-based coordinates -/

/-- The exact one-based/zero-based full-configuration equivalence, equipped
with its product measurable structures. -/
def definition51FullConfigurationMeasurableEquiv (d N : ℕ) :
    Definition51FullConfiguration d N ≃ᵐ Boltzmann.Configuration d N :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin N ↦ Boltzmann.PhasePoint d)
    (definition46ParticleLabelEquivFin N)

@[simp]
theorem definition51FullConfigurationMeasurableEquiv_apply
    {d N : ℕ} (z : Definition51FullConfiguration d N) :
    definition51FullConfigurationMeasurableEquiv d N z =
      definition51FullConfigurationEquiv d N z :=
  rfl

/-- The literal one-based/zero-based full-configuration relabeling preserves
the exact product phase volume. -/
theorem measurePreserving_definition51FullConfigurationEquiv (d N : ℕ) :
    MeasurePreserving (definition51FullConfigurationEquiv d N) := by
  change MeasurePreserving (definition51FullConfigurationMeasurableEquiv d N)
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin N ↦ Boltzmann.PhasePoint d)
    (definition46ParticleLabelEquivFin N)

/-- Integrability is invariant under the full one-based/zero-based change of
coordinates. -/
theorem integrable_comp_definition51FullConfigurationEquiv_iff
    {d N : ℕ} (f : Boltzmann.Configuration d N → ℝ) :
    Integrable
        (fun z : Definition51FullConfiguration d N ↦
          f (definition51FullConfigurationEquiv d N z)) ↔
      Integrable f := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition51FullConfigurationEquiv d N
      |>.integrable_comp_emb
        (definition51FullConfigurationMeasurableEquiv d N).measurableEmbedding
        (g := f))

/-- Integration is invariant under the full one-based/zero-based change of
coordinates. -/
theorem integral_comp_definition51FullConfigurationEquiv
    {d N : ℕ} (f : Boltzmann.Configuration d N → ℝ) :
    (∫ z : Definition51FullConfiguration d N,
        f (definition51FullConfigurationEquiv d N z) ∂volume) =
      ∫ z : Boltzmann.Configuration d N, f z ∂volume := by
  simpa only [definition51FullConfigurationMeasurableEquiv_apply] using
    (measurePreserving_definition51FullConfigurationEquiv d N
      |>.integral_comp'
        (f := definition51FullConfigurationMeasurableEquiv d N) f)

/-! ## Canonical selected and complementary coordinates -/

/-- The selected-coordinate adapter as a measurable equivalence.  Its
underlying equivalence is exactly `definition51SubsetConfigurationEquiv`. -/
noncomputable def definition51SubsetConfigurationMeasurableEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Definition51PartialConfiguration d lambda ≃ᵐ
      Boltzmann.Configuration d
        (Fintype.card (Definition51SubsetLabel lambda)) :=
  canonicalFiniteLabelConfigurationMeasurableEquiv d
    (Definition51SubsetLabel lambda)

@[simp]
theorem definition51SubsetConfigurationMeasurableEquiv_apply
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (z : Definition51PartialConfiguration d lambda) :
    definition51SubsetConfigurationMeasurableEquiv d lambda z =
      definition51SubsetConfigurationEquiv d lambda z :=
  rfl

/-- Canonical selected-coordinate reindexing preserves product phase
volume. -/
theorem measurePreserving_definition51SubsetConfigurationEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurePreserving (definition51SubsetConfigurationEquiv d lambda) :=
  measurePreserving_canonicalFiniteLabelConfigurationEquiv d
    (Definition51SubsetLabel lambda)

/-- The existing selected-coordinate adapter is a measurable embedding. -/
theorem measurableEmbedding_definition51SubsetConfigurationEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurableEmbedding (definition51SubsetConfigurationEquiv d lambda) :=
  measurableEmbedding_canonicalFiniteLabelConfigurationEquiv d
    (Definition51SubsetLabel lambda)

/-- Integrability is invariant under canonical selected-coordinate
reindexing. -/
theorem integrable_comp_definition51SubsetConfigurationEquiv_iff
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (f : Boltzmann.Configuration d
      (Fintype.card (Definition51SubsetLabel lambda)) → ℝ) :
    Integrable
        (fun z : Definition51PartialConfiguration d lambda ↦
          f (definition51SubsetConfigurationEquiv d lambda z)) ↔
      Integrable f := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition51SubsetConfigurationEquiv d lambda
      |>.integrable_comp_emb
        (measurableEmbedding_definition51SubsetConfigurationEquiv d lambda)
        (g := f))

/-- Integration is invariant under canonical selected-coordinate
reindexing. -/
theorem integral_comp_definition51SubsetConfigurationEquiv
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (f : Boltzmann.Configuration d
      (Fintype.card (Definition51SubsetLabel lambda)) → ℝ) :
    (∫ z : Definition51PartialConfiguration d lambda,
        f (definition51SubsetConfigurationEquiv d lambda z) ∂volume) =
      ∫ z : Boltzmann.Configuration d
        (Fintype.card (Definition51SubsetLabel lambda)), f z ∂volume := by
  exact (measurePreserving_definition51SubsetConfigurationEquiv d lambda
    |>.integral_comp
      (measurableEmbedding_definition51SubsetConfigurationEquiv d lambda) f)

/-- The canonical zero-based enumeration of complementary coordinates. -/
noncomputable def definition51ComplementConfigurationEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Definition51ComplementConfiguration d lambda ≃
      Boltzmann.Configuration d
        (Fintype.card (Definition51ComplementLabel lambda)) :=
  canonicalFiniteLabelConfigurationEquiv d
    (Definition51ComplementLabel lambda)

/-- The complementary-coordinate adapter as a measurable equivalence. -/
noncomputable def definition51ComplementConfigurationMeasurableEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Definition51ComplementConfiguration d lambda ≃ᵐ
      Boltzmann.Configuration d
        (Fintype.card (Definition51ComplementLabel lambda)) :=
  canonicalFiniteLabelConfigurationMeasurableEquiv d
    (Definition51ComplementLabel lambda)

@[simp]
theorem definition51ComplementConfigurationMeasurableEquiv_apply
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (z : Definition51ComplementConfiguration d lambda) :
    definition51ComplementConfigurationMeasurableEquiv d lambda z =
      definition51ComplementConfigurationEquiv d lambda z :=
  rfl

/-- Canonical complementary-coordinate reindexing preserves product phase
volume. -/
theorem measurePreserving_definition51ComplementConfigurationEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurePreserving (definition51ComplementConfigurationEquiv d lambda) :=
  measurePreserving_canonicalFiniteLabelConfigurationEquiv d
    (Definition51ComplementLabel lambda)

/-- The complementary-coordinate adapter is a measurable embedding. -/
theorem measurableEmbedding_definition51ComplementConfigurationEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurableEmbedding
      (definition51ComplementConfigurationEquiv d lambda) :=
  measurableEmbedding_canonicalFiniteLabelConfigurationEquiv d
    (Definition51ComplementLabel lambda)

/-- Integrability is invariant under canonical complementary-coordinate
reindexing. -/
theorem integrable_comp_definition51ComplementConfigurationEquiv_iff
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (f : Boltzmann.Configuration d
      (Fintype.card (Definition51ComplementLabel lambda)) → ℝ) :
    Integrable
        (fun z : Definition51ComplementConfiguration d lambda ↦
          f (definition51ComplementConfigurationEquiv d lambda z)) ↔
      Integrable f := by
  simpa only [Function.comp_def] using
    (measurePreserving_definition51ComplementConfigurationEquiv d lambda
      |>.integrable_comp_emb
        (measurableEmbedding_definition51ComplementConfigurationEquiv
          d lambda)
        (g := f))

/-- Integration is invariant under canonical complementary-coordinate
reindexing. -/
theorem integral_comp_definition51ComplementConfigurationEquiv
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (f : Boltzmann.Configuration d
      (Fintype.card (Definition51ComplementLabel lambda)) → ℝ) :
    (∫ z : Definition51ComplementConfiguration d lambda,
        f (definition51ComplementConfigurationEquiv d lambda z) ∂volume) =
      ∫ z : Boltzmann.Configuration d
        (Fintype.card (Definition51ComplementLabel lambda)), f z ∂volume := by
  exact (measurePreserving_definition51ComplementConfigurationEquiv d lambda
    |>.integral_comp
      (measurableEmbedding_definition51ComplementConfigurationEquiv
        d lambda) f)

/-! ## Selected/complementary product coordinates -/

/-- Splitting a full configuration into selected and complementary blocks,
as a measurable equivalence. -/
noncomputable def definition51SplitConfigurationMeasurableEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Definition51FullConfiguration d N ≃ᵐ
      Definition51PartialConfiguration d lambda ×
        Definition51ComplementConfiguration d lambda :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Definition46ParticleLabel N ↦ Boltzmann.PhasePoint d)
    (fun label ↦ label ∈ lambda)

@[simp]
theorem definition51SplitConfigurationMeasurableEquiv_apply
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (z : Definition51FullConfiguration d N) :
    definition51SplitConfigurationMeasurableEquiv d lambda z =
      definition51SplitConfiguration lambda z :=
  rfl

/-- The inverse measurable block equivalence is the existing merge map. -/
@[simp]
theorem definition51SplitConfigurationMeasurableEquiv_symm_apply
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (parts : Definition51PartialConfiguration d lambda ×
      Definition51ComplementConfiguration d lambda) :
    (definition51SplitConfigurationMeasurableEquiv d lambda).symm parts =
      definition51MergeConfiguration lambda parts.1 parts.2 := by
  rfl

/-- The measurable split equivalence preserves the exact product phase
volume.  The proof is specialized to the existing finset-subtype instance,
so the resulting measures are literally the ones used by the selected and
complementary configuration types. -/
theorem measurePreserving_definition51SplitConfigurationMeasurableEquiv
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurePreserving
      (definition51SplitConfigurationMeasurableEquiv d lambda)
      (volume : Measure (Definition51FullConfiguration d N))
      ((volume : Measure (Definition51PartialConfiguration d lambda)).prod
        (volume : Measure
          (Definition51ComplementConfiguration d lambda))) := by
  letI : SigmaFinite
      (volume : Measure (Definition51ComplementConfiguration d lambda)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Definition51ComplementLabel lambda ↦
        (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Definition51ComplementLabel lambda ↦
        (volume : Measure (Boltzmann.PhasePoint d)))
  let inverse :=
    (definition51SplitConfigurationMeasurableEquiv d lambda).symm
  refine MeasurePreserving.symm inverse ?_
  refine ⟨inverse.measurable, (Measure.pi_eq fun sets _ ↦ ?_).symm⟩
  have preimage_eq : inverse ⁻¹' Set.pi Set.univ sets =
      (Set.pi Set.univ
          fun label : Definition51SubsetLabel lambda ↦ sets label) ×ˢ
        Set.pi Set.univ
          fun label : Definition51ComplementLabel lambda ↦ sets label :=
    Equiv.preimage_piEquivPiSubtypeProd_symm_pi
      (fun label : Definition46ParticleLabel N ↦ label ∈ lambda) sets
  rw [inverse.map_apply, preimage_eq, Measure.prod_prod,
    show (volume : Measure (Definition51PartialConfiguration d lambda)) =
        Measure.pi (fun _ : Definition51SubsetLabel lambda ↦
          (volume : Measure (Boltzmann.PhasePoint d))) from
      MeasureTheory.volume_pi,
    show (volume : Measure (Definition51ComplementConfiguration d lambda)) =
        Measure.pi (fun _ : Definition51ComplementLabel lambda ↦
          (volume : Measure (Boltzmann.PhasePoint d))) from
      MeasureTheory.volume_pi,
    Measure.pi_pi, Measure.pi_pi]
  classical
  calc
    (∏ label : Definition51SubsetLabel lambda, volume (sets label)) *
          ∏ label : Definition51ComplementLabel lambda,
            volume (sets label) =
        (∏ label ∈ lambda, volume (sets label)) *
          ∏ label ∈ lambdaᶜ, volume (sets label) := by
      rw [Finset.prod_subtype (p := fun label ↦ label ∈ lambda)
          lambda (by simp) (fun label ↦ volume (sets label)),
        Finset.prod_subtype (p := fun label ↦ label ∉ lambda)
          lambdaᶜ (by simp) (fun label ↦ volume (sets label))]
    _ = ∏ label, volume (sets label) :=
      Finset.prod_mul_prod_compl lambda
        (fun label ↦ volume (sets label))

/-- The existing pure split map is a measurable embedding. -/
theorem measurableEmbedding_definition51SplitConfiguration
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurableEmbedding (definition51SplitConfiguration (d := d) lambda) := by
  have coe_eq :
      (definition51SplitConfiguration (d := d) lambda :
          Definition51FullConfiguration d N →
            Definition51PartialConfiguration d lambda ×
              Definition51ComplementConfiguration d lambda) =
        definition51SplitConfigurationMeasurableEquiv d lambda := by
    funext z
    rfl
  rw [coe_eq]
  exact (definition51SplitConfigurationMeasurableEquiv d lambda).measurableEmbedding

/-- Splitting selected and complementary coordinates preserves the exact
product phase volume. -/
theorem measurePreserving_definition51SplitConfiguration
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurePreserving (definition51SplitConfiguration (d := d) lambda)
      (volume : Measure (Definition51FullConfiguration d N))
      ((volume : Measure (Definition51PartialConfiguration d lambda)).prod
        (volume : Measure
          (Definition51ComplementConfiguration d lambda))) := by
  refine (measurePreserving_definition51SplitConfigurationMeasurableEquiv
    d lambda).congr
      (measurableEmbedding_definition51SplitConfiguration d lambda).measurable ?_
  filter_upwards [] with z
  rfl

/-- Merging selected and complementary coordinates preserves product phase
volume in the reverse direction. -/
theorem measurableEmbedding_definition51MergeConfiguration
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurableEmbedding
      (fun parts : Definition51PartialConfiguration d lambda ×
          Definition51ComplementConfiguration d lambda ↦
        definition51MergeConfiguration lambda parts.1 parts.2) := by
  have coe_eq :
      (fun parts : Definition51PartialConfiguration d lambda ×
          Definition51ComplementConfiguration d lambda ↦
        definition51MergeConfiguration lambda parts.1 parts.2) =
        (definition51SplitConfigurationMeasurableEquiv d lambda).symm := by
    funext parts
    rfl
  rw [coe_eq]
  exact (definition51SplitConfigurationMeasurableEquiv d lambda).symm.measurableEmbedding

theorem measurePreserving_definition51MergeConfiguration
    (d : ℕ) {N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasurePreserving
      (fun parts : Definition51PartialConfiguration d lambda ×
          Definition51ComplementConfiguration d lambda ↦
        definition51MergeConfiguration lambda parts.1 parts.2)
      ((volume : Measure (Definition51PartialConfiguration d lambda)).prod
        (volume : Measure
          (Definition51ComplementConfiguration d lambda)))
      (volume : Measure (Definition51FullConfiguration d N)) := by
  refine (measurePreserving_definition51SplitConfigurationMeasurableEquiv
    d lambda).symm.congr
      (measurableEmbedding_definition51MergeConfiguration d lambda).measurable ?_
  filter_upwards [] with parts
  rfl

/-- Integrability on the full configuration is equivalent to integrability
after splitting into selected and complementary blocks. -/
theorem integrable_comp_definition51SplitConfiguration_iff
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (f : Definition51PartialConfiguration d lambda ×
      Definition51ComplementConfiguration d lambda → ℝ) :
    Integrable
        (fun z : Definition51FullConfiguration d N ↦
          f (definition51SplitConfiguration lambda z)) volume ↔
      Integrable f
        ((volume : Measure (Definition51PartialConfiguration d lambda)).prod
          (volume : Measure
            (Definition51ComplementConfiguration d lambda))) := by
  simpa only [Function.comp_def,
    definition51SplitConfigurationMeasurableEquiv_apply] using
    (measurePreserving_definition51SplitConfiguration d lambda
      |>.integrable_comp_emb
        (measurableEmbedding_definition51SplitConfiguration d lambda)
        (g := f))

/-- A full-configuration integral is exactly the corresponding product-block
integral. -/
theorem integral_comp_definition51SplitConfiguration
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (f : Definition51PartialConfiguration d lambda ×
      Definition51ComplementConfiguration d lambda → ℝ) :
    (∫ z : Definition51FullConfiguration d N,
        f (definition51SplitConfiguration lambda z) ∂volume) =
      ∫ parts : Definition51PartialConfiguration d lambda ×
        Definition51ComplementConfiguration d lambda, f parts
          ∂((volume : Measure
              (Definition51PartialConfiguration d lambda)).prod
            (volume : Measure
              (Definition51ComplementConfiguration d lambda))) := by
  exact (measurePreserving_definition51SplitConfiguration d lambda
    |>.integral_comp
      (measurableEmbedding_definition51SplitConfiguration d lambda) f)

/-- The reverse product-block integral is unchanged by merging the two
coordinate blocks. -/
theorem integral_comp_definition51MergeConfiguration
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (f : Definition51FullConfiguration d N → ℝ) :
    (∫ parts : Definition51PartialConfiguration d lambda ×
        Definition51ComplementConfiguration d lambda,
        f (definition51MergeConfiguration lambda parts.1 parts.2)
          ∂((volume : Measure
              (Definition51PartialConfiguration d lambda)).prod
            (volume : Measure
              (Definition51ComplementConfiguration d lambda)))) =
      ∫ z : Definition51FullConfiguration d N, f z ∂volume := by
  exact (measurePreserving_definition51MergeConfiguration d lambda).integral_comp
    (measurableEmbedding_definition51MergeConfiguration d lambda) f

end

end Boltzmann.HardSphere
