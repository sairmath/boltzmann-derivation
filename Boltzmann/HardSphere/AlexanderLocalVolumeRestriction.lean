module

public import Boltzmann.HardSphere.AlexanderQuotientRealTimeVolume
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Exact local measure restriction through a genuine partial homeomorphism

This internal measure lemma separates two distinct obligations: agreement
of actual local values with a global AE measure-preserving map, and the
correct full source/target preimage identity up to null sets. Both are
required. In a physical application each must be derived from actual
forward and inverse local-flow recognition, not introduced as a replacement
physical certificate.

The conclusion uses the actual source and target subtypes and their comap
measures. Their inclusion embeddings and the actual source-target
homeomorphism supply measurability. No regularity of the partial map's
total off-source extension or an incoming-state section is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set MeasureTheory

/-- Restrict a genuine global AE volume law to an actual local
homeomorphism only after proving both its values and its full carrier
preimage. This is an internal measure interface, not a physical premise
that can replace the required trajectory and inverse arguments. -/
theorem measurePreserving_sourceTarget_of_global_ae
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (e : OpenPartialHomeomorph X X) (F : X → X)
    (measurableF : AEMeasurable F μ) (preserves : μ.map F = μ)
    (same : ∀ᵐ x ∂μ, x ∈ e.source → e x = F x)
    (carriers : e.source =ᵐ[μ] F ⁻¹' e.target) :
    MeasurePreserving e.toHomeomorphSourceTarget
      (μ.comap (Subtype.val : e.source → X))
      (μ.comap (Subtype.val : e.target → X)) := by
  let sourceInclusion : e.source → X := Subtype.val
  let targetInclusion : e.target → X := Subtype.val
  let ν := μ.comap sourceInclusion
  let ν' := μ.comap targetInclusion
  let E := e.toHomeomorphSourceTarget
  have sourceEmbedding : MeasurableEmbedding sourceInclusion :=
    MeasurableEmbedding.subtype_coe e.open_source.measurableSet
  have targetEmbedding : MeasurableEmbedding targetInclusion :=
    MeasurableEmbedding.subtype_coe e.open_target.measurableSet
  have sourceMap : ν.map sourceInclusion = μ.restrict e.source := by
    rw [sourceEmbedding.map_comap]
    simp only [sourceInclusion, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have targetMap : ν'.map targetInclusion = μ.restrict e.target := by
    rw [targetEmbedding.map_comap]
    simp only [targetInclusion, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have mappedSame : ∀ᵐ x ∂ν.map sourceInclusion, x ∈ e.source → e x = F x := by
    rw [sourceMap]
    exact ae_restrict_of_ae same
  have pulled := sourceEmbedding.ae_map_iff.mp mappedSame
  have intertwined : targetInclusion ∘ E =ᵐ[ν] F ∘ sourceInclusion := by
    filter_upwards [pulled] with x equal
    exact equal x.property
  have restrictedMap : (μ.restrict e.source).map F = μ.restrict e.target := by
    rw [Measure.restrict_congr_set carriers,
      ← Measure.restrict_map_of_aemeasurable measurableF e.open_target.measurableSet,
      preserves]
  have measurableE : Measurable E := E.continuous.measurable
  refine ⟨measurableE, ?_⟩
  apply targetEmbedding.map_injective
  calc
    (ν.map E).map targetInclusion = ν.map (targetInclusion ∘ E) :=
      Measure.map_map targetEmbedding.measurable measurableE
    _ = ν.map (F ∘ sourceInclusion) := Measure.map_congr intertwined
    _ = (ν.map sourceInclusion).map F := by
      apply (AEMeasurable.map_map_of_aemeasurable ?_ sourceEmbedding.measurable.aemeasurable).symm
      rw [sourceMap]
      exact measurableF.restrict
    _ = (μ.restrict e.source).map F := by rw [sourceMap]
    _ = μ.restrict e.target := restrictedMap
    _ = ν'.map targetInclusion := targetMap.symm

end Boltzmann.HardSphere
