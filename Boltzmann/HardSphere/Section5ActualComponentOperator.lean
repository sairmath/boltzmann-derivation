module

public import Boltzmann.HardSphere.Section5ActualComponentProductNullImage
public import Boltzmann.HardSphere.Section5OriginalUnsignedOperatorNaturality
public import Boltzmann.HardSphere.AlexanderModifiedNullImages

/-!
# Actual component factorization on the original output fibers

The actual full and component-product maps agree on the original component
support almost everywhere. Both supported null-image laws upgrade this to
their raw all-preimage operators. Actual full-flow finite fibers derive
absolute summability on both sides. One output conull set precedes every
density; neither an integrability nor a summability premise is supplied.
Identifying this component support with the ambient molecule event is a
separate remaining part of Lemma 5.6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ)

/-- The actual full physical representative maps every input null set to
a null set, including its fixed exceptional extension. -/
theorem fullFlow_null_image (query : ℝ≥0)
    (bad : Set (Definition51FullConfiguration d N)) (badNull : volume bad = 0) :
    volume (actualFullFlowMap hd positive Lambda Gamma query '' bad) = 0 := by
  let chart := definition51FullConfigurationMeasurableEquiv d N
  have preserving := measurePreserving_definition51FullConfigurationEquiv d N
  have inputNull : volume (chart '' bad) = 0 := by
    rw [chart.image_eq_preimage_symm]
    exact (preserving.symm chart).quasiMeasurePreserving.preimage_null badNull
  have imageNull := volume_image_alexanderModifiedFlow_of_null hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) query inputNull
  apply measure_mono_null ?_ (preserving.quasiMeasurePreserving.preimage_null imageNull)
  rintro output ⟨initial, exceptional, rfl⟩
  refine ⟨chart initial, ⟨initial, exceptional, rfl⟩, ?_⟩
  change _ = chart (chart.symm _)
  exact (chart.apply_symm_apply _).symm

/-- Every original raw fiber of the actual full physical flow is finite. -/
theorem fullFlow_finite_fiber (query : ℝ≥0) (output : Definition51FullConfiguration d N) :
    {initial | actualFullFlowMap hd positive Lambda Gamma query initial = output}.Finite := by
  let chart := definition51FullConfigurationEquiv d N
  have finite := finite_fiber_alexanderModifiedFlow hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) query (chart output)
  apply (finite.image chart.symm).subset
  intro initial endpoint
  refine ⟨chart initial, ?_, chart.symm_apply_apply initial⟩
  change chart.symm ((alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query (chart initial)) = output at endpoint
  exact chart.symm.injective (endpoint.trans (chart.symm_apply_apply output).symm)

/-- The actual full-flow raw operator on Lemma 5.6's original component
support equals the actual component-product raw operator on ONE output
conull set before ALL densities. Both original supported fiber series are
absolutely summable. This applies at each query of the original closed
interval and retains every raw preimage and exceptional fallback. -/
theorem ae_actualFullOperator_eq_componentProduct
    {ell k : ℕ} {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)
    (tau query : ℝ≥0) (bounded : query ≤ tau) :
    let support := {initial | componentConditions hd positive Lambda Gamma family tau initial}
    let full := actualFullFlowMap hd positive Lambda Gamma query
    let product := ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // full initial = output} => support.indicator (fun point => |density point|) initial.1) ∧
        Summable (fun initial : {initial // product initial = output} => support.indicator (fun point => |density point|) initial.1) ∧
        (∑' initial : {initial // full initial = output}, support.indicator density initial.1) =
          ∑' initial : {initial // product initial = output}, support.indicator density initial.1 := by
  dsimp only
  let support := {initial | componentConditions hd positive Lambda Gamma family tau initial}
  let full : Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
    actualFullFlowMap hd positive Lambda Gamma query
  let product := ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query
  have good : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (initial ∈ support ↔ initial ∈ support) ∧ (initial ∈ support → full initial = product initial) := by
    filter_upwards [ae_actualFullFlow_eq_componentProduct (N := N) hd positive Lambda Gamma]
      with initial flowEq
    exact ⟨Iff.rfl, fun supported => flowEq ell k IsComponent ambient family tau supported.2 query bounded⟩
  have firstNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (full '' (bad ∩ support)) = 0 :=
    fullFlow_null_image hd positive Lambda Gamma query _
      (measure_mono_null Set.inter_subset_left null)
  have secondNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (product '' (bad ∩ support)) = 0 := by
    apply measure_mono_null ?_
      (volume_componentProduct_supported_image_eq_zero family hd positive Lambda Gamma tau query bounded bad null)
    rintro output ⟨initial, ⟨badInitial, supported⟩, rfl⟩
    exact ⟨initial, ⟨badInitial, supported.1⟩, rfl⟩
  have finiteFirst (output : Definition51FullConfiguration d N) :
      {initial | full initial = output ∧ initial ∈ support}.Finite :=
    (fullFlow_finite_fiber hd positive Lambda Gamma query output).subset (fun _ member => member.1)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    full product support support good firstNull secondNull finiteFirst] with output fibers
  exact fibers.1

end
end Boltzmann.HardSphere.Section5ActualAE
