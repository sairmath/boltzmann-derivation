module

public import Boltzmann.HardSphere.Section5TopologicalComponentGluing
public import Boltzmann.HardSphere.Section5ActualComponentOperator

/-!
# Original ambient BODY operator equals the actual component operator

The proved actual BODY/component-support equivalence and original closed
flow factorization are upgraded to raw all-preimage operator equality by
the already proved TWO supported null-image laws. Existing actual full
finite fibers derive absolute summability on both sides. One output conull
set precedes every real density. No integrability, summability or operator
identity is assumed; all raw predecessors and exceptional extensions stay.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original actual full raw operator on ambient BODY support equals
the actual component-product raw operator on the original component
conditions. BOTH absolute fiber sums are summable on ONE output conull set
before ALL real densities, at each query of the original CLOSED interval. -/
theorem ae_actualAmbientOperator_eq_componentProduct
    {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (query : ℝ≥0) (bounded : query ≤ tau.1) :
    let ambientSupport := {initial | actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial}
    let componentSupport := {initial | componentConditions hd positive Lambda Gamma family tau.1 initial}
    let full := actualFullFlowMap hd positive Lambda Gamma query
    let product := ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // full initial = output} =>
          ambientSupport.indicator (fun point => |density point|) initial.1) ∧
        Summable (fun initial : {initial // product initial = output} =>
          componentSupport.indicator (fun point => |density point|) initial.1) ∧
        (∑' initial : {initial // full initial = output}, ambientSupport.indicator density initial.1) =
          ∑' initial : {initial // product initial = output}, componentSupport.indicator density initial.1 := by
  dsimp only
  let ambientSupport := {initial | actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial}
  let componentSupport := {initial | componentConditions hd positive Lambda Gamma family tau.1 initial}
  let full : Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
    actualFullFlowMap hd positive Lambda Gamma query
  let product := ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query
  have good : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (initial ∈ ambientSupport ↔ initial ∈ componentSupport) ∧
        (initial ∈ ambientSupport → full initial = product initial) := by
    filter_upwards [ae_actualAmbientEvent_iff_componentConditions hd positive Lambda Gamma tau family,
      ae_actualAmbientFlow_eq_componentProduct (N := N) hd positive Lambda Gamma tau.1]
      with initial supports agrees
    exact ⟨supports, fun event => agrees ell k ambient family event query bounded⟩
  have firstNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (full '' (bad ∩ ambientSupport)) = 0 :=
    fullFlow_null_image hd positive Lambda Gamma query _ (measure_mono_null Set.inter_subset_left null)
  have secondNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (product '' (bad ∩ componentSupport)) = 0 := by
    apply measure_mono_null ?_
      (volume_componentProduct_supported_image_eq_zero family hd positive Lambda Gamma tau.1 query bounded bad null)
    rintro output ⟨initial, ⟨badInitial, supported⟩, rfl⟩
    exact ⟨initial, ⟨badInitial, supported.1⟩, rfl⟩
  have finiteFirst (output : Definition51FullConfiguration d N) :
      {initial | full initial = output ∧ initial ∈ ambientSupport}.Finite :=
    (fullFlow_finite_fiber hd positive Lambda Gamma query output).subset (fun _ member => member.1)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    full product ambientSupport componentSupport good firstNull secondNull finiteFirst] with output fibers
  exact fibers.1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
