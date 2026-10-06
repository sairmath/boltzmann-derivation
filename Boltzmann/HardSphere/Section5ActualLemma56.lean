module

public import Boltzmann.HardSphere.Section5GeometricComponentProductNullImage
public import Boltzmann.HardSphere.Section5TopologicalAmbientComponentOperator

/-!
# Lemma 5.6 with the actual geometric prescribed component flows

The original strict pairs and complete ambient/body support equivalence
are combined with the already proved geometric component bridge. Actual
null images give the literal raw operator identity on one output conull
set before all densities, with absolute summability proved on both sides.
This is the original closed-window (5.7)--(5.8) factorization; it does not
assert the separate edge-noninteraction product (5.5) or later averaging.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k)
    (Definition55ExactComponentRealization N ell) ambient)

/-- The exact support equivalence in Lemma 5.6, using its ORIGINAL strict
one-based pairs and actual pair-UNION dynamics on the CLOSED interval. -/
theorem ae_actualAmbientEvent_iff_orderedComponentConditions :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial ↔
        orderedComponentConditions hd positive Lambda Gamma family tau.1 initial := by
  filter_upwards [Topological.ae_actualAmbientEvent_iff_componentConditions
    hd positive Lambda Gamma tau family] with initial equivalent
  exact equivalent.trans (componentConditions_iff_ordered hd positive Lambda Gamma family tau.1 initial)

/-- Equation (5.8), including its last prescribed-flow equality: on the
original `S`, the SAME actual full flow equals the actual geometric
Definition 3.17 component product throughout the CLOSED time interval. -/
theorem ae_equation58_geometricComponentProduct (capPositive : 1 ≤ Lambda) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      orderedComponentConditions hd positive Lambda Gamma family tau.1 initial →
      ∀ query ≤ tau.1,
        actualFullFlowMap hd positive Lambda Gamma query initial =
          componentGeometricProductFlow hd positive tau family query initial := by
  filter_upwards [ae_actualFullFlow_eq_componentProduct (N := N) hd positive Lambda Gamma,
    ae_componentPartialProduct_eq_geometricProduct hd positive tau family Lambda Gamma capPositive]
    with initial full factors
  intro supported query bounded
  have conditions := (componentConditions_iff_ordered hd positive Lambda Gamma family tau.1 initial).mpr supported
  exact (full ell k (Definition55ExactComponentRealization N ell) ambient family tau.1
    conditions.2 query bounded).trans (factors conditions.1 query bounded)

/-- The original ambient BODY-masked full operator equals the prescribed
component-product operator masked by the strict conditions of Lemma 5.6.
All original preimages are retained; both absolute sums are summable on
ONE output AE set before ALL real densities. -/
theorem ae_ambientOperator_eq_geometricComponentProduct (capPositive : 1 ≤ Lambda)
    (query : ℝ≥0) (bounded : query ≤ tau.1) :
    let ambientSupport := {initial | actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial}
    let componentSupport := {initial | orderedComponentConditions hd positive Lambda Gamma family tau.1 initial}
    let full := actualFullFlowMap hd positive Lambda Gamma query
    let product := componentGeometricProductFlow hd positive tau family query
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
  let componentSupport := {initial | orderedComponentConditions hd positive Lambda Gamma family tau.1 initial}
  let full : Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
    actualFullFlowMap hd positive Lambda Gamma query
  let product := componentGeometricProductFlow hd positive tau family query
  have good : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (initial ∈ ambientSupport ↔ initial ∈ componentSupport) ∧
        (initial ∈ ambientSupport → full initial = product initial) := by
    filter_upwards [ae_actualAmbientEvent_iff_orderedComponentConditions hd positive Lambda Gamma tau family,
      ae_equation58_geometricComponentProduct hd positive Lambda Gamma tau family capPositive]
      with initial equivalent flows
    exact ⟨equivalent, fun supported => flows (equivalent.mp supported) query bounded⟩
  have finiteFirst (output : Definition51FullConfiguration d N) :
      {initial | full initial = output ∧ initial ∈ ambientSupport}.Finite :=
    (fullFlow_finite_fiber hd positive Lambda Gamma query output).subset (fun _ member => member.1)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    full product ambientSupport componentSupport good
    (fun _ null => fullFlow_null_image hd positive Lambda Gamma query _
      (measure_mono_null Set.inter_subset_left null))
    (fun _ null => volume_componentGeometricProduct_image_eq_zero hd positive tau family query _
      (measure_mono_null Set.inter_subset_left null)) finiteFirst] with output fibers
  exact fibers.1

/-- Equation (5.7) for every real density supported in the original `S`:
the UNMASKED original raw full and prescribed-product fiber operators agree
on ONE output AE set before ALL such densities. Absolute summability is
proved, with no integrability or caller-supplied summability condition. -/
theorem ae_equation57_supportedDensity (capPositive : 1 ≤ Lambda)
    (query : ℝ≥0) (bounded : query ≤ tau.1) :
    let support := {initial | orderedComponentConditions hd positive Lambda Gamma family tau.1 initial}
    let full := actualFullFlowMap hd positive Lambda Gamma query
    let product := componentGeometricProductFlow hd positive tau family query
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∀ initial, initial ∉ support → density initial = 0) →
        Summable (fun initial : {initial // full initial = output} => |density initial.1|) ∧
        Summable (fun initial : {initial // product initial = output} => |density initial.1|) ∧
        (∑' initial : {initial // full initial = output}, density initial.1) =
          ∑' initial : {initial // product initial = output}, density initial.1 := by
  dsimp only
  let support := {initial | orderedComponentConditions hd positive Lambda Gamma family tau.1 initial}
  let full : Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
    actualFullFlowMap hd positive Lambda Gamma query
  let product := componentGeometricProductFlow hd positive tau family query
  have good : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (initial ∈ support ↔ initial ∈ support) ∧ (initial ∈ support → full initial = product initial) := by
    filter_upwards [ae_equation58_geometricComponentProduct hd positive Lambda Gamma tau family capPositive]
      with initial flows
    exact ⟨Iff.rfl, fun supported => flows supported query bounded⟩
  have finiteFirst (output : Definition51FullConfiguration d N) :
      {initial | full initial = output ∧ initial ∈ support}.Finite :=
    (fullFlow_finite_fiber hd positive Lambda Gamma query output).subset (fun _ member => member.1)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    full product support support good
    (fun _ null => fullFlow_null_image hd positive Lambda Gamma query _
      (measure_mono_null Set.inter_subset_left null))
    (fun _ null => volume_componentGeometricProduct_image_eq_zero hd positive tau family query _
      (measure_mono_null Set.inter_subset_left null)) finiteFirst] with output fibers
  intro density supported
  have signed : support.indicator density = density := by
    funext initial
    by_cases member : initial ∈ support
    · exact Set.indicator_of_mem member _
    · rw [Set.indicator_of_notMem member, supported initial member]
  have absolute : support.indicator (fun point => |density point|) = fun point => |density point| := by
    funext initial
    by_cases member : initial ∈ support
    · exact Set.indicator_of_mem member _
    · rw [Set.indicator_of_notMem member, supported initial member, abs_zero]
  simpa only [signed, absolute] using fibers.1 density

end
end Boltzmann.HardSphere.Section5ActualAE
