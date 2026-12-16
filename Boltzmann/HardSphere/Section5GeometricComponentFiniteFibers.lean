module

public import Boltzmann.HardSphere.Section5GeometricComponentProductNullImage
public import Boltzmann.HardSphere.Section5GeometricPieceOperators

/-!
# Finite fibers of the actual geometric component product

The already proved injected geometric factor has finite complete fibers,
including exceptional extensions. The already proved disjoint-update fold
identifies the physical component product with their finite composition.
Finite preimages are therefore retained at EVERY output, without support
or genericity assumptions. Finite signed Penrose sums may then be moved
through the literal raw operator without a summability premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)
  {IsComponent : Definition55ComponentRealizationPredicate N ell}
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)

private theorem update_finite_fiber (M : Definition53OneLayerCMolecule N ell)
    (query : ℝ≥0) (output : Definition51FullConfiguration d N) :
    {initial | componentGeometricUpdate hd positive tau M query initial = output}.Finite := by
  let chart := definition51FullConfigurationEquiv d N
  have finite := Section15StructuralEngine.Section5GeometricPieceOperators.finite_injectedFlow_fiber
    (componentCDeletion M) Identity.equivFin hd positive tau query (componentPhysicalEmbedding M) (chart output)
  apply (finite.image chart.symm).subset
  intro initial atOutput
  refine ⟨chart initial, ?_, chart.symm_apply_apply initial⟩
  apply chart.symm.injective
  exact atOutput.trans (chart.symm_apply_apply output).symm

/-- Every actual geometric subproduct has finite complete raw fibers. -/
theorem fold_finite_fiber (query : ℝ≥0) (indices : List (Fin k)) :
    ∀ output : Definition51FullConfiguration d N,
      {initial | indices.foldr (fun index state => componentGeometricUpdate hd positive tau
        (family.componentAtFin index) query state) initial = output}.Finite := by
  induction indices with
  | nil =>
      intro output
      exact Set.finite_singleton output
  | cons index indices ih =>
      intro output
      exact (update_finite_fiber hd positive tau (family.componentAtFin index) query output).preimage'
        (fun intermediate _ => ih intermediate)

/-- EVERY complete fiber of the original actual prescribed component
product is finite. The old injected-flow theorem and old disjoint-update
fold are reused, including all raw stationary exceptional extensions. -/
theorem finite_componentGeometricProduct_fiber (query : ℝ≥0)
    (output : Definition51FullConfiguration d N) :
    {initial | componentGeometricProductFlow hd positive tau family query initial = output}.Finite := by
  rw [componentGeometricProductFlow_eq_foldr hd positive tau family query]
  exact fold_finite_fiber hd positive tau family query _ output

private theorem fold_operator (query : ℝ≥0) (indices : List (Fin k))
    (density : Definition51FullConfiguration d N → ℝ) :
    phaseFiberSumReal (fun initial => indices.foldr
      (fun index state => componentGeometricUpdate hd positive tau (family.componentAtFin index) query state) initial)
      density =
      indices.foldr (fun index current => phaseFiberSumReal
        (componentGeometricUpdate hd positive tau (family.componentAtFin index) query) current) density := by
  induction indices with
  | nil =>
      funext output
      exact phaseFiberSumReal_id density output
  | cons index indices ih =>
      funext output
      change phaseFiberSumReal
        (componentGeometricUpdate hd positive tau (family.componentAtFin index) query ∘
          fun initial => indices.foldr (fun owner state => componentGeometricUpdate hd positive tau
            (family.componentAtFin owner) query state) initial) density output = _
      rw [phaseFiberSumReal_comp _ _ (fold_finite_fiber hd positive tau family query indices)
        (update_finite_fiber hd positive tau (family.componentAtFin index) query), ih]
      rfl

/-- The raw operator of the actual component product is the ORIGINAL
finite composition of its actual component raw operators, on EVERY input
density and output. The old signed-fiber composition theorem is applied
with proved finite fibers; no iterated-series interchange is assumed. -/
theorem componentGeometricProduct_operator_eq_composition (query : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ) :
    phaseFiberSumReal (componentGeometricProductFlow hd positive tau family query) density =
      (Finset.univ.toList : List (Fin k)).foldr
        (fun index current => phaseFiberSumReal
          (componentGeometricUpdate hd positive tau (family.componentAtFin index) query) current) density := by
  rw [componentGeometricProductFlow_eq_foldr hd positive tau family query]
  exact fold_operator hd positive tau family query _ density

/-- Finite signed sums commute with the SAME raw geometric product
operator at every output, for arbitrary real input terms. Summability
comes from the proved full-fiber finiteness, not from cancellation or a
caller-supplied integrability/summability hypothesis. -/
theorem componentGeometricProduct_tsum_finset_sum {Index : Type*}
    (indices : Finset Index) (query : ℝ≥0)
    (terms : Index → Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) :
    (∑' initial : {initial // componentGeometricProductFlow hd positive tau family query initial = output},
      ∑ index ∈ indices, terms index initial.1) =
      ∑ index ∈ indices,
        ∑' initial : {initial // componentGeometricProductFlow hd positive tau family query initial = output},
          terms index initial.1 := by
  letI : Finite {initial // componentGeometricProductFlow hd positive tau family query initial = output} :=
    (finite_componentGeometricProduct_fiber hd positive tau family query output).to_subtype
  exact Summable.tsum_finsetSum (fun _ _ => summable_of_hasFiniteSupport (Set.toFinite _))

end
end Boltzmann.HardSphere.Section5ActualAE
