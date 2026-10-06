module

public import Boltzmann.HardSphere.Section5RetainedCanonicalUnsignedOperator

/-!
# Actual complete source error bound through the retained molecule

The original source operator, with its full chronological paper weight,
is dominated by the actual unsigned retained operator followed by the
original discarded C-block. Error AL-prime factors may involve discarded
particles; they are bounded before the retained support is localized.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Complete actual error domination on one output conull set for all
densities, retaining all original geometric preimages and the full O order.
The estimate also holds in the regular regime; no regular locality of
AL-prime is used. -/
theorem ae_physicalSourceClassOperator_abs_le_actualRetained_comp_discarded :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        |physicalSourceClassOperator hd positive split.two_le_Lambda tau
            (definition510Equation525PhysicalExtensionalSourceClass split.source) density output| ≤
          retainedCanonicalUnsignedOperator hd positive tau split
            (fun intermediate => phaseFiberSumReal
              (sourceDiscardedGeometricFlow hd positive tau split.source tau.1)
              (fun initial => sourceDiscardedForestFactor hd positive tau split.source initial * |density initial|)
              intermediate) output := by
  let product := componentGeometricProductFlow hd positive tau
    (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase split.source.1)) tau.1
  let good := fun initial => physicalSourceWeight hd positive split.two_le_Lambda tau.1 split.source initial =
    sourceRetainedOrderedFactor hd positive tau split initial *
      sourceDiscardedForestFactor hd positive tau split.source initial
  have goodAE : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume, good initial :=
    ae_physicalSourceWeight_eq_ordered_retained_mul_discarded hd positive tau split
  have null : volume (product '' {initial | ¬ good initial}) = 0 :=
    volume_componentGeometricProduct_image_eq_zero hd positive tau _ tau.1 _ (ae_iff.mp goodAE)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null,
    ae_physicalSourceClassOperator_eq_originalGeometricRaw hd positive split.two_le_Lambda tau split.source,
    ae_sourceRetainedUnsignedOperator_eq_canonical hd positive tau split] with output avoids raw canonical
  intro density
  let majorant := fun initial => sourceRetainedUnsignedOrderedFactor hd positive tau split initial *
    sourceDiscardedForestFactor hd positive tau split.source initial * |density initial|
  have bound : |physicalSourceClassOperator hd positive split.two_le_Lambda tau
      (definition510Equation525PhysicalExtensionalSourceClass split.source) density output| ≤
      phaseFiberSumReal product majorant output := by
    rw [raw density]
    letI : Finite {initial // product initial = output} :=
      (finite_componentGeometricProduct_fiber hd positive tau _ tau.1 output).to_subtype
    letI := Fintype.ofFinite {initial // product initial = output}
    change |∑' initial : {initial // product initial = output},
      physicalSourceWeight hd positive split.two_le_Lambda tau.1 split.source initial.1 * density initial.1| ≤
      ∑' initial : {initial // product initial = output}, majorant initial.1
    rw [tsum_fintype, tsum_fintype]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro initial _
    have weight : good initial.1 := by
      by_contra bad
      exact avoids ⟨initial.1, bad, initial.2⟩
    dsimp only [good] at weight
    rw [weight, abs_mul, abs_mul,
      abs_of_nonneg (sourceUnsignedSplitFactors_nonneg hd positive tau split.source initial.1).2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sourceRetainedOrderedFactor_abs_le hd positive tau split initial.1)
        (sourceUnsignedSplitFactors_nonneg hd positive tau split.source initial.1).2) (abs_nonneg _)
  apply bound.trans_eq
  rw [← canonical _]
  dsimp only [product]
  rw [componentGeometricProduct_partition hd positive tau _ (sourceRetainedComponentIndices split.source)]
  change phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1 ∘
    sourceDiscardedGeometricFlow hd positive tau split.source tau.1) majorant output = _
  rw [phaseFiberSumReal_comp _ _
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive tau split.source tau.1 point).2)
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive tau split.source tau.1 point).1)]
  apply tsum_congr
  intro intermediate
  change (∑' initial : {initial // sourceDiscardedGeometricFlow hd positive tau split.source tau.1 initial = intermediate.1},
    majorant initial.1) = sourceRetainedUnsignedOrderedFactor hd positive tau split intermediate.1 *
      ∑' initial : {initial // sourceDiscardedGeometricFlow hd positive tau split.source tau.1 initial = intermediate.1},
        sourceDiscardedForestFactor hd positive tau split.source initial.1 * |density initial.1|
  rw [← tsum_mul_left]
  apply tsum_congr
  intro initial
  have retained := sourceRetainedUnsignedOrderedFactor_discardedFlow hd positive tau split tau.1 initial.1
  rw [initial.2] at retained
  dsimp only [majorant]
  rw [retained]
  ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
