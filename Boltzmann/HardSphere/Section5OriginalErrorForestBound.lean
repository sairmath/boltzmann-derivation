module

public import Boltzmann.HardSphere.Section5OriginalSplitForestWeight

/-!
# Actual error forest domination on retained/discarded fibers

The retained BODY and selected interactions are local in both Penrose
regimes. AL-prime is bounded by one even when its error-regime factors are
not retained-local. The actual finite geometric fibers therefore give the
printed domination without a false locality assertion for error AL-prime.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)

/-- The nonnegative retained BODY and selected-interaction factor. -/
def sourceRetainedUnsignedFactor (initial : Definition51FullConfiguration d N) : ℝ :=
  (∏ index ∈ sourceRetainedComponentIndices source,
    sourceComponentBodyFactor hd positive tau source index initial) *
    ∏ overlap ∈ source.2.1.1,
      definition57PropositionIndicator (PossibleOverlapInteraction
        (definition510Equation525PhysicalUnderlyingBase source.1) hd positive
        parameters.Lambda parameters.Gamma tau.1 overlap initial)

private theorem body_nonneg
    (index : Fin (definition55AmbientComponentCount (definition510Equation525PhysicalUnderlyingBase source.1)))
    (initial : Definition51FullConfiguration d N) :
    0 ≤ sourceComponentBodyFactor hd positive tau source index initial := by
  unfold sourceComponentBodyFactor
  split_ifs <;> norm_num

private theorem noninteraction_unit
    (overlap : Definition510PossibleOverlap (definition510Equation525PhysicalUnderlyingBase source.1))
    (initial : Definition51FullConfiguration d N) :
    possibleOverlapNoninteractionFactor (definition510Equation525PhysicalUnderlyingBase source.1)
      hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial ∈ Set.Icc (0 : ℝ) 1 := by
  unfold possibleOverlapNoninteractionFactor definition57PropositionIndicator
  split_ifs <;> norm_num

/-- Both factors used for domination are pointwise nonnegative. -/
theorem sourceUnsignedSplitFactors_nonneg (initial : Definition51FullConfiguration d N) :
    0 ≤ sourceRetainedUnsignedFactor hd positive tau source initial ∧
      0 ≤ sourceDiscardedForestFactor hd positive tau source initial := by
  constructor
  · apply mul_nonneg
    · exact Finset.prod_nonneg fun index _ => body_nonneg hd positive tau source index initial
    · apply Finset.prod_nonneg
      intro overlap _
      unfold definition57PropositionIndicator
      split_ifs <;> norm_num
  · apply mul_nonneg
    · exact Finset.prod_nonneg fun index _ => body_nonneg hd positive tau source index initial
    · exact Finset.prod_nonneg fun overlap _ => (noninteraction_unit hd positive tau source overlap initial).1

/-- The complete signed retained factor is bounded by its original BODY
and selected-interaction support; this includes the error regime. -/
theorem sourceRetainedForestFactor_abs_le
    (two : 2 ≤ parameters.Lambda) (initial : Definition51FullConfiguration d N) :
    |sourceRetainedForestFactor hd positive tau source two initial| ≤
      sourceRetainedUnsignedFactor hd positive tau source initial := by
  let prime := ∏ overlap ∈ definition510PenroseAllowedPrime (definition510Equation525PhysicalUnderlyingBase source.1)
      s_le_N parameters.Lambda two source.2.1,
    possibleOverlapNoninteractionFactor (definition510Equation525PhysicalUnderlyingBase source.1)
      hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial
  have primeNonneg : 0 ≤ prime :=
    Finset.prod_nonneg fun overlap _ => (noninteraction_unit hd positive tau source overlap initial).1
  have primeLe : prime ≤ 1 := Finset.prod_le_one₀
    (fun overlap _ => (noninteraction_unit hd positive tau source overlap initial).1)
    (fun overlap _ => (noninteraction_unit hd positive tau source overlap initial).2)
  have coreNonneg := (sourceUnsignedSplitFactors_nonneg hd positive tau source initial).1
  have reorder : sourceRetainedForestFactor hd positive tau source two initial =
      (-1 : ℝ) ^ source.2.1.1.card * sourceRetainedUnsignedFactor hd positive tau source initial * prime := by
    unfold sourceRetainedForestFactor sourceRetainedUnsignedFactor
    dsimp only [prime]
    ring
  rw [reorder, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg coreNonneg, abs_of_nonneg primeNonneg]
  exact mul_le_of_le_one_right coreNonneg primeLe

/-- Only retained particles determine the unsigned support, in BOTH
regimes; every selected edge is internal to the original retained region. -/
theorem sourceRetainedUnsignedFactor_discardedFlow
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    sourceRetainedUnsignedFactor hd positive tau source
        (sourceDiscardedGeometricFlow hd positive tau source query initial) =
      sourceRetainedUnsignedFactor hd positive tau source initial := by
  let base := definition510Equation525PhysicalUnderlyingBase source.1
  let data := definition510RootedTruncatedPenroseData base s_le_N
  unfold sourceRetainedUnsignedFactor
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro index retained
    unfold sourceComponentBodyFactor
    rw [propext (actualTopologicalMoleculeEvent_input_congr hd positive
      parameters.Lambda parameters.Gamma tau.1 _
      (sourceDiscardedGeometricFlow_retainedComponent hd positive tau source index retained query initial))]
  · apply Finset.prod_congr rfl
    intro overlap selected
    have endpoints := data.selectionForest_edge_endpoints_mem_rootedComponentUnion
      parameters.Lambda (definition510PossibleOverlapSet base) source.2.1 selected
      (show data.EdgeJoins overlap
        (base.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
        (base.1.data.incidence.moleculeComponentOfEdge overlap.secondEdge) from rfl)
    have events := existsEdgeInteraction_input_congr hd positive parameters.Lambda parameters.Gamma tau.1
      (possibleOverlapMolecules base overlap)
      (sourceDiscardedGeometricFlow_retainedEdge hd positive tau source overlap.firstEdge endpoints.1 query initial)
      (sourceDiscardedGeometricFlow_retainedEdge hd positive tau source overlap.secondEdge endpoints.2 query initial)
      (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)
    exact congrArg definition57PropositionIndicator (propext events)

/-- Actual error domination (also valid in the regular regime): the
absolute original signed operator is bounded by the retained unsigned
geometric operator composed with the discarded weighted geometric operator.
All original raw preimages are retained, with proved finite signed sums. -/
theorem actualForestOperator_abs_le_retained_comp_discarded
    (two : 2 ≤ parameters.Lambda)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) :
    |actualPenroseForestOperator (definition510Equation525PhysicalUnderlyingBase source.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 density output| ≤
      phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau source tau.1)
        (fun intermediate => sourceRetainedUnsignedFactor hd positive tau source intermediate *
          phaseFiberSumReal (sourceDiscardedGeometricFlow hd positive tau source tau.1)
            (fun initial => sourceDiscardedForestFactor hd positive tau source initial * |density initial|)
            intermediate) output := by
  let product := componentGeometricProductFlow hd positive tau
    (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase source.1)) tau.1
  let majorant := fun initial => sourceRetainedUnsignedFactor hd positive tau source initial *
    sourceDiscardedForestFactor hd positive tau source initial * |density initial|
  have bound : |actualPenroseForestOperator (definition510Equation525PhysicalUnderlyingBase source.1)
      hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 density output| ≤
      phaseFiberSumReal product majorant output := by
    letI : Finite {initial // product initial = output} :=
      (finite_componentGeometricProduct_fiber hd positive tau _ tau.1 output).to_subtype
    letI := Fintype.ofFinite {initial // product initial = output}
    change |∑' initial : {initial // product initial = output},
      actualPenroseForestWeight (definition510Equation525PhysicalUnderlyingBase source.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 initial.1 * density initial.1| ≤
      ∑' initial : {initial // product initial = output}, majorant initial.1
    rw [tsum_fintype, tsum_fintype]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro initial _
    rw [actualPenroseForestWeight_eq_retained_mul_discarded hd positive tau source,
      abs_mul, abs_mul, abs_of_nonneg (sourceUnsignedSplitFactors_nonneg hd positive tau source initial.1).2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sourceRetainedForestFactor_abs_le hd positive tau source two initial.1)
        (sourceUnsignedSplitFactors_nonneg hd positive tau source initial.1).2) (abs_nonneg _)
  apply bound.trans_eq
  dsimp only [product]
  rw [componentGeometricProduct_partition hd positive tau _ (sourceRetainedComponentIndices source)]
  change phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau source tau.1 ∘
    sourceDiscardedGeometricFlow hd positive tau source tau.1) majorant output = _
  rw [phaseFiberSumReal_comp _ _
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive tau source tau.1 point).2)
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive tau source tau.1 point).1)]
  apply tsum_congr
  intro intermediate
  change (∑' initial : {initial // sourceDiscardedGeometricFlow hd positive tau source tau.1 initial = intermediate.1},
    majorant initial.1) = sourceRetainedUnsignedFactor hd positive tau source intermediate.1 *
      ∑' initial : {initial // sourceDiscardedGeometricFlow hd positive tau source tau.1 initial = intermediate.1},
        sourceDiscardedForestFactor hd positive tau source initial.1 * |density initial.1|
  rw [← tsum_mul_left]
  apply tsum_congr
  intro initial
  have retained := sourceRetainedUnsignedFactor_discardedFlow hd positive tau source tau.1 initial.1
  rw [initial.2] at retained
  dsimp only [majorant]
  rw [retained]
  ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
