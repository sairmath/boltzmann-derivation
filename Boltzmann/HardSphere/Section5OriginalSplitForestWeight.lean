module

public import Boltzmann.HardSphere.Section5OriginalSplitGeometricOperator
public import Boltzmann.HardSphere.Section5OriginalEventLocality
public import Boltzmann.HardSphere.Section5PhysicalSplitAllowedPrimePair

/-!
# Original forest weights under retained/discarded evolution

The actual BODY indicators and the existing AL decomposition split the
complete original forest weight. In the regular regime every selected and
AL-prime endpoint is retained, so its factor is unchanged by the actual
discarded geometric subproduct, pointwise on all physical inputs.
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

/-- The original BODY factor at the existing implementation index. -/
def sourceComponentBodyFactor
    (index : Fin (definition55AmbientComponentCount (definition510Equation525PhysicalUnderlyingBase source.1)))
    (initial : Definition51FullConfiguration d N) : ℝ :=
  if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
    ((definition55CanonicalIndexedComponentFamily
      (definition510Equation525PhysicalUnderlyingBase source.1)).componentAtFin index) initial then 1 else 0

/-- Original retained BODY, O sign, selected interactions and complete AL-prime. -/
def sourceRetainedForestFactor (two : 2 ≤ parameters.Lambda)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  (∏ index ∈ sourceRetainedComponentIndices source, sourceComponentBodyFactor hd positive tau source index initial) *
    (-1 : ℝ) ^ source.2.1.1.card *
    (∏ overlap ∈ source.2.1.1,
      definition57PropositionIndicator (PossibleOverlapInteraction
        (definition510Equation525PhysicalUnderlyingBase source.1) hd positive
        parameters.Lambda parameters.Gamma tau.1 overlap initial)) *
    ∏ overlap ∈ definition510PenroseAllowedPrime (definition510Equation525PhysicalUnderlyingBase source.1)
      s_le_N parameters.Lambda two source.2.1,
      possibleOverlapNoninteractionFactor (definition510Equation525PhysicalUnderlyingBase source.1)
        hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial

/-- Original discarded BODY and every discarded-internal noninteraction. -/
def sourceDiscardedForestFactor (initial : Definition51FullConfiguration d N) : ℝ :=
  (∏ index ∈ Finset.univ \ sourceRetainedComponentIndices source,
    sourceComponentBodyFactor hd positive tau source index initial) *
    ∏ overlap ∈ definition510DiscardedInternalOverlapSet (definition510Equation525PhysicalUnderlyingBase source.1)
      s_le_N parameters.Lambda source.2.1,
      possibleOverlapNoninteractionFactor (definition510Equation525PhysicalUnderlyingBase source.1)
        hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial

/-- Exact pointwise factorization of the original complete signed forest
weight, reusing the proved original AL decomposition in both regimes. -/
theorem actualPenroseForestWeight_eq_retained_mul_discarded
    (two : 2 ≤ parameters.Lambda) (initial : Definition51FullConfiguration d N) :
    actualPenroseForestWeight (definition510Equation525PhysicalUnderlyingBase source.1)
      hd positive parameters.Lambda parameters.Gamma tau s_le_N two source.2.1 initial =
      sourceRetainedForestFactor hd positive tau source two initial *
        sourceDiscardedForestFactor hd positive tau source initial := by
  let base := definition510Equation525PhysicalUnderlyingBase source.1
  let count := definition55AmbientComponentCount base
  have body : actualCanonicalComponentIndicatorProduct base hd positive
      parameters.Lambda parameters.Gamma tau initial =
      ∏ index : Fin count, sourceComponentBodyFactor hd positive tau source index initial := by
    calc
      _ = ∏ index : Definition55ComponentLabel count,
          sourceComponentBodyFactor hd positive tau source
            (definition46ParticleLabelEquivFin count index) initial := by
        apply Finset.prod_congr rfl
        intro index _
        simp only [sourceComponentBodyFactor, Definition55IndexedComponentFamily.componentAtFin, count, base,
          Equiv.symm_apply_apply]
      _ = _ := (definition46ParticleLabelEquivFin count).prod_comp
        (fun index => sourceComponentBodyFactor hd positive tau source index initial)
  unfold actualPenroseForestWeight
  rw [body, allowedNoninteractionMultiplier_split]
  rw [← Finset.prod_sdiff (Finset.subset_univ (sourceRetainedComponentIndices source))]
  unfold sourceRetainedForestFactor sourceDiscardedForestFactor
  ring

/-- A retained original component is untouched by the discarded subproduct. -/
theorem sourceDiscardedGeometricFlow_retainedComponent
    (index : Fin (definition55AmbientComponentCount (definition510Equation525PhysicalUnderlyingBase source.1)))
    (retained : index ∈ sourceRetainedComponentIndices source)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N)
    (member : label ∈ ((definition55CanonicalIndexedComponentFamily
      (definition510Equation525PhysicalUnderlyingBase source.1)).componentAtFin index).particleSet) :
    sourceDiscardedGeometricFlow hd positive tau source query initial label = initial label := by
  apply fold_outside hd positive tau _ query _ initial index _ label member
  intro present
  exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp present)).2 retained

/-- The same locality statement read through an original edge's component. -/
theorem sourceDiscardedGeometricFlow_retainedEdge
    (edge : (definition510Equation525PhysicalUnderlyingBase source.1).1.data.incidence.Edge)
    (retained : (definition510Equation525PhysicalUnderlyingBase source.1).1.data.incidence.moleculeComponentOfEdge edge ∈
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase source.1) s_le_N).rootedComponentUnion source.2.1.1)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N)
    (member : label ∈ (componentMolecule (definition510Equation525PhysicalUnderlyingBase source.1) edge).particleSet) :
    sourceDiscardedGeometricFlow hd positive tau source query initial label = initial label := by
  let base := definition510Equation525PhysicalUnderlyingBase source.1
  let family := definition55CanonicalIndexedComponentFamily base
  let oneBased := definition510Equation527ComponentIndexOfEdge family edge
  let index := definition46ParticleLabelEquivFin _ oneBased
  have inRetained : index ∈ sourceRetainedComponentIndices source := by
    apply Finset.mem_map.mpr
    refine ⟨oneBased, ?_, rfl⟩
    apply (definition510_memRetainedComponentLabelSet_iff base s_le_N family source.2.1 oneBased).mpr
    simpa only [oneBased, definition510Equation527ComponentIndexOfEdge,
      Equiv.apply_symm_apply, definition510RetainedRootedBaseClusterSet] using retained
  have component : family.componentAtFin index = componentMolecule base edge := by
    dsimp only [Definition55IndexedComponentFamily.componentAtFin, index]
    rw [Equiv.symm_apply_apply]
  exact sourceDiscardedGeometricFlow_retainedComponent hd positive tau source index inRetained
    query initial label (component.symm ▸ member)

variable (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- In the regular regime the entire retained factor, including AL-prime,
is unchanged by the actual discarded geometric flow. The endpoint locality
comes from the existing rooted Penrose theorems, not a supplied premise. -/
theorem sourceRetainedForestFactor_discardedFlow
    (small : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall
        parameters.Lambda split.source.2.1.1)
    (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    sourceRetainedForestFactor hd positive tau split.source split.two_le_Lambda
        (sourceDiscardedGeometricFlow hd positive tau split.source query initial) =
      sourceRetainedForestFactor hd positive tau split.source split.two_le_Lambda initial := by
  let base := definition510Equation525PhysicalUnderlyingBase split.source.1
  let data := definition510RootedTruncatedPenroseData base s_le_N
  unfold sourceRetainedForestFactor
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply congrArg₂ (· * ·)
      · apply Finset.prod_congr rfl
        intro index retained
        unfold sourceComponentBodyFactor
        rw [propext (actualTopologicalMoleculeEvent_input_congr hd positive
          parameters.Lambda parameters.Gamma tau.1 _
          (sourceDiscardedGeometricFlow_retainedComponent hd positive tau split.source index retained query initial))]
      · rfl
    · apply Finset.prod_congr rfl
      intro overlap selected
      have endpoints := data.selectionForest_edge_endpoints_mem_rootedComponentUnion
        parameters.Lambda (definition510PossibleOverlapSet base) split.source.2.1 selected
        (show data.EdgeJoins overlap
          (base.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
          (base.1.data.incidence.moleculeComponentOfEdge overlap.secondEdge) from rfl)
      have events := existsEdgeInteraction_input_congr hd positive parameters.Lambda parameters.Gamma tau.1
        (possibleOverlapMolecules base overlap)
        (sourceDiscardedGeometricFlow_retainedEdge hd positive tau split.source overlap.firstEdge endpoints.1 query initial)
        (sourceDiscardedGeometricFlow_retainedEdge hd positive tau split.source overlap.secondEdge endpoints.2 query initial)
        (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)
      exact congrArg definition57PropositionIndicator (propext events)
  · apply Finset.prod_congr rfl
    intro overlap allowed
    have endpoints := split.allowedPrime_baseComponents small ⟨overlap, allowed⟩
    exact possibleOverlapNoninteractionFactor_input_congr hd positive parameters.Lambda parameters.Gamma
      base tau.1 overlap
      (sourceDiscardedGeometricFlow_retainedEdge hd positive tau split.source overlap.firstEdge endpoints.1 query initial)
      (sourceDiscardedGeometricFlow_retainedEdge hd positive tau split.source overlap.secondEdge endpoints.2.1 query initial)

/-- The complete original regular forest operator factors into the actual
retained weighted geometric operator and actual discarded weighted geometric
operator. Every signed fiber is finite; no summability or Fubini premise is
inserted, and the equality holds at every output before arbitrary densities. -/
theorem actualRegularForestOperator_eq_retained_comp_discarded
    (small : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall
        parameters.Lambda split.source.2.1.1)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) :
    actualPenroseForestOperator (definition510Equation525PhysicalUnderlyingBase split.source.1)
        hd positive parameters.Lambda parameters.Gamma tau s_le_N split.two_le_Lambda
        split.source.2.1 density output =
      phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
        (fun intermediate => sourceRetainedForestFactor hd positive tau split.source split.two_le_Lambda intermediate *
          phaseFiberSumReal (sourceDiscardedGeometricFlow hd positive tau split.source tau.1)
            (fun initial => sourceDiscardedForestFactor hd positive tau split.source initial * density initial)
            intermediate) output := by
  change phaseFiberSumReal
    (componentGeometricProductFlow hd positive tau
      (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase split.source.1)) tau.1)
    (fun initial => actualPenroseForestWeight (definition510Equation525PhysicalUnderlyingBase split.source.1)
      hd positive parameters.Lambda parameters.Gamma tau s_le_N split.two_le_Lambda
      split.source.2.1 initial * density initial) output = _
  rw [componentGeometricProduct_partition hd positive tau _ (sourceRetainedComponentIndices split.source)]
  change phaseFiberSumReal
    (sourceRetainedGeometricFlow hd positive tau split.source tau.1 ∘
      sourceDiscardedGeometricFlow hd positive tau split.source tau.1) _ output = _
  rw [phaseFiberSumReal_comp _ _
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive tau split.source tau.1 point).2)
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive tau split.source tau.1 point).1)]
  apply tsum_congr
  intro intermediate
  change (∑' initial : {initial // sourceDiscardedGeometricFlow hd positive tau split.source tau.1 initial = intermediate.1},
    actualPenroseForestWeight (definition510Equation525PhysicalUnderlyingBase split.source.1)
      hd positive parameters.Lambda parameters.Gamma tau s_le_N split.two_le_Lambda
      split.source.2.1 initial.1 * density initial.1) =
    sourceRetainedForestFactor hd positive tau split.source split.two_le_Lambda intermediate.1 *
      ∑' initial : {initial // sourceDiscardedGeometricFlow hd positive tau split.source tau.1 initial = intermediate.1},
        sourceDiscardedForestFactor hd positive tau split.source initial.1 * density initial.1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro initial
  rw [actualPenroseForestWeight_eq_retained_mul_discarded hd positive tau split.source]
  have retained := sourceRetainedForestFactor_discardedFlow hd positive tau split small tau.1 initial.1
  rw [initial.2] at retained
  rw [retained]
  ring

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
