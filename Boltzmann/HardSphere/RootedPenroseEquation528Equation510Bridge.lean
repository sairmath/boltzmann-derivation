module

public import Boltzmann.HardSphere.ExactPenroseEquation510MiddleLocality
public import Boltzmann.HardSphere.ExactPenroseEquation529
public import Boltzmann.HardSphere.PartialDynamicsLocalizedFactorization
public import Boltzmann.HardSphere.RootedPenroseEquation528TruncatedIndicators
public import Boltzmann.Molecule.ComponentRestriction

/-!
# Regular retained equation-(5.10) bridge for equation (5.28)

This file connects the rooted localized regrouping theorem to the exact
equation-(5.10) carrier used by the regular retained molecule in equation
(5.29).
Every unresolved geometric or dynamical identification is retained as a
field of one explicit bridge, while support equality and middle locality are
derived:

* retained component labels are equivalent to the exact deleted clusters of
  the retained molecule, and the standalone component molecules agree;
* every indexed component, retained or discarded, is a complete singleton
  restriction of the fixed base C-molecule with compatible physical labels;
* the retained support is proved to agree with the exact ambient support;
* multiplicity-free joined cluster-edge pairs are equivalent to the selected
  forest edges, with the required source-edge-pair law;
* the boundary-certified middle multiplier is proved to depend only on the
  retained ambient support;
* the ordered retained partial-flow block agrees with the lifted associated
  transport after multiplication by the complete certified truncated
  indicator.

Under precisely these fields, the retained partial-flow localized block
followed by the positive selected-interaction and certified `1_prec`
multiplier is exactly

the lifted retained associated transport after the certified
`1_M^{Lambda,Gamma}` multiplier.

Combining this identification with the already proved localized regrouping
gives a partial-flow retained-regrouping analogue of the last-line step of
equation (5.28) on the common full-configuration carrier, specialized to the
regular family.  It
does not identify the initial printed operator `S_{M_F} o 1_{M_F}` with the
full localized block, and it does not cover the error-family retained
representative.  Its discarded factors are still Definition-5.1 partial-flow
operators; their identification with the molecule-prescribed operators needs
the support-restricted bridge from Lemma 5.6.  The later `AL'(F)` factor from
equation (5.29) does not occur anywhere in this bridge.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-- The selected-forest edge carrier occurring in equation (5.28). -/
abbrev Definition510SelectedForestOverlapIndex
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda) :=
  {overlap : Definition510PossibleOverlap base // overlap ∈ F.1}

/-- The conditional regular retained boundary between the rooted partial-flow
expression modeled on equation (5.28) and the retained equation-(5.10)
molecule.

The selected-pair source law is stronger than a cardinality equality: it
identifies the actual two base edges represented by every multiplicity-free
joined-pair index.  `retainedTransport_on_truncatedIndicator` is deliberately
separate from the combinatorial fields because it is the support-restricted
dynamics-coherence input.  The singleton component-restriction fields make
the otherwise abstract `IsComponent` predicate irrelevant to the physical
meaning of both the retained and discarded factors. -/
structure Definition510Equation528RegularEquation510Bridge
    {N ell k s Lambda Gamma d : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (two_le_Lambda : 2 ≤ Lambda)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap
          realization.truncated.partialDynamics
          (components.component index).particleSet tau.1)) where
  componentRestriction : ∀ index,
    ComponentRestrictionRealization base.1.data
      (components.component index).data
      {components.componentEquiv index}
  componentLineLabel : ∀ index
      (line : ComponentRestrictionLine base.1.data
        (componentRestriction index).sourceWellFormed.lineEndWellFormed
        {components.componentEquiv index}),
    (components.component index).particleLabel
        ((componentRestriction index).lineEquiv line) =
      base.1.particleLabel line.1
  retainedClusterEquiv :
    {index : Definition55ComponentLabel k //
      index ∈ definition510RetainedComponentLabelSet
        base s_le_N components F} ≃
      Definition57ExactCluster realization.retained.molecule
  retainedComponent_eq_reconstruction : ∀ index,
    components.component index.1 =
      realization.equation510Boundary.clusters.molecule
        (retainedClusterEquiv index)
  selectedPairEquiv :
    Definition57ExactJoinedClusterEdgePair realization.retained ≃
      Definition510SelectedForestOverlapIndex base s_le_N F
  selectedPair_source_pair : ∀ pair,
    Sym2.map
        (fun endpoint : Definition57ExactClusterEdge realization.retained ↦
          realization.sourceDeletedEdge endpoint.2.1)
        pair.1 =
      Sym2.mk (selectedPairEquiv pair).1.firstEdge
        (selectedPairEquiv pair).1.secondEdge
  retainedTransport_on_truncatedIndicator :
    (definition57ComposeOperators
        ((definition510IndexedComponentTruncatedIndicatorFamily
          base components realization.truncated summable).flowOperators
            (definition510RetainedComponentLabelList
              base s_le_N components F))).comp
        (definition57MultiplicationOperator
          realization.truncatedIndicator) =
      realization.transportOnPhase.comp
        (definition57MultiplicationOperator
          realization.truncatedIndicator)

namespace Definition510Equation528RegularEquation510Bridge

variable {N ell k s Lambda Gamma d : ℕ}
  {IsComponent : Definition55ComponentRealizationPredicate N ell}
  {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N}
  {components : Definition55IndexedComponentFamily (k := k)
    IsComponent base}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {two_le_Lambda : 2 ≤ Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}
  {realization : Definition510Equation529RetainedBoundary (d := d)
    base s_le_N Lambda two_le_Lambda Gamma F epsilon tau}
  {summable : ∀ index : Definition55ComponentLabel k,
    Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap
        realization.truncated.partialDynamics
        (components.component index).particleSet tau.1)}

/-- The boundary-certified middle multiplier written directly as a product over the
selected forest.  Each forest edge is transported back to its unique
multiplicity-free joined-pair index before evaluating the concrete
Definition-5.3 interaction indicator. -/
noncomputable def selectedForestMiddleMultiplier
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable) :
    Definition51FullConfiguration d N → ℝ :=
  fun z0 ↦
    (∏ overlap : Definition510SelectedForestOverlapIndex base s_le_N F,
      definition57ExactJoinedPairInteractionIndicator
        realization.truncated realization.retained
          realization.equation510Boundary z0
          (bridge.selectedPairEquiv.symm overlap)) *
      definition57PropositionIndicator
        (Definition57ExactCertifiedOverlapOrderEvent
          realization.truncated realization.retained
            realization.equation510Boundary.ambient z0)

/-- Reindexing the multiplicity-free joined-pair product by the certified
selected-forest equivalence changes no factor.  The bridge's source-pair law
certifies that this is an equivalence of the physical selected edges, not
merely an arbitrary equivalence of finite sets. -/
theorem exactMiddle_eq_selectedForestMiddle
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactEquation510MiddleMultiplier
        realization.truncated realization.retained
          realization.equation510Boundary z0 =
      bridge.selectedForestMiddleMultiplier z0 := by
  unfold definition57ExactEquation510MiddleMultiplier
    selectedForestMiddleMultiplier
  apply congrArg (fun product : ℝ ↦ product *
    definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent
        realization.truncated realization.retained
          realization.equation510Boundary.ambient z0))
  apply Fintype.prod_equiv bridge.selectedPairEquiv
  intro pair
  rw [bridge.selectedPairEquiv.symm_apply_apply]

/-- Function form of the selected-forest reindexing. -/
theorem exactMiddle_eq_selectedForestMiddle_function
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable) :
    definition57ExactEquation510MiddleMultiplier
        realization.truncated realization.retained
          realization.equation510Boundary =
      bridge.selectedForestMiddleMultiplier := by
  funext z0
  exact bridge.exactMiddle_eq_selectedForestMiddle z0

/-- The exact ambient particle support of the retained equation-(5.10)
molecule is the union of the retained component supports.  This equality is
derived from the reconstruction and label equivalences; it is not a field of
the bridge. -/
theorem ambientSupport_eq_retainedComponentParticleSupport
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable) :
    realization.equation510Boundary.ambient.particleSet =
      definition510RetainedComponentParticleSupport
        base s_le_N components F := by
  classical
  ext label
  constructor
  · intro hambient
    rw [← definition57ExactEquation510ClusterParticleSets_cover_ambient
      realization.retained realization.equation510Boundary,
      Finset.mem_biUnion] at hambient
    rcases hambient with ⟨cluster, _, hcluster⟩
    let index := bridge.retainedClusterEquiv.symm cluster
    rw [definition510RetainedComponentParticleSupport,
      Finset.mem_biUnion]
    refine ⟨index.1, index.2, ?_⟩
    rw [bridge.retainedComponent_eq_reconstruction index]
    simpa [index] using hcluster
  · intro hretained
    rw [definition510RetainedComponentParticleSupport,
      Finset.mem_biUnion] at hretained
    rcases hretained with ⟨index, hindex, hcomponent⟩
    let retainedIndex :
        {current : Definition55ComponentLabel k //
          current ∈ definition510RetainedComponentLabelSet
            base s_le_N components F} :=
      ⟨index, hindex⟩
    rw [← definition57ExactEquation510ClusterParticleSets_cover_ambient
      realization.retained realization.equation510Boundary,
      Finset.mem_biUnion]
    refine ⟨bridge.retainedClusterEquiv retainedIndex,
      Finset.mem_univ _, ?_⟩
    rw [← bridge.retainedComponent_eq_reconstruction retainedIndex]
    exact hcomponent

/-- The retained-coordinate dependence required to move every discarded
localized component past the middle multiplier. -/
theorem middleDependsOnRetained
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable) :
    Definition51FunctionDependsOnlyOn
      (definition510RetainedComponentParticleSupport
        base s_le_N components F)
      (definition57ExactEquation510MiddleMultiplier
        realization.truncated realization.retained
          realization.equation510Boundary) := by
  rw [← bridge.ambientSupport_eq_retainedComponentParticleSupport]
  exact definition57ExactEquation510MiddleMultiplier_dependsOnly_ambient
    realization.truncated realization.retained
      realization.equation510Boundary

/-- Reindex the pointwise product of retained local component indicators by
the exact deleted-cluster carrier of the retained equation-(5.10) molecule. -/
theorem retainedMultiplierProduct_eq_clusterMultiplier
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable)
    (z0 : Definition51FullConfiguration d N) :
    let localized := definition510IndexedComponentTruncatedIndicatorFamily
      base components realization.truncated summable
    localized.multiplierProduct
        (definition510RetainedComponentLabelList
          base s_le_N components F) z0 =
      definition57ExactEquation510ClusterMultiplier
        realization.truncated realization.retained
          realization.equation510Boundary z0 := by
  dsimp only
  unfold Definition51LocalizedPartialFlowComponentFamily.multiplierProduct
    definition510RetainedComponentLabelList
    definition57ExactEquation510ClusterMultiplier
  rw [Finset.prod_map_toList]
  rw [Finset.prod_subtype
    (definition510RetainedComponentLabelSet
      base s_le_N components F) (fun _ ↦ Iff.rfl)]
  apply Fintype.prod_equiv bridge.retainedClusterEquiv
  intro index
  change definition53TruncatedMoleculeIndicator realization.truncated
      (components.component index.1) z0 =
    definition53TruncatedMoleculeIndicator realization.truncated
      (realization.equation510Boundary.clusters.molecule
        (bridge.retainedClusterEquiv index)) z0
  rw [bridge.retainedComponent_eq_reconstruction index]

/-- Function form of the preceding product reindexing. -/
theorem retainedMultiplierProduct_eq_clusterMultiplier_function
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable) :
    let localized := definition510IndexedComponentTruncatedIndicatorFamily
      base components realization.truncated summable
    localized.multiplierProduct
        (definition510RetainedComponentLabelList
          base s_le_N components F) =
      definition57ExactEquation510ClusterMultiplier
        realization.truncated realization.retained
          realization.equation510Boundary := by
  dsimp only
  funext z0
  exact bridge.retainedMultiplierProduct_eq_clusterMultiplier z0

/-- Exact equation-(5.10) identification of the retained block in equation
(5.28).  The left side is the literal list of partial-flow localized factors
`S_{p(M_j)}^{Lambda,Gamma} o 1_{M_j}`, followed by the positive
selected-interaction product and the certified `1_prec` refinement.  The
right side is the retained associated transport
followed by the complete equation-(5.10) truncated indicator. -/
theorem retainedLocalizedBlock_eq_equation510Operator
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable) :
    let localized := definition510IndexedComponentTruncatedIndicatorFamily
      base components realization.truncated summable
    (definition57ComposeOperators
        (localized.operators
          (definition510RetainedComponentLabelList
            base s_le_N components F))).comp
        (definition57MultiplicationOperator
          (definition57ExactEquation510MiddleMultiplier
            realization.truncated realization.retained
              realization.equation510Boundary)) =
      realization.transportOnPhase.comp
        (definition57MultiplicationOperator
          realization.truncatedIndicator) := by
  dsimp only
  let localized := definition510IndexedComponentTruncatedIndicatorFamily
    base components realization.truncated summable
  have hfactor :=
    definition51LocalizedPartialFlowComponentOperators_factorization
      realization.truncated.partialDynamics tau.1 localized
      (definition510RetainedComponentLabelList
        base s_le_N components F)
      (Finset.nodup_toList _)
      (by
        intro first _ second _ hne
        exact components.particleSets_disjoint first second hne)
  have hproduct :=
    bridge.retainedMultiplierProduct_eq_clusterMultiplier_function
  change (definition57ComposeOperators
      (localized.operators
        (definition510RetainedComponentLabelList
          base s_le_N components F))).comp
      (definition57MultiplicationOperator
        (definition57ExactEquation510MiddleMultiplier
          realization.truncated realization.retained
            realization.equation510Boundary)) = _
  rw [hfactor, LinearMap.comp_assoc, hproduct]
  rw [← definition57ExactTruncatedMoleculeMultiplicationOperator_factorization
    realization.truncated realization.retained
      realization.equation510Boundary]
  exact bridge.retainedTransport_on_truncatedIndicator

/-- Selected-forest-indexed form of the retained equation-(5.10)
identification.  Unlike the preceding theorem, the multiplier displayed on
the left is literally indexed by the selected forest `F`. -/
theorem retainedLocalizedBlock_selectedForestMiddle_eq_equation510Operator
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable) :
    let localized := definition510IndexedComponentTruncatedIndicatorFamily
      base components realization.truncated summable
    (definition57ComposeOperators
        (localized.operators
          (definition510RetainedComponentLabelList
            base s_le_N components F))).comp
        (definition57MultiplicationOperator
          bridge.selectedForestMiddleMultiplier) =
      realization.transportOnPhase.comp
        (definition57MultiplicationOperator
          realization.truncatedIndicator) := by
  rw [← bridge.exactMiddle_eq_selectedForestMiddle_function]
  exact bridge.retainedLocalizedBlock_eq_equation510Operator

end Definition510Equation528RegularEquation510Bridge

/-! ## Equation (5.28) on the common ambient carrier -/

/-- Exact conditional partial-flow regular-family retained-regrouping step
modeled on equation
(5.28).

The full localized component block followed by the selected-forest middle
equals the retained associated molecule operator followed on the right by
the ordered discarded localized block.  Universal summability, both Fubini
orders, and every unresolved geometric/dynamical identification occur in the
arguments or in `bridge`; none is inferred from the paper notation.  The
discarded factors remain partial-flow localized operators, not yet the
molecule-prescribed `S_{M_j} o 1_{M_j}` factors.  This
does not formalize the first equality from `S_{M_F} o 1_{M_F}` to the full
localized expression, and the use of the equation-(5.29) boundary restricts
this theorem to the regular family. -/
theorem definition510Equation528_regularRetainedRegrouping_atEquation510Bridge
    {N ell k s Lambda Gamma d : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (two_le_Lambda : 2 ≤ Lambda)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap
          realization.truncated.partialDynamics
          (components.component index).particleSet tau.1))
    (twoOrderWitness : ∀ first second : Definition55ComponentLabel k,
      first ≠ second →
        Definition51PartialFlowTwoOrderWitness
          realization.truncated.partialDynamics tau.1
          (components.component first).particleSet
          (components.component second).particleSet)
    (bridge : Definition510Equation528RegularEquation510Bridge
      base s_le_N components F two_le_Lambda epsilon tau
        realization summable) :
    let localized := definition510IndexedComponentTruncatedIndicatorFamily
      base components realization.truncated summable
    (definition57ComposeOperators
        (localized.operators
          (definition510FullComponentLabelList k))).comp
        (definition57MultiplicationOperator
          bridge.selectedForestMiddleMultiplier) =
      realization.transportOnPhase.comp
        ((definition57MultiplicationOperator
          realization.truncatedIndicator).comp
          (definition57ComposeOperators
            (localized.operators
              (definition510DiscardedComponentLabelList
                base s_le_N components F)))) := by
  dsimp only
  let localized := definition510IndexedComponentTruncatedIndicatorFamily
    base components realization.truncated summable
  have hmiddle := bridge.exactMiddle_eq_selectedForestMiddle_function
  have hregroup :=
    definition510Equation528_rootedComponentTruncatedIndicators_regrouping
      base s_le_N components F realization.truncated summable
        twoOrderWitness
        (definition57ExactEquation510MiddleMultiplier
          realization.truncated realization.retained
            realization.equation510Boundary)
        bridge.middleDependsOnRetained
  have hretained := bridge.retainedLocalizedBlock_eq_equation510Operator
  change (definition57ComposeOperators
      (localized.operators
        (definition510FullComponentLabelList k))).comp
      (definition57MultiplicationOperator
        bridge.selectedForestMiddleMultiplier) = _
  rw [← hmiddle]
  rw [hregroup, ← LinearMap.comp_assoc, hretained,
    LinearMap.comp_assoc]

end

end Boltzmann.HardSphere
