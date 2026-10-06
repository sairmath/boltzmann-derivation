module

public import Boltzmann.HardSphere.ExactPenroseEquation529RetainedCarrierFactors
public import Boltzmann.HardSphere.ReductionWitnessComparison

/-!
# Actual allowed-prime factor locality on the two cluster supports

Equal initial configurations on the two reconstructed cluster particle sets
give the same two partial trajectories and the same composed union trajectory.
Transporting the full interaction package along those equalities gives a
target interaction context. The proved reduction-witness independence theorem
then compares it with the context actually selected by the retained boundary.
Consequently each literal `AL'(F)` noninteraction factor depends only on the
union of its two cluster supports, even when the boundary selects contexts
independently at every full configuration. Off either cluster event, the
original neutral totalization is retained.

This discharges the existing retained-coordinate factor-locality predicate
for every supplied retained boundary, without an additional locality premise.
It does not construct such a boundary, restrict a selected forest, identify
independently reconstructed component factors, or split the complete (5.29)
multiplier. In particular the certified (5.10) order factor and its unresolved
bridge to the paper's literal overlap-order predicate are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {firstMolecule secondMolecule : Definition53OneLayerCMolecule N ell}

private theorem fixedInteraction_transfer_pairRestrictions
    (source target : Definition51FullConfiguration d N)
    (firstRestriction :
      definition51RestrictConfiguration firstMolecule.particleSet source =
        definition51RestrictConfiguration firstMolecule.particleSet target)
    (secondRestriction :
      definition51RestrictConfiguration secondMolecule.particleSet source =
        definition51RestrictConfiguration secondMolecule.particleSet target)
    (sourceContext : Definition57FixedInteractionContext
      truncated firstMolecule secondMolecule source)
    (firstEdge : firstMolecule.data.incidence.Edge)
    (secondEdge : secondMolecule.data.incidence.Edge)
    (interaction : Definition53EdgeInteraction
      sourceContext.toDefinition53InteractionContext firstEdge secondEdge) :
    ∃ targetContext : Definition57FixedInteractionContext
      truncated firstMolecule secondMolecule target,
      Definition53EdgeInteraction
        targetContext.toDefinition53InteractionContext firstEdge secondEdge := by
  classical
  have firstTrajectory :
      definition53MoleculePartialTrajectory truncated firstMolecule source =
        definition53MoleculePartialTrajectory truncated firstMolecule target := by
    funext time
    unfold definition53MoleculePartialTrajectory
    rw [firstRestriction]
  have secondTrajectory :
      definition53MoleculePartialTrajectory truncated secondMolecule source =
        definition53MoleculePartialTrajectory truncated secondMolecule target := by
    funext time
    unfold definition53MoleculePartialTrajectory
    rw [secondRestriction]
  let molecules := definition57DisjointMoleculePair firstMolecule secondMolecule
    sourceContext.particleSets_disjoint
  have composedTrajectory :
      definition53ComposedUnionTrajectory truncated molecules source =
        definition53ComposedUnionTrajectory truncated molecules target := by
    funext time
    unfold definition53ComposedUnionTrajectory
    apply congrArg (fun restricted =>
      definition51SubsetConfigurationEquiv d molecules.unionParticleSet restricted)
    funext label
    rcases Finset.mem_union.mp label.2 with hfirst | hsecond
    · change definition51AmbientComposedPartialFlowMap
          truncated.partialDynamics molecules.composedSubsets time source label.1 =
        definition51AmbientComposedPartialFlowMap
          truncated.partialDynamics molecules.composedSubsets time target label.1
      rw [definition51AmbientComposedPartialFlowMap_apply_mem
        truncated.partialDynamics molecules.composedSubsets time source
        (0 : Fin 2) label.1 (by simpa [molecules] using hfirst)]
      rw [definition51AmbientComposedPartialFlowMap_apply_mem
        truncated.partialDynamics molecules.composedSubsets time target
        (0 : Fin 2) label.1 (by simpa [molecules] using hfirst)]
      exact congrFun (congrArg
        (definition51PartialFlowMap truncated.partialDynamics
          firstMolecule.particleSet time) firstRestriction) ⟨label.1, hfirst⟩
    · change definition51AmbientComposedPartialFlowMap
          truncated.partialDynamics molecules.composedSubsets time source label.1 =
        definition51AmbientComposedPartialFlowMap
          truncated.partialDynamics molecules.composedSubsets time target label.1
      rw [definition51AmbientComposedPartialFlowMap_apply_mem
        truncated.partialDynamics molecules.composedSubsets time source
        (1 : Fin 2) label.1 (by simpa [molecules] using hsecond)]
      rw [definition51AmbientComposedPartialFlowMap_apply_mem
        truncated.partialDynamics molecules.composedSubsets time target
        (1 : Fin 2) label.1 (by simpa [molecules] using hsecond)]
      exact congrFun (congrArg
        (definition51PartialFlowMap truncated.partialDynamics
          secondMolecule.particleSet time) secondRestriction) ⟨label.1, hsecond⟩
  let ReductionPackage
      (molecule : Definition53OneLayerCMolecule N ell)
      (gamma : RawTrajectory d molecule.data.incidence.lineCount) :=
    PSigma fun reduction : AssociatedTopologicalReduction
        molecule.data epsilon gamma tau =>
      Definition53ReductionMatchesParticleLines molecule reduction ∧
        (∀ (time : ℝ≥0)
          (particlePair : DistinctParticlePair molecule.data.incidence.lineCount),
          time ∈ Set.Icc 0 tau →
          ParticlePairPrecollisionalAt epsilon gamma time particlePair →
          Definition53PrecollisionRepresentedByMolecule
            molecule reduction time particlePair)
  let ExactEdgeInteraction
      (firstGamma : RawTrajectory d firstMolecule.data.incidence.lineCount)
      (secondGamma : RawTrajectory d secondMolecule.data.incidence.lineCount)
      (composedGamma : RawTrajectory d
        (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)))
      (firstReduction : ReductionPackage firstMolecule firstGamma)
      (secondReduction : ReductionPackage secondMolecule secondGamma)
      (composedAdmissible : AdmissibleTrajectory epsilon composedGamma) : Prop :=
    let firstPiece :=
      (firstReduction.fst.segmentPieceEquiv
        (molecules.first.data.incidence.maximalOvSegmentOf firstEdge)).1
    let secondPiece :=
      (secondReduction.fst.segmentPieceEquiv
        (molecules.second.data.incidence.maximalOvSegmentOf secondEdge)).1
    let edgePrecollisionAt := fun time : ℝ≥0 =>
      time ∈ Set.Icc 0 tau ∧
        time ∈ firstPiece.times ∧ time ∈ secondPiece.times ∧
        ParticlePairPrecollisionalAt epsilon composedGamma time
          (molecules.edgeParticlePair firstEdge secondEdge)
    let governingValue := fun elapsed : ℝ≥0 =>
      definition43GoverningProperty truncated.reading
        (truncated.truncationContext molecules.unionParticleSet).toDefinition43TruncationContext
        elapsed
        (admissibleHistoryOfTrajectory composedGamma composedAdmissible elapsed)
        (molecules.edgeParticlePair firstEdge secondEdge)
    ¬ ((∀ time : ℝ≥0, ¬ edgePrecollisionAt time) ∨
      ∃ time : ℝ≥0, edgePrecollisionAt time ∧ governingValue time = false)
  let InteractionPackage
      (firstGamma : RawTrajectory d firstMolecule.data.incidence.lineCount)
      (secondGamma : RawTrajectory d secondMolecule.data.incidence.lineCount)
      (composedGamma : RawTrajectory d
        (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet))) :=
    PSigma fun firstReduction : ReductionPackage firstMolecule firstGamma =>
      PSigma fun secondReduction : ReductionPackage secondMolecule secondGamma =>
        PSigma fun composedAdmissible : AdmissibleTrajectory epsilon composedGamma =>
          ExactEdgeInteraction firstGamma secondGamma composedGamma
            firstReduction secondReduction composedAdmissible
  let sourceFirstPackage : ReductionPackage firstMolecule
      (definition53MoleculePartialTrajectory truncated firstMolecule source) :=
    ⟨sourceContext.firstReduction.reduction,
      sourceContext.firstReduction.particleLines,
      sourceContext.firstReduction.noUnexpectedPrecollisions⟩
  let sourceSecondPackage : ReductionPackage secondMolecule
      (definition53MoleculePartialTrajectory truncated secondMolecule source) :=
    ⟨sourceContext.secondReduction.reduction,
      sourceContext.secondReduction.particleLines,
      sourceContext.secondReduction.noUnexpectedPrecollisions⟩
  have sourceComposedAdmissible : AdmissibleTrajectory epsilon
      (definition53ComposedUnionTrajectory truncated molecules source) :=
    sourceContext.composedAdmissible
  have sourceExactInteraction : ExactEdgeInteraction
      (definition53MoleculePartialTrajectory truncated firstMolecule source)
      (definition53MoleculePartialTrajectory truncated secondMolecule source)
      (definition53ComposedUnionTrajectory truncated molecules source)
      sourceFirstPackage sourceSecondPackage sourceComposedAdmissible := by
    change Definition53EdgeInteraction
      sourceContext.toDefinition53InteractionContext firstEdge secondEdge
    exact interaction
  let sourcePackage : InteractionPackage
      (definition53MoleculePartialTrajectory truncated firstMolecule source)
      (definition53MoleculePartialTrajectory truncated secondMolecule source)
      (definition53ComposedUnionTrajectory truncated molecules source) :=
    ⟨sourceFirstPackage, sourceSecondPackage,
      sourceComposedAdmissible, sourceExactInteraction⟩
  let firstTransportedPackage : InteractionPackage
      (definition53MoleculePartialTrajectory truncated firstMolecule target)
      (definition53MoleculePartialTrajectory truncated secondMolecule source)
      (definition53ComposedUnionTrajectory truncated molecules source) :=
    firstTrajectory ▸ sourcePackage
  let secondTransportedPackage : InteractionPackage
      (definition53MoleculePartialTrajectory truncated firstMolecule target)
      (definition53MoleculePartialTrajectory truncated secondMolecule target)
      (definition53ComposedUnionTrajectory truncated molecules source) :=
    secondTrajectory ▸ firstTransportedPackage
  let targetPackage : InteractionPackage
      (definition53MoleculePartialTrajectory truncated firstMolecule target)
      (definition53MoleculePartialTrajectory truncated secondMolecule target)
      (definition53ComposedUnionTrajectory truncated molecules target) :=
    composedTrajectory ▸ secondTransportedPackage
  let targetFirstPackage := targetPackage.fst
  let targetSecondPackage := targetPackage.snd.fst
  let targetComposedAdmissible := targetPackage.snd.snd.fst
  let targetContext : Definition57FixedInteractionContext
      truncated firstMolecule secondMolecule target := {
    particleSets_disjoint := sourceContext.particleSets_disjoint
    firstReduction := {
      reduction := targetFirstPackage.fst
      particleLines := targetFirstPackage.snd.1
      noUnexpectedPrecollisions := targetFirstPackage.snd.2 }
    secondReduction := {
      reduction := targetSecondPackage.fst
      particleLines := targetSecondPackage.snd.1
      noUnexpectedPrecollisions := targetSecondPackage.snd.2 }
    composedAdmissible := targetComposedAdmissible }
  refine ⟨targetContext, ?_⟩
  have targetInteraction := targetPackage.snd.snd.snd
  change Definition53EdgeInteraction
    targetContext.toDefinition53InteractionContext firstEdge secondEdge at targetInteraction
  exact targetInteraction

/-- Two actual fixed interaction contexts have the same edge-interaction
event whenever the two initial configurations agree on each molecule's
particle set. The selected reduction witnesses need not agree. -/
theorem definition57FixedInteractionContext_edgeInteraction_iff_of_pairRestrictions_eq
    {source target : Definition51FullConfiguration d N}
    (sourceContext : Definition57FixedInteractionContext
      truncated firstMolecule secondMolecule source)
    (targetContext : Definition57FixedInteractionContext
      truncated firstMolecule secondMolecule target)
    (firstRestriction :
      definition51RestrictConfiguration firstMolecule.particleSet source =
        definition51RestrictConfiguration firstMolecule.particleSet target)
    (secondRestriction :
      definition51RestrictConfiguration secondMolecule.particleSet source =
        definition51RestrictConfiguration secondMolecule.particleSet target)
    (firstEdge : firstMolecule.data.incidence.Edge)
    (secondEdge : secondMolecule.data.incidence.Edge) :
    Definition53EdgeInteraction
        sourceContext.toDefinition53InteractionContext firstEdge secondEdge ↔
      Definition53EdgeInteraction
        targetContext.toDefinition53InteractionContext firstEdge secondEdge := by
  constructor
  · intro hsource
    obtain ⟨transported, htransported⟩ :=
      fixedInteraction_transfer_pairRestrictions source target
        firstRestriction secondRestriction sourceContext firstEdge secondEdge hsource
    exact (definition57FixedInteractionContext_edgeInteraction_iff
      transported targetContext firstEdge secondEdge).mp htransported
  · intro htarget
    obtain ⟨transported, htransported⟩ :=
      fixedInteraction_transfer_pairRestrictions target source
        firstRestriction.symm secondRestriction.symm targetContext
          firstEdge secondEdge htarget
    exact (definition57FixedInteractionContext_edgeInteraction_iff
      transported sourceContext firstEdge secondEdge).mp htransported

namespace Definition510Equation529RetainedBoundary

variable {s : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {two_le_Lambda : 2 ≤ Lambda}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {layerWidth : PositiveLayerWidth}

/-- A literal allowed-prime factor depends only on the union of the two
reconstructed cluster supports. This includes the original value 1 off
either cluster event, and imposes no locality requirement on the boundary's
configuration-dependent selection of interaction contexts. -/
theorem retainedAllowedPrimeAmbientFactor_dependsOnly_pairSupport
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon layerWidth)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    Definition51FunctionDependsOnlyOn
      ((realization.equation510Boundary.clusters.molecule
          (realization.allowedPrimePair index).first.1).particleSet ∪
        (realization.equation510Boundary.clusters.molecule
          (realization.allowedPrimePair index).second.1).particleSet)
      (realization.retainedAllowedPrimeAmbientFactor index) := by
  classical
  intro source target hrestriction
  let firstMolecule := realization.equation510Boundary.clusters.molecule
    (realization.allowedPrimePair index).first.1
  let secondMolecule := realization.equation510Boundary.clusters.molecule
    (realization.allowedPrimePair index).second.1
  have firstRestriction :
      definition51RestrictConfiguration firstMolecule.particleSet source =
        definition51RestrictConfiguration firstMolecule.particleSet target := by
    funext label
    exact congrFun hrestriction ⟨label.1, Finset.mem_union_left _ label.2⟩
  have secondRestriction :
      definition51RestrictConfiguration secondMolecule.particleSet source =
        definition51RestrictConfiguration secondMolecule.particleSet target := by
    funext label
    exact congrFun hrestriction ⟨label.1, Finset.mem_union_right _ label.2⟩
  have firstEvent : realization.allowedPrimeFirstClusterEvent index source ↔
      realization.allowedPrimeFirstClusterEvent index target := by
    change Definition53TruncatedMoleculeEvent realization.truncated firstMolecule source ↔
      Definition53TruncatedMoleculeEvent realization.truncated firstMolecule target
    rw [← definition53TruncatedMoleculeIndicator_eq_one_iff
        realization.truncated firstMolecule source,
      ← definition53TruncatedMoleculeIndicator_eq_one_iff
        realization.truncated firstMolecule target,
      definition53TruncatedMoleculeIndicator_dependsOnly_particleSet
        realization.truncated firstMolecule source target firstRestriction]
  have secondEvent : realization.allowedPrimeSecondClusterEvent index source ↔
      realization.allowedPrimeSecondClusterEvent index target := by
    change Definition53TruncatedMoleculeEvent realization.truncated secondMolecule source ↔
      Definition53TruncatedMoleculeEvent realization.truncated secondMolecule target
    rw [← definition53TruncatedMoleculeIndicator_eq_one_iff
        realization.truncated secondMolecule source,
      ← definition53TruncatedMoleculeIndicator_eq_one_iff
        realization.truncated secondMolecule target,
      definition53TruncatedMoleculeIndicator_dependsOnly_particleSet
        realization.truncated secondMolecule source target secondRestriction]
  have interactionIff : realization.allowedPrimeInteraction index source ↔
      realization.allowedPrimeInteraction index target := by
    by_cases firstSource : realization.allowedPrimeFirstClusterEvent index source
    · have firstTarget := firstEvent.mp firstSource
      by_cases secondSource : realization.allowedPrimeSecondClusterEvent index source
      · have secondTarget := secondEvent.mp secondSource
        simp only [allowedPrimeInteraction, dite_eq_left firstSource,
          dite_eq_left secondSource, dite_eq_left firstTarget, dite_eq_left secondTarget]
        exact definition57FixedInteractionContext_edgeInteraction_iff_of_pairRestrictions_eq
          (realization.interactionContext source index firstSource secondSource)
          (realization.interactionContext target index firstTarget secondTarget)
          firstRestriction secondRestriction
          (realization.allowedPrimePair index).firstEdge
          (realization.allowedPrimePair index).secondEdge
      · have secondTarget := fun h => secondSource (secondEvent.mpr h)
        simp only [allowedPrimeInteraction, dite_eq_left firstSource,
          dite_eq_right secondSource, dite_eq_left firstTarget, dite_eq_right secondTarget]
    · have firstTarget := fun h => firstSource (firstEvent.mpr h)
      simp only [allowedPrimeInteraction, dite_eq_right firstSource, dite_eq_right firstTarget]
  change realization.allowedPrimeNoninteractionFactor index source =
    realization.allowedPrimeNoninteractionFactor index target
  rw [← realization.one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor
      index source,
    ← realization.one_sub_allowedPrimeInteractionIndicator_eq_noninteractionFactor
      index target]
  unfold allowedPrimeInteractionIndicator Boltzmann.Combinatorics.penroseEventIndicator
  rw [propext interactionIff]

/-- The stronger pair-support locality implies locality on the retained
molecule's exact ambient particle set by the proved cluster-support inclusion. -/
theorem retainedAllowedPrimeAmbientFactor_dependsOnly_ambient
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon layerWidth)
    (index : Definition510AllowedPrimeIndex
      base s_le_N Lambda two_le_Lambda F) :
    Definition51FunctionDependsOnlyOn
      realization.equation510Boundary.ambient.particleSet
      (realization.retainedAllowedPrimeAmbientFactor index) := by
  apply definition51FunctionDependsOnlyOn_mono
    (Finset.union_subset
      (definition57ExactEquation510ClusterParticleSet_subset_ambient
        realization.retained realization.equation510Boundary
        (realization.allowedPrimePair index).first.1)
      (definition57ExactEquation510ClusterParticleSet_subset_ambient
        realization.retained realization.equation510Boundary
        (realization.allowedPrimePair index).second.1))
    (realization.retainedAllowedPrimeAmbientFactor index)
  exact realization.retainedAllowedPrimeAmbientFactor_dependsOnly_pairSupport index

/-- The existing allowed-prime factor-locality interface is inhabited for
every supplied retained boundary. No additional semantic hypothesis is used. -/
theorem allowedPrimeFactorLocality_proved
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon layerWidth) :
    Definition510Equation529AllowedPrimeFactorLocality realization := by
  intro index
  exact realization.retainedAllowedPrimeAmbientFactor_dependsOnly_ambient index

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
