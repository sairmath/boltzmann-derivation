import Boltzmann.HardSphere.ExactPenroseEquation510Middle
import Boltzmann.HardSphere.PartialDynamicsFunctionLocality

/-!
# Locality of the joined-pair factors in equation (5.10)

Every distinct joined-pair factor in equation (5.10) is a literal
Definition-5.3 edge-interaction indicator for two reconstructed clusters.
The exact reconstruction theorem places both cluster particle sets inside
the ambient particle set of the one-layer molecule.  Consequently equality
of two initial configurations on the ambient support identifies both local
partial trajectories and the composed two-cluster trajectory.

This file transports the complete fixed interaction context across those
trajectory equalities: both molecule-reduction witnesses, the absolute
composed trajectory, its admissibility certificate, its agreement with the
elapsed composition, and the Definition-5.3 edge-interaction proof.  Thus no
extra locality hypothesis is required for the joined-pair factor.  Locality
of the separate certified overlap-order factor remains a distinct
obligation.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The Definition-5.3 interaction event for one exact joined pair depends
only on the ambient particle coordinates of the equation-(5.10) molecule.
The proof transports the entire fixed interaction context, rather than
replacing the source event by an arbitrary phase-space predicate. -/
theorem definition57ExactJoinedPairInteractionEvent_dependsOnly_ambient
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (pair : Definition57ExactJoinedClusterEdgePair M)
    (first second : Definition51FullConfiguration d N)
    (hrestriction :
      definition51RestrictConfiguration boundary.ambient.particleSet first =
        definition51RestrictConfiguration boundary.ambient.particleSet second) :
    Definition57ExactJoinedPairInteractionEvent
        truncated M boundary first pair ↔
      Definition57ExactJoinedPairInteractionEvent
        truncated M boundary second pair := by
  classical
  let firstMolecule :=
    boundary.clusters.molecule (boundary.joinedPair pair).first.1
  let secondMolecule :=
    boundary.clusters.molecule (boundary.joinedPair pair).second.1
  have firstSubset : firstMolecule.particleSet ⊆
      boundary.ambient.particleSet := by
    exact definition57ExactEquation510ClusterParticleSet_subset_ambient
      M boundary (boundary.joinedPair pair).first.1
  have secondSubset : secondMolecule.particleSet ⊆
      boundary.ambient.particleSet := by
    exact definition57ExactEquation510ClusterParticleSet_subset_ambient
      M boundary (boundary.joinedPair pair).second.1
  let transfer : ∀
      (source target : Definition51FullConfiguration d N),
      definition51RestrictConfiguration
          boundary.ambient.particleSet source =
        definition51RestrictConfiguration
          boundary.ambient.particleSet target →
      Nonempty (Definition57ExactJoinedPairInteractionWitness
        truncated M boundary source pair) →
      Nonempty (Definition57ExactJoinedPairInteractionWitness
        truncated M boundary target pair) := by
    intro source target hsourceTarget
    rintro ⟨witness⟩
    have sourceFirstRestriction :
        definition51RestrictConfiguration firstMolecule.particleSet source =
          definition51RestrictConfiguration firstMolecule.particleSet target := by
      funext label
      exact congrFun hsourceTarget ⟨label.1, firstSubset label.2⟩
    have sourceSecondRestriction :
        definition51RestrictConfiguration secondMolecule.particleSet source =
          definition51RestrictConfiguration secondMolecule.particleSet target := by
      funext label
      exact congrFun hsourceTarget ⟨label.1, secondSubset label.2⟩
    have sourceFirstTrajectory :
        definition53MoleculePartialTrajectory truncated firstMolecule source =
          definition53MoleculePartialTrajectory truncated firstMolecule target := by
      funext time
      unfold definition53MoleculePartialTrajectory
      rw [sourceFirstRestriction]
    have sourceSecondTrajectory :
        definition53MoleculePartialTrajectory truncated secondMolecule source =
          definition53MoleculePartialTrajectory truncated secondMolecule target := by
      funext time
      unfold definition53MoleculePartialTrajectory
      rw [sourceSecondRestriction]
    let molecules := definition57DisjointMoleculePair
      firstMolecule secondMolecule witness.context.particleSets_disjoint
    have composedTrajectory :
        definition53ComposedUnionTrajectory truncated molecules source =
          definition53ComposedUnionTrajectory truncated molecules target := by
      funext time
      unfold definition53ComposedUnionTrajectory
      apply congrArg (fun restricted ↦
        definition51SubsetConfigurationEquiv d
          molecules.unionParticleSet restricted)
      funext label
      rcases Finset.mem_union.mp label.2 with hfirst | hsecond
      · change definition51AmbientComposedPartialFlowMap
            truncated.partialDynamics molecules.composedSubsets time source
            label.1 =
          definition51AmbientComposedPartialFlowMap
            truncated.partialDynamics molecules.composedSubsets time target
            label.1
        rw [definition51AmbientComposedPartialFlowMap_apply_mem
          truncated.partialDynamics molecules.composedSubsets time source
          (0 : Fin 2) label.1 (by simpa [molecules] using hfirst)]
        rw [definition51AmbientComposedPartialFlowMap_apply_mem
          truncated.partialDynamics molecules.composedSubsets time target
          (0 : Fin 2) label.1 (by simpa [molecules] using hfirst)]
        exact congrFun (congrArg
          (definition51PartialFlowMap truncated.partialDynamics
            firstMolecule.particleSet time) sourceFirstRestriction)
          ⟨label.1, hfirst⟩
      · change definition51AmbientComposedPartialFlowMap
            truncated.partialDynamics molecules.composedSubsets time source
            label.1 =
          definition51AmbientComposedPartialFlowMap
            truncated.partialDynamics molecules.composedSubsets time target
            label.1
        rw [definition51AmbientComposedPartialFlowMap_apply_mem
          truncated.partialDynamics molecules.composedSubsets time source
          (1 : Fin 2) label.1 (by simpa [molecules] using hsecond)]
        rw [definition51AmbientComposedPartialFlowMap_apply_mem
          truncated.partialDynamics molecules.composedSubsets time target
          (1 : Fin 2) label.1 (by simpa [molecules] using hsecond)]
        exact congrFun (congrArg
          (definition51PartialFlowMap truncated.partialDynamics
            secondMolecule.particleSet time) sourceSecondRestriction)
          ⟨label.1, hsecond⟩
    let ReductionPackage
        (molecule : Definition53OneLayerCMolecule N ell)
        (gamma : RawTrajectory d molecule.data.incidence.lineCount) :=
      PSigma fun reduction : AssociatedTopologicalReduction
          molecule.data epsilon gamma tau ↦
        Definition53ReductionMatchesParticleLines molecule reduction ∧
          (∀ (time : ℝ≥0)
            (particlePair : DistinctParticlePair
              molecule.data.incidence.lineCount),
            time ∈ Set.Icc 0 tau →
            ParticlePairPrecollisionalAt epsilon gamma time particlePair →
            Definition53PrecollisionRepresentedByMolecule
              molecule reduction time particlePair)
    let ExactEdgeInteraction
        (firstGamma : RawTrajectory d firstMolecule.data.incidence.lineCount)
        (secondGamma : RawTrajectory d secondMolecule.data.incidence.lineCount)
        (composedGamma : RawTrajectory d
          (Fintype.card
            (Definition51SubsetLabel molecules.unionParticleSet)))
        (firstReduction : ReductionPackage firstMolecule firstGamma)
        (secondReduction : ReductionPackage secondMolecule secondGamma)
        (absoluteComposedTrajectory : RawTrajectory d
          (Fintype.card
            (Definition51SubsetLabel molecules.unionParticleSet)))
        (absoluteComposedAdmissible :
          AdmissibleTrajectory epsilon absoluteComposedTrajectory) : Prop :=
      let firstPiece :=
        (firstReduction.fst.segmentPieceEquiv
          (molecules.first.data.incidence.maximalOvSegmentOf
            (boundary.joinedPair pair).firstEdge)).1
      let secondPiece :=
        (secondReduction.fst.segmentPieceEquiv
          (molecules.second.data.incidence.maximalOvSegmentOf
            (boundary.joinedPair pair).secondEdge)).1
      let edgePrecollisionAt := fun time : ℝ≥0 ↦
        time ∈ Set.Icc 0 tau ∧
          time ∈ firstPiece.times ∧
          time ∈ secondPiece.times ∧
          ParticlePairPrecollisionalAt epsilon composedGamma time
            (molecules.edgeParticlePair
              (boundary.joinedPair pair).firstEdge
              (boundary.joinedPair pair).secondEdge)
      let governingValue := fun elapsed : ℝ≥0 ↦
        definition43GoverningProperty truncated.reading
          ((truncated.truncationContext molecules.unionParticleSet).toDefinition43TruncationContext)
          (definition53AbsoluteTime ell tau elapsed)
          (admissibleHistoryOfTrajectory absoluteComposedTrajectory
            absoluteComposedAdmissible
            (definition53AbsoluteTime ell tau elapsed))
          (molecules.edgeParticlePair
            (boundary.joinedPair pair).firstEdge
            (boundary.joinedPair pair).secondEdge)
      ¬ ((∀ time : ℝ≥0, ¬ edgePrecollisionAt time) ∨
        ∃ time : ℝ≥0,
          edgePrecollisionAt time ∧ governingValue time = false)
    let InteractionPackage
        (firstGamma : RawTrajectory d firstMolecule.data.incidence.lineCount)
        (secondGamma : RawTrajectory d secondMolecule.data.incidence.lineCount)
        (composedGamma : RawTrajectory d
          (Fintype.card
            (Definition51SubsetLabel molecules.unionParticleSet))) :=
      PSigma fun firstReduction : ReductionPackage firstMolecule firstGamma ↦
        PSigma fun secondReduction :
            ReductionPackage secondMolecule secondGamma ↦
          PSigma fun absoluteComposedTrajectory : RawTrajectory d
              (Fintype.card
                (Definition51SubsetLabel molecules.unionParticleSet)) ↦
            PSigma fun absoluteComposedAdmissible :
                AdmissibleTrajectory epsilon absoluteComposedTrajectory ↦
              ((∀ elapsed : ℝ≥0, elapsed ∈ Set.Icc 0 tau →
                  absoluteComposedTrajectory
                      (definition53AbsoluteTime ell tau elapsed) =
                    composedGamma elapsed) ∧
                ExactEdgeInteraction firstGamma secondGamma composedGamma
                  firstReduction secondReduction absoluteComposedTrajectory
                    absoluteComposedAdmissible)
    let sourceFirstPackage : ReductionPackage firstMolecule
        (definition53MoleculePartialTrajectory
          truncated firstMolecule source) :=
      ⟨witness.context.firstReduction.reduction,
        witness.context.firstReduction.particleLines,
        witness.context.firstReduction.noUnexpectedPrecollisions⟩
    let sourceSecondPackage : ReductionPackage secondMolecule
        (definition53MoleculePartialTrajectory
          truncated secondMolecule source) :=
      ⟨witness.context.secondReduction.reduction,
        witness.context.secondReduction.particleLines,
        witness.context.secondReduction.noUnexpectedPrecollisions⟩
    have sourceAgreement : ∀ elapsed : ℝ≥0,
        elapsed ∈ Set.Icc 0 tau →
        witness.context.absoluteComposedTrajectory
            (definition53AbsoluteTime ell tau elapsed) =
          definition53ComposedUnionTrajectory
            truncated molecules source elapsed := by
      intro elapsed helapsed
      simpa [molecules, firstMolecule, secondMolecule] using
        witness.context.agreesWithElapsedComposition elapsed helapsed
    have sourceExactInteraction :
        ExactEdgeInteraction
          (definition53MoleculePartialTrajectory
            truncated firstMolecule source)
          (definition53MoleculePartialTrajectory
            truncated secondMolecule source)
          (definition53ComposedUnionTrajectory truncated molecules source)
          sourceFirstPackage sourceSecondPackage
          witness.context.absoluteComposedTrajectory
          witness.context.absoluteComposedAdmissible := by
      change Definition53EdgeInteraction
        witness.context.toDefinition53InteractionContext
        (boundary.joinedPair pair).firstEdge
        (boundary.joinedPair pair).secondEdge
      exact witness.interaction
    let sourcePackage : InteractionPackage
        (definition53MoleculePartialTrajectory
          truncated firstMolecule source)
        (definition53MoleculePartialTrajectory
          truncated secondMolecule source)
        (definition53ComposedUnionTrajectory truncated molecules source) :=
      ⟨sourceFirstPackage, sourceSecondPackage,
        witness.context.absoluteComposedTrajectory,
        witness.context.absoluteComposedAdmissible,
        sourceAgreement, sourceExactInteraction⟩
    let firstTransportedPackage : InteractionPackage
        (definition53MoleculePartialTrajectory
          truncated firstMolecule target)
        (definition53MoleculePartialTrajectory
          truncated secondMolecule source)
        (definition53ComposedUnionTrajectory truncated molecules source) :=
      sourceFirstTrajectory ▸ sourcePackage
    let secondTransportedPackage : InteractionPackage
        (definition53MoleculePartialTrajectory
          truncated firstMolecule target)
        (definition53MoleculePartialTrajectory
          truncated secondMolecule target)
        (definition53ComposedUnionTrajectory truncated molecules source) :=
      sourceSecondTrajectory ▸ firstTransportedPackage
    let targetPackage : InteractionPackage
        (definition53MoleculePartialTrajectory
          truncated firstMolecule target)
        (definition53MoleculePartialTrajectory
          truncated secondMolecule target)
        (definition53ComposedUnionTrajectory truncated molecules target) :=
      composedTrajectory ▸ secondTransportedPackage
    let targetFirstPackage := targetPackage.fst
    let targetSecondPackage := targetPackage.snd.fst
    let targetAbsoluteTrajectory := targetPackage.snd.snd.fst
    let targetAbsoluteAdmissible := targetPackage.snd.snd.snd.fst
    let targetFirstReduction :
        Definition53MoleculeReductionWitness truncated firstMolecule target := {
      reduction := targetFirstPackage.fst
      particleLines := targetFirstPackage.snd.1
      noUnexpectedPrecollisions := targetFirstPackage.snd.2 }
    let targetSecondReduction :
        Definition53MoleculeReductionWitness truncated secondMolecule target := {
      reduction := targetSecondPackage.fst
      particleLines := targetSecondPackage.snd.1
      noUnexpectedPrecollisions := targetSecondPackage.snd.2 }
    let targetContext : Definition57FixedInteractionContext truncated
        firstMolecule secondMolecule target := {
      particleSets_disjoint := witness.context.particleSets_disjoint
      firstReduction := targetFirstReduction
      secondReduction := targetSecondReduction
      absoluteComposedTrajectory := targetAbsoluteTrajectory
      absoluteComposedAdmissible := targetAbsoluteAdmissible
      agreesWithElapsedComposition := by
        intro elapsed helapsed
        exact targetPackage.snd.snd.snd.snd.1 elapsed helapsed }
    refine ⟨{
      context := targetContext
      interaction := ?_ }⟩
    have targetInteraction := targetPackage.snd.snd.snd.snd.2
    change Definition53EdgeInteraction
      targetContext.toDefinition53InteractionContext
      (boundary.joinedPair pair).firstEdge
      (boundary.joinedPair pair).secondEdge at targetInteraction
    exact targetInteraction
  constructor
  · exact transfer first second hrestriction
  · exact transfer second first hrestriction.symm

/-- Each real-valued joined-pair interaction indicator is a function only of
the exact ambient particle support. -/
theorem definition57ExactJoinedPairInteractionIndicator_dependsOnly_ambient
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    Definition51FunctionDependsOnlyOn boundary.ambient.particleSet
      (fun z0 ↦ definition57ExactJoinedPairInteractionIndicator
        truncated M boundary z0 pair) := by
  classical
  intro first second hrestriction
  unfold definition57ExactJoinedPairInteractionIndicator
  exact if_congr
    (definition57ExactJoinedPairInteractionEvent_dependsOnly_ambient
      truncated M boundary pair first second hrestriction) rfl rfl

end

end Boltzmann.HardSphere
