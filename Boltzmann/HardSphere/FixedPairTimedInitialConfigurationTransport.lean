module

public import Boltzmann.HardSphere.Definition529ActualComponentJoinedPairTimedEvent
public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairLocality

/-!
# Exact timed interaction transport across equal physical restrictions

Equality on each of the two ORIGINAL molecule particle subsets identifies
their actual partial trajectories and the complete pair-composed trajectory.
The entire reduction/contact/governing-history package is transported along
those three trajectory equalities, with the supplied numeric time unchanged.

One complete target context carries BOTH the original interaction predicate
and pre-collision at that same time. The original two maximal pieces, their
complete carriers, the closed layer window, and the entire truncated-rule
history remain in the transported package. No first-contact condition,
contact uniqueness, oracle restriction law, or union partial-flow identity
is used. The governing rule is evaluated on the SAME pair subset and the
same transported complete history.

The exact joined-pair wrapper obtains both restriction equalities from the
already proved cluster-support inclusion in the ambient physical subset.
This constructs timed witnesses, not equality of arbitrary opaque selected
time realizations or pointwise locality of the total choice-based product.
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

private theorem fixedTimedInteraction_transfer_pairRestrictions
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
    (secondEdge : secondMolecule.data.incidence.Edge) (time : ℝ≥0)
    (timedInteraction :
      Definition53EdgeInteraction sourceContext.toDefinition53InteractionContext
          firstEdge secondEdge ∧
        Definition53EdgePrecollisionAt sourceContext.toDefinition53InteractionContext
          firstEdge secondEdge time) :
    ∃ targetContext : Definition57FixedInteractionContext
      truncated firstMolecule secondMolecule target,
      Definition53EdgeInteraction targetContext.toDefinition53InteractionContext
          firstEdge secondEdge ∧
        Definition53EdgePrecollisionAt targetContext.toDefinition53InteractionContext
          firstEdge secondEdge time := by
  classical
  have firstTrajectory :
      definition53MoleculePartialTrajectory truncated firstMolecule source =
        definition53MoleculePartialTrajectory truncated firstMolecule target := by
    funext elapsed
    unfold definition53MoleculePartialTrajectory
    rw [firstRestriction]
  have secondTrajectory :
      definition53MoleculePartialTrajectory truncated secondMolecule source =
        definition53MoleculePartialTrajectory truncated secondMolecule target := by
    funext elapsed
    unfold definition53MoleculePartialTrajectory
    rw [secondRestriction]
  let molecules := definition57DisjointMoleculePair firstMolecule secondMolecule
    sourceContext.particleSets_disjoint
  have composedTrajectory :
      definition53ComposedUnionTrajectory truncated molecules source =
        definition53ComposedUnionTrajectory truncated molecules target := by
    funext elapsed
    unfold definition53ComposedUnionTrajectory
    apply congrArg (fun restricted =>
      definition51SubsetConfigurationEquiv d molecules.unionParticleSet restricted)
    funext label
    rcases Finset.mem_union.mp label.2 with hfirst | hsecond
    · change definition51AmbientComposedPartialFlowMap
          truncated.partialDynamics molecules.composedSubsets elapsed source label.1 =
        definition51AmbientComposedPartialFlowMap
          truncated.partialDynamics molecules.composedSubsets elapsed target label.1
      rw [definition51AmbientComposedPartialFlowMap_apply_mem
        truncated.partialDynamics molecules.composedSubsets elapsed source
        (0 : Fin 2) label.1 (by simpa [molecules] using hfirst)]
      rw [definition51AmbientComposedPartialFlowMap_apply_mem
        truncated.partialDynamics molecules.composedSubsets elapsed target
        (0 : Fin 2) label.1 (by simpa [molecules] using hfirst)]
      exact congrFun (congrArg
        (definition51PartialFlowMap truncated.partialDynamics
          firstMolecule.particleSet elapsed) firstRestriction) ⟨label.1, hfirst⟩
    · change definition51AmbientComposedPartialFlowMap
          truncated.partialDynamics molecules.composedSubsets elapsed source label.1 =
        definition51AmbientComposedPartialFlowMap
          truncated.partialDynamics molecules.composedSubsets elapsed target label.1
      rw [definition51AmbientComposedPartialFlowMap_apply_mem
        truncated.partialDynamics molecules.composedSubsets elapsed source
        (1 : Fin 2) label.1 (by simpa [molecules] using hsecond)]
      rw [definition51AmbientComposedPartialFlowMap_apply_mem
        truncated.partialDynamics molecules.composedSubsets elapsed target
        (1 : Fin 2) label.1 (by simpa [molecules] using hsecond)]
      exact congrFun (congrArg
        (definition51PartialFlowMap truncated.partialDynamics
          secondMolecule.particleSet elapsed) secondRestriction) ⟨label.1, hsecond⟩
  let ReductionPackage
      (molecule : Definition53OneLayerCMolecule N ell)
      (gamma : RawTrajectory d molecule.data.incidence.lineCount) :=
    PSigma fun reduction : AssociatedTopologicalReduction
        molecule.data epsilon gamma tau =>
      Definition53ReductionMatchesParticleLines molecule reduction ∧
        (∀ (elapsed : ℝ≥0)
          (particlePair : DistinctParticlePair molecule.data.incidence.lineCount),
          elapsed ∈ Set.Icc 0 tau →
          ParticlePairPrecollisionalAt epsilon gamma elapsed particlePair →
          Definition53PrecollisionRepresentedByMolecule
            molecule reduction elapsed particlePair)
  let ExactTimedEdgeInteraction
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
    let edgePrecollisionAt := fun elapsed : ℝ≥0 =>
      elapsed ∈ Set.Icc 0 tau ∧
        elapsed ∈ firstPiece.times ∧ elapsed ∈ secondPiece.times ∧
        ParticlePairPrecollisionalAt epsilon composedGamma elapsed
          (molecules.edgeParticlePair firstEdge secondEdge)
    let governingValue := fun elapsed : ℝ≥0 =>
      definition43GoverningProperty truncated.reading
        (truncated.truncationContext molecules.unionParticleSet).toDefinition43TruncationContext
        elapsed
        (admissibleHistoryOfTrajectory composedGamma composedAdmissible elapsed)
        (molecules.edgeParticlePair firstEdge secondEdge)
    (¬ ((∀ elapsed : ℝ≥0, ¬ edgePrecollisionAt elapsed) ∨
      ∃ elapsed : ℝ≥0, edgePrecollisionAt elapsed ∧ governingValue elapsed = false)) ∧
      edgePrecollisionAt time
  let InteractionPackage
      (firstGamma : RawTrajectory d firstMolecule.data.incidence.lineCount)
      (secondGamma : RawTrajectory d secondMolecule.data.incidence.lineCount)
      (composedGamma : RawTrajectory d
        (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet))) :=
    PSigma fun firstReduction : ReductionPackage firstMolecule firstGamma =>
      PSigma fun secondReduction : ReductionPackage secondMolecule secondGamma =>
        PSigma fun composedAdmissible : AdmissibleTrajectory epsilon composedGamma =>
          ExactTimedEdgeInteraction firstGamma secondGamma composedGamma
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
  have sourceExactInteraction : ExactTimedEdgeInteraction
      (definition53MoleculePartialTrajectory truncated firstMolecule source)
      (definition53MoleculePartialTrajectory truncated secondMolecule source)
      (definition53ComposedUnionTrajectory truncated molecules source)
      sourceFirstPackage sourceSecondPackage sourceComposedAdmissible := by
    change Definition53EdgeInteraction sourceContext.toDefinition53InteractionContext
        firstEdge secondEdge ∧
      Definition53EdgePrecollisionAt sourceContext.toDefinition53InteractionContext
        firstEdge secondEdge time
    exact timedInteraction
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
  change Definition53EdgeInteraction targetContext.toDefinition53InteractionContext
      firstEdge secondEdge ∧
    Definition53EdgePrecollisionAt targetContext.toDefinition53InteractionContext
      firstEdge secondEdge time at targetInteraction
  exact targetInteraction

/-- Equal restrictions to the SAME two physical particle subsets preserve
existence of ONE actual context carrying interaction and pre-collision at
the SAME supplied time. Both directions construct complete contexts. -/
theorem definition53_exists_timedEdgeInteraction_iff_of_pairRestrictions_eq
    (source target : Definition51FullConfiguration d N)
    (firstRestriction :
      definition51RestrictConfiguration firstMolecule.particleSet source =
        definition51RestrictConfiguration firstMolecule.particleSet target)
    (secondRestriction :
      definition51RestrictConfiguration secondMolecule.particleSet source =
        definition51RestrictConfiguration secondMolecule.particleSet target)
    (firstEdge : firstMolecule.data.incidence.Edge)
    (secondEdge : secondMolecule.data.incidence.Edge) (time : ℝ≥0) :
    (∃ context : Definition57FixedInteractionContext
      truncated firstMolecule secondMolecule source,
      Definition53EdgeInteraction context.toDefinition53InteractionContext firstEdge secondEdge ∧
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
          firstEdge secondEdge time) ↔
    (∃ context : Definition57FixedInteractionContext
      truncated firstMolecule secondMolecule target,
      Definition53EdgeInteraction context.toDefinition53InteractionContext firstEdge secondEdge ∧
        Definition53EdgePrecollisionAt context.toDefinition53InteractionContext
          firstEdge secondEdge time) := by
  constructor
  · rintro ⟨context, timedInteraction⟩
    exact fixedTimedInteraction_transfer_pairRestrictions source target
      firstRestriction secondRestriction context firstEdge secondEdge time timedInteraction
  · rintro ⟨context, timedInteraction⟩
    exact fixedTimedInteraction_transfer_pairRestrictions target source
      firstRestriction.symm secondRestriction.symm context firstEdge secondEdge time timedInteraction

/-- The original exact joined-pair witness and its literal presented-edge
pre-collision time transport across equality on the boundary's physical
support. Only already proved cluster-support inclusions are used. -/
theorem definition57ExactJoinedPairInteractionPrecollision_iff_of_restrict_eq
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (source target : Definition51FullConfiguration d N)
    (hrestriction :
      definition51RestrictConfiguration boundary.ambient.particleSet source =
        definition51RestrictConfiguration boundary.ambient.particleSet target)
    (pair : Definition57ExactJoinedClusterEdgePair M) (time : ℝ≥0) :
    (∃ witness : Definition57ExactJoinedPairInteractionWitness
      truncated M boundary source pair,
      Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
        (boundary.joinedPair pair).firstEdge (boundary.joinedPair pair).secondEdge time) ↔
    (∃ witness : Definition57ExactJoinedPairInteractionWitness
      truncated M boundary target pair,
      Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
        (boundary.joinedPair pair).firstEdge (boundary.joinedPair pair).secondEdge time) := by
  have firstRestriction : definition51RestrictConfiguration
      (boundary.clusters.molecule (boundary.joinedPair pair).first.1).particleSet source =
    definition51RestrictConfiguration
      (boundary.clusters.molecule (boundary.joinedPair pair).first.1).particleSet target := by
    funext label
    exact congrFun hrestriction ⟨label.1,
      definition57ExactEquation510ClusterParticleSet_subset_ambient
        M boundary (boundary.joinedPair pair).first.1 label.2⟩
  have secondRestriction : definition51RestrictConfiguration
      (boundary.clusters.molecule (boundary.joinedPair pair).second.1).particleSet source =
    definition51RestrictConfiguration
      (boundary.clusters.molecule (boundary.joinedPair pair).second.1).particleSet target := by
    funext label
    exact congrFun hrestriction ⟨label.1,
      definition57ExactEquation510ClusterParticleSet_subset_ambient
        M boundary (boundary.joinedPair pair).second.1 label.2⟩
  exact (definition57ExactJoinedPairInteractionPrecollision_iff_exists_context
    truncated M boundary source pair time).trans
      ((definition53_exists_timedEdgeInteraction_iff_of_pairRestrictions_eq
        source target firstRestriction secondRestriction
        (boundary.joinedPair pair).firstEdge (boundary.joinedPair pair).secondEdge time).trans
        (definition57ExactJoinedPairInteractionPrecollision_iff_exists_context
          truncated M boundary target pair time).symm)

end

end Boltzmann.HardSphere
