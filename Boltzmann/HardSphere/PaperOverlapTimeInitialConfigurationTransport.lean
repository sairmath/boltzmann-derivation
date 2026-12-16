module

public import Boltzmann.HardSphere.FixedPairTimedInitialConfigurationTransport
public import Boltzmann.HardSphere.ExactPenroseEquation510PaperIndicatorBridge
public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairLocality
public import Boltzmann.HardSphere.PartialDynamicsLocalizedOperators

/-!
# Paper overlap times under changes outside the original particle set

An actual paper overlap-time realization transports between full initial
configurations whose restrictions to the ORIGINAL ambient particle set
agree. Each actual joined-pair witness is transported together with its
pre-collision at the SAME selected time; the original overlap-time function
is retained literally.

The complete realization-relative PAPER multiplier is consequently equal
at the two configurations. The cluster and joined-pair factors use their
proved physical support locality, while the order predicate uses the
unchanged time function. No independence of arbitrary time selections is
assumed, and no pointwise covariance of the opaque choice in the total
paper multiplier is claimed. The separate certified full-reduction order
factor and its trajectory are not used or identified with the paper factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    {source target : Definition51FullConfiguration d N}

namespace Definition57ExactPaperOverlapTimeRealization

/-- Transport the genuine interaction and SAME-time pre-collision for each
original O-atom. Only coordinates outside the original particle set change;
the overlap-time function itself is not selected again. -/
def transportInitialRestriction
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary source indexing)
    (hrestriction :
      definition51RestrictConfiguration boundary.ambient.particleSet source =
        definition51RestrictConfiguration boundary.ambient.particleSet target) :
    Definition57ExactPaperOverlapTimeRealization
      truncated M boundary target indexing := by
  have transported : ∀ atom : Definition57LayerOAtom M,
      ∃ witness : Definition57ExactJoinedPairInteractionWitness
          truncated M boundary target (indexing.joinedPair atom),
        Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
          (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
          (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
          (times.overlapTime atom) := by
    intro atom
    exact (definition57ExactJoinedPairInteractionPrecollision_iff_of_restrict_eq
      truncated M boundary source target hrestriction
      (indexing.joinedPair atom) (times.overlapTime atom)).mp
        ⟨times.interaction atom, times.actualPrecollision atom⟩
  exact
    { interaction := fun atom => Classical.choose (transported atom)
      overlapTime := times.overlapTime
      actualPrecollision := fun atom => Classical.choose_spec (transported atom) }

/-- The original time function is retained definitionally, including on an
empty original O-atom carrier. -/
@[simp]
theorem transportInitialRestriction_overlapTime
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary source indexing)
    (hrestriction :
      definition51RestrictConfiguration boundary.ambient.particleSet source =
        definition51RestrictConfiguration boundary.ambient.particleSet target) :
    (times.transportInitialRestriction hrestriction).overlapTime = times.overlapTime :=
  rfl

/-- No time-choice independence is needed for the transported order event:
both sides use the identical original O-atom time function. -/
theorem transportInitialRestriction_order_iff
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary source indexing)
    (hrestriction :
      definition51RestrictConfiguration boundary.ambient.particleSet source =
        definition51RestrictConfiguration boundary.ambient.particleSet target) :
    Definition57ExactPaperOverlapOrderEvent
        (times.transportInitialRestriction hrestriction) ↔
      Definition57ExactPaperOverlapOrderEvent times :=
  Iff.rfl

/-- The complete literal PAPER product is unchanged under the actual
same-time transport. The statement concerns these supplied realizations,
not independently selected realizations of the total paper multiplier. -/
theorem transportInitialRestriction_paperIndicatorProduct
    (times : Definition57ExactPaperOverlapTimeRealization
      truncated M boundary source indexing)
    (hrestriction :
      definition51RestrictConfiguration boundary.ambient.particleSet source =
        definition51RestrictConfiguration boundary.ambient.particleSet target) :
    definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary times =
      definition57ExactPaperIndicatorProductAtRealization
        truncated M boundary (times.transportInitialRestriction hrestriction) := by
  have clusterProducts :
      (∏ cluster : Definition57ExactCluster M.molecule,
        definition53TruncatedMoleculeIndicator truncated
          (boundary.clusters.molecule cluster) source) =
      ∏ cluster : Definition57ExactCluster M.molecule,
        definition53TruncatedMoleculeIndicator truncated
          (boundary.clusters.molecule cluster) target := by
    apply Finset.prod_congr rfl
    intro cluster _hcluster
    apply definition53TruncatedMoleculeIndicator_dependsOnly_particleSet
      truncated (boundary.clusters.molecule cluster) source target
    funext label
    exact congrFun hrestriction
      ⟨label.1, definition57ExactEquation510ClusterParticleSet_subset_ambient
        M boundary cluster label.2⟩
  have pairProducts :
      (∏ pair : Definition57ExactJoinedClusterEdgePair M,
        definition57ExactJoinedPairInteractionIndicator truncated M boundary source pair) =
      ∏ pair : Definition57ExactJoinedClusterEdgePair M,
        definition57ExactJoinedPairInteractionIndicator truncated M boundary target pair := by
    apply Finset.prod_congr rfl
    intro pair _hpair
    exact definition57ExactJoinedPairInteractionIndicator_dependsOnly_ambient
      truncated M boundary pair source target hrestriction
  unfold definition57ExactPaperIndicatorProductAtRealization
  rw [clusterProducts, pairProducts]
  rfl

end Definition57ExactPaperOverlapTimeRealization

end

end Boltzmann.HardSphere
