module

public import Boltzmann.HardSphere.ExactPenroseEquation510
public import Boltzmann.HardSphere.ExactPenroseEquation510PaperOrderFactorBoundary

/-!
# The actual cluster-product trajectory for the paper source

The reconstructed clusters partition the original physical particle lines.
Their actual particle subsets are proved pairwise disjoint and fed directly
to Definition 5.1's existing product of partial flows. Reading that product
in the original molecule coordinates retains each literal physical label.

This is the raw trajectory needed by the cluster-product side of (5.25).
It supplies neither a total dynamics certificate nor a mixed reduction.
In particular it is not replaced by the full truncated dynamics on the
union of the clusters.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

private theorem cluster_owner_unique
    (first second : Definition57ExactCluster M.molecule)
    (label : Definition46ParticleLabel N)
    (inFirst : label ∈ (boundary.clusters.molecule first).particleSet)
    (inSecond : label ∈ (boundary.clusters.molecule second).particleSet) : first = second := by
  obtain ⟨firstLine, firstLabel⟩ :=
    (boundary.clusters.molecule first).lineLabelEquiv.surjective ⟨label, inFirst⟩
  obtain ⟨secondLine, secondLabel⟩ :=
    (boundary.clusters.molecule second).lineLabelEquiv.surjective ⟨label, inSecond⟩
  have firstName := (boundary.clusters.realizes first).label_eq firstLine
  have secondName := (boundary.clusters.realizes second).label_eq secondLine
  have firstValue := congrArg (fun value => value.1.1) firstLabel
  have secondValue := congrArg (fun value => value.1.1) secondLabel
  have sameLine := M.molecule.labels.injective
    (firstName.symm.trans (firstValue.trans (secondValue.symm.trans secondName)))
  exact ((boundary.clusters.realizes first).lineEquiv firstLine).2.symm.trans
    ((congrArg (definition57ExactClusterOfLine M.molecule) sameLine).trans
      ((boundary.clusters.realizes second).lineEquiv secondLine).2)

/-- The actual reconstructed physical subsets, proved disjoint from their
original line owners. Enumeration is only the existing finite product's
index; no particle coordinate is discarded or relabeled by cardinality. -/
def definition57PhysicalClusterSubsets :
    Definition51DisjointParticleSubsets N (Fintype.card (Definition57ExactCluster M.molecule)) where
  subset index := (boundary.clusters.molecule ((Fintype.equivFin _).symm index)).particleSet
  pairwise_disjoint first second different := by
    apply Finset.disjoint_left.mpr
    intro label inFirst inSecond
    exact different ((Fintype.equivFin _).symm.injective
      (cluster_owner_unique M boundary _ _ label inFirst inSecond))

/-- The literal product of the reconstructed clusters' ACTUAL partial
flows, read on the original molecule's particle lines. No governing-rule
or reduction witness is inserted into the definition. -/
def definition57PhysicalClusterProductTrajectory
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (initial : Definition51FullConfiguration d N) : RawTrajectory d M.molecule.data.incidence.lineCount :=
  fun time particle => definition51AmbientComposedPartialFlowMap truncated.partialDynamics
    (definition57PhysicalClusterSubsets M boundary) time initial
    (boundary.ambient.lineLabelEquiv (Identity.equivFin.symm particle)).1

private theorem cluster_physical_label
    (cluster : Definition57ExactCluster M.molecule)
    (line : (boundary.clusters.molecule cluster).data.incidence.Line) :
    (boundary.ambient.lineLabelEquiv ((boundary.clusters.realizes cluster).lineEquiv line).1).1 =
      (boundary.clusters.molecule cluster).particleLabel line := by
  apply Subtype.ext
  exact (boundary.ambient.label_eq _).trans ((boundary.clusters.realizes cluster).label_eq line).symm

/-- Every original reconstructed cluster is read back at ALL times from
the same actual product trajectory, with its actual source line embedding. -/
theorem definition57PhysicalClusterProductTrajectory_cluster
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0)
    (cluster : Definition57ExactCluster M.molecule)
    (line : (boundary.clusters.molecule cluster).data.incidence.Line) :
    definition57PhysicalClusterProductTrajectory M boundary truncated initial time
        (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv line).1) =
      definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster)
        initial time (Identity.equivFin line) := by
  obtain ⟨index, rfl⟩ := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm.surjective cluster
  let cluster := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm index
  unfold definition57PhysicalClusterProductTrajectory
  rw [Equiv.symm_apply_apply, cluster_physical_label]
  have member : (boundary.clusters.molecule cluster).particleLabel line ∈
      (definition57PhysicalClusterSubsets M boundary).subset index :=
    (boundary.clusters.molecule cluster).particleLabel_mem line
  rw [definition51AmbientComposedPartialFlowMap_apply_mem _ _ _ _ index _ member]
  change _ = (definition51PartialDynamicsCertificate truncated.partialDynamics
    (boundary.clusters.molecule cluster).particleSet
    (definition51RestrictConfiguration (boundary.clusters.molecule cluster).particleSet initial)).trajectory
    time ((Fintype.equivFin _) ((boundary.clusters.molecule cluster).lineLabelEquiv
      (Identity.equivFin.symm (Identity.equivFin line))))
  rw [Equiv.symm_apply_apply]
  rfl

/-- The product starts at the original physical input on EVERY source
line, including empty lines. This uses the actual ambient labeling. -/
theorem definition57PhysicalClusterProductTrajectory_zero
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (initial : Definition51FullConfiguration d N)
    (line : M.molecule.data.incidence.Line) :
    definition57PhysicalClusterProductTrajectory M boundary truncated initial 0
        (Identity.equivFin line) = initial (boundary.ambient.lineLabelEquiv line).1 := by
  unfold definition57PhysicalClusterProductTrajectory
  rw [definition51AmbientComposedPartialFlowMap_zero, Equiv.symm_apply_apply]

private theorem product_on_cluster
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0)
    (cluster : Definition57ExactCluster M.molecule) (label : Definition46ParticleLabel N)
    (member : label ∈ (boundary.clusters.molecule cluster).particleSet) :
    definition51AmbientComposedPartialFlowMap truncated.partialDynamics
        (definition57PhysicalClusterSubsets M boundary) time initial label =
      definition51PartialFlowMap truncated.partialDynamics (boundary.clusters.molecule cluster).particleSet time
        (definition51RestrictConfiguration (boundary.clusters.molecule cluster).particleSet initial)
        ⟨label, member⟩ := by
  obtain ⟨index, rfl⟩ := (Fintype.equivFin (Definition57ExactCluster M.molecule)).symm.surjective cluster
  exact definition51AmbientComposedPartialFlowMap_apply_mem _ _ _ _ index _ member

/-- The SAME global cluster product restricts exactly to the existing
pair-composed trajectory of EVERY actual interaction context, at all
times. Its genuine union-particle enumeration and physical labels are
retained; no agreement of pair and union dynamics is assumed. -/
theorem definition57PhysicalClusterProduct_pair_trajectory
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (initial : Definition51FullConfiguration d N)
    (first second : Definition57ExactCluster M.molecule)
    (context : Definition57FixedInteractionContext truncated
      (boundary.clusters.molecule first) (boundary.clusters.molecule second) initial) :
    (fun time => definition51SubsetConfigurationEquiv d context.toDefinition53InteractionContext.molecules.unionParticleSet
      (definition51RestrictConfiguration context.toDefinition53InteractionContext.molecules.unionParticleSet
        (definition51AmbientComposedPartialFlowMap truncated.partialDynamics
          (definition57PhysicalClusterSubsets M boundary) time initial))) =
      definition53ComposedUnionTrajectory truncated context.toDefinition53InteractionContext.molecules initial := by
  funext time
  apply congrArg (definition51SubsetConfigurationEquiv d context.toDefinition53InteractionContext.molecules.unionParticleSet)
  funext label
  change definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      (definition57PhysicalClusterSubsets M boundary) time initial label.1 =
    definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      context.toDefinition53InteractionContext.molecules.composedSubsets time initial label.1
  have member : label.1 ∈ (boundary.clusters.molecule first).particleSet ∪
      (boundary.clusters.molecule second).particleSet := label.2
  rcases Finset.mem_union.mp member with inFirst | inSecond
  · exact (product_on_cluster M boundary truncated initial time first label.1 inFirst).trans
      (definition51AmbientComposedPartialFlowMap_apply_mem truncated.partialDynamics
        context.toDefinition53InteractionContext.molecules.composedSubsets time initial 0 label.1 inFirst).symm
  · exact (product_on_cluster M boundary truncated initial time second label.1 inSecond).trans
      (definition51AmbientComposedPartialFlowMap_apply_mem truncated.partialDynamics
        context.toDefinition53InteractionContext.molecules.composedSubsets time initial 1 label.1 inSecond).symm

/-- Every actual paper O-time is a pre-collision of the SAME global
cluster product after projection to its original physical union pair.
The original displayed edge pieces and BOTH piece-time memberships are
retained. No new O-time or interaction context is selected. -/
theorem definition57PhysicalClusterProduct_paper_overlap
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule}
    {initial : Definition51FullConfiguration d N}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : Definition57ExactPaperOverlapTimeRealization truncated M boundary initial indexing)
    (atom : Definition57LayerOAtom M) :
    let context := (times.interaction atom).context.toDefinition53InteractionContext
    let firstEdge := (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
    let secondEdge := (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
    times.overlapTime atom ∈ Set.Icc 0 tau ∧
      times.overlapTime atom ∈ (context.firstEdgePiece firstEdge).times ∧
      times.overlapTime atom ∈ (context.secondEdgePiece secondEdge).times ∧
      ParticlePairPrecollisionalAt epsilon
        (fun time => definition51SubsetConfigurationEquiv d context.molecules.unionParticleSet
          (definition51RestrictConfiguration context.molecules.unionParticleSet
            (definition51AmbientComposedPartialFlowMap truncated.partialDynamics
              (definition57PhysicalClusterSubsets M boundary) time initial)))
        (times.overlapTime atom) (context.molecules.edgeParticlePair firstEdge secondEdge) := by
  dsimp only
  rw [definition57PhysicalClusterProduct_pair_trajectory M boundary truncated initial _ _
    (times.interaction atom).context]
  exact times.actualPrecollision atom

end
end Boltzmann.HardSphere
