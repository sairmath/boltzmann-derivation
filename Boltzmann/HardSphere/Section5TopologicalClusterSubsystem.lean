module

public import Boltzmann.HardSphere.Section5TopologicalClusterAdmissibility
public import Boltzmann.HardSphere.Section5ActualSubsystemCollision
public import Boltzmann.HardSphere.Section4ActualTruncationGateAgreement

/-!
# The literal original cluster is an isolated actual T subsystem

The actual product is read at every particle of its original cluster.
A collision touching that block cannot have its partner outside: the
cluster's own genuine reduction supplies a local binary collision, and
ambient collision uniqueness identifies its two participating particles.
The native T certificate is selected on ONE full-input conull set, and the
proved subsystem gate theorem then consumes ambient finite acceptance.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

/-- The original cluster-line inclusion in the product particle chart. -/
def clusterParticleEmbedding (cluster : Definition57ExactCluster M.molecule) :
    Fin (boundary.clusters.molecule cluster).data.incidence.lineCount ↪
      Fin M.molecule.data.incidence.lineCount where
  toFun particle := Identity.equivFin
    ((boundary.clusters.realizes cluster).lineEquiv (Identity.equivFin.symm particle)).1
  inj' := by
    intro first second equal
    apply Identity.equivFin.symm.injective
    apply (boundary.clusters.realizes cluster).lineEquiv.injective
    apply Subtype.ext
    exact Identity.equivFin.injective equal

private theorem clusterRead {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (initial : Definition51FullConfiguration d N)
    (cluster : Definition57ExactCluster M.molecule) (time : ℝ≥0)
    (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
    physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial time
      (clusterParticleEmbedding M boundary cluster particle) =
      moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster)
        initial time particle := by
  simpa only [clusterParticleEmbedding, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply] using
    physicalClusterProductTrajectory_cluster M boundary hd positive Lambda Gamma initial time
      cluster (Identity.equivFin.symm particle)

/-- Every actual product collision meeting an original cluster remains
inside that cluster. Only its body reduction is used; arbitrary physical
precollisions are not asserted to collide. -/
theorem collision_partner_mem_cluster {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) {Lambda Gamma : ℕ} {tau : ℝ≥0}
    {initial : Definition51FullConfiguration d N}
    (cluster : Definition57ExactCluster M.molecule)
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau
      (boundary.clusters.molecule cluster) initial)
    {time : ℝ≥0} (bounded : time ≤ tau)
    (first : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount)
    (other : Fin M.molecule.data.incidence.lineCount) (normal : Velocity d)
    (collision : CollisionAtPair epsilon
      (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) time
      (clusterParticleEmbedding M boundary cluster first) other normal) :
    other ∈ Set.range (clusterParticleEmbedding M boundary cluster) := by
  let embedding := clusterParticleEmbedding M boundary cluster
  let product := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial
  let localTrajectory := moleculePartialTrajectory hd positive Lambda Gamma
    (boundary.clusters.molecule cluster) initial
  have velocityRead (particle) : trajectoryVelocity product (embedding particle) =
      trajectoryVelocity localTrajectory particle := by
    funext query
    exact congrArg Boltzmann.velocity (clusterRead M boundary hd positive Lambda Gamma initial cluster query particle)
  have jump : VelocityDiscontinuousAt localTrajectory first time := by
    have firstJump : VelocityDiscontinuousAt product (embedding first) time := collision.discontinuities.first
    simpa only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead] using firstJump
  have localAdmissible : AdmissibleTrajectoryOn epsilon localTrajectory (Set.Icc 0 tau) := by
    simpa only [associatedReductionTimeWindow,
      (boundary.clusters.molecule cluster).associatedTransportTime_eq] using witness.reduction.trajectoryAdmissible
  obtain ⟨a, b, localNormal, localCollision⟩ := localAdmissible.collisionLaw ⟨zero_le, bounded⟩ ⟨first, jump⟩
  have partner (second : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount)
      (different : second ≠ first) (localJump : VelocityDiscontinuousAt localTrajectory second time) :
      other ∈ Set.range embedding := by
    have ambientJump : VelocityDiscontinuousAt product (embedding second) time := by
      simpa only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead] using localJump
    rcases (collision.discontinuities.only (embedding second)).mp ambientJump with same | same
    · exact (different (embedding.injective same)).elim
    · exact ⟨second, same⟩
  rcases (localCollision.discontinuities.only first).mp jump with same | same
  · exact partner b (by simpa only [same] using localCollision.discontinuities.distinct.symm)
      localCollision.discontinuities.second
  · exact partner a (by simpa only [same] using localCollision.discontinuities.distinct)
      localCollision.discontinuities.first

/-- ONE original full-input AE set supplies the actual native T block for
all original cluster choices. For any certified ambient path agreeing with
the SAME physical product on the original longer closed window, its finite
gate on a same-cluster pair forces its actual collision. The ambient path
need not itself be the full-particle truncated evolution. -/
theorem ae_product_collision_of_sameCluster_finiteGate
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (cluster : Definition57ExactCluster M.molecule),
        ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial →
        ∀ (K : ℕ) (Pro : ModifiedGoverningProperty d K epsilon) (sourceInitial : Configuration d K)
          (source : ModifiedDynamicsCertificate epsilon Pro sourceInitial)
          (particles : Fin M.molecule.data.incidence.lineCount ≃ Fin K),
          (∀ time ≤ tau, ∀ particle, source.trajectory time (particles particle) =
            physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial time particle) →
          ∀ (query : ℝ≥0), query < tau →
            ∀ (regular : RegularTrajectoryOn epsilon source.trajectory query)
              (first second : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount)
              (different : first ≠ second),
              let embedding := (clusterParticleEmbedding M boundary cluster).trans particles.toEmbedding
              regular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma
                (distinctParticlePair (embedding first) (embedding second) (embedding.injective.ne different)) →
              ParticlePairPrecollisionalAt epsilon source.trajectory query
                (distinctParticlePair (embedding first) (embedding second) (embedding.injective.ne different)) →
              ParticlePairCollisionAt epsilon source.trajectory query
                (distinctParticlePair (embedding first) (embedding second) (embedding.injective.ne different)) := by
  filter_upwards [ae_allSubsetInitials_good (N := N) positive] with initial good
  intro cluster witness K Pro sourceInitial source particles same query before regular first second different
  dsimp only
  intro gate precollision
  let C := boundary.clusters.molecule cluster
  let input := definition51SubsetConfigurationEquiv d C.particleSet
    (definition51RestrictConfiguration C.particleSet initial)
  let realization := alexanderTruncatedHistoryRegularRealization
    (N := Fintype.card (Definition51SubsetLabel C.particleSet)) hd positive Lambda Gamma
  let localSource := realization.certificate input (good.2 C.particleSet)
  have chosen : localSource.trajectory = subsetRawTrajectory hd positive Lambda Gamma C.particleSet
      (definition51RestrictConfiguration C.particleSet initial) := by
    unfold subsetRawTrajectory subsetRealization
    rw [section4Causal_trajectory_eq_alexanderTruncated]
    exact (realization.extendTrajectory_eq_certificate (fun point _ => point) (good.2 C.particleSet)).symm
  let embedding := C.lineToSubsetIndexEquiv.symm.toEmbedding.trans
    ((clusterParticleEmbedding M boundary cluster).trans particles.toEmbedding)
  have read (time : ℝ≥0) (bounded : time ≤ tau) (particle) :
      source.trajectory time (embedding particle) = localSource.trajectory time particle := by
    change source.trajectory time (particles
      (clusterParticleEmbedding M boundary cluster (C.lineToSubsetIndexEquiv.symm particle))) = _
    rw [same time bounded, clusterRead, chosen]
    change subsetRawTrajectory hd positive Lambda Gamma C.particleSet _ time
      (C.lineToSubsetIndexEquiv (C.lineToSubsetIndexEquiv.symm particle)) = _
    rw [Equiv.apply_symm_apply]
  have isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (particle) (other : Fin K) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time (embedding particle) other normal →
          other ∈ Set.range embedding := by
    intro time bounded particle other normal collision
    let pulled : RawTrajectory d M.molecule.data.incidence.lineCount := fun t i => source.trajectory t (particles i)
    have conjugacy : TrajectoryConjugate pulled source.trajectory particles := fun _ _ => rfl
    have pulledCollision := (conjugacy.collisionAtPair_iff epsilon time
      (clusterParticleEmbedding M boundary cluster (C.lineToSubsetIndexEquiv.symm particle))
      (particles.symm other) normal).mpr (by
        simpa only [embedding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using collision)
    have prefixes : TrajectoryPrefixEquivalent tau pulled
        (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) := by
      apply trajectoryPrefixEquivalent_iff.mpr
      intro time upper
      funext particle
      exact same time upper particle
    have productCollision := (prefixes.collisionAtPair_iff_of_lt (bounded.2.trans_lt before)
      epsilon _ _ normal).mp pulledCollision
    obtain ⟨partner, partnerEq⟩ := collision_partner_mem_cluster M boundary hd positive cluster witness
      (bounded.2.trans before.le) _ _ normal productCollision
    refine ⟨C.lineToSubsetIndexEquiv partner, ?_⟩
    change particles (clusterParticleEmbedding M boundary cluster
      (C.lineToSubsetIndexEquiv.symm (C.lineToSubsetIndexEquiv partner))) = other
    rw [Equiv.symm_apply_apply, partnerEq, Equiv.apply_symm_apply]
  have result := collision_of_actualSubsystem_finiteGate source localSource embedding before read
    regular (localSource.regularTrajectoryOn_of_notMem_exceptional (good.2 C.particleSet) query) isolated
    (C.lineToSubsetIndexEquiv first) (C.lineToSubsetIndexEquiv second)
    (C.lineToSubsetIndexEquiv.injective.ne different)
  simp only [embedding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply] at result
  exact result gate precollision

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
