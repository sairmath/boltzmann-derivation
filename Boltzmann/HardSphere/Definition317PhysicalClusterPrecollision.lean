module

public import Boltzmann.HardSphere.Section5PhysicalClusterProductAdmissible
public import Boltzmann.HardSphere.Section5CanonicalPaperSupportReduction
public import Boltzmann.HardSphere.Definition317ActualGeometricDynamics
public import Boltzmann.Molecule.AllODeletionRetainedCAtomCoordinates

/-!
# Original Footnote-7 precollisions in the actual cluster product

The source is the EXISTING Definition-5.3 witness supplied by each cluster
factor in the paper indicator. Its no-unexpected-precollision clause is
used explicitly. No such clause is inferred for an arbitrary truncated
trajectory. The all-time physical line chart then transfers the actual
cluster collision to the same original product. Global admissibility is
provided by the already-proved ONE physical-input AE theorem.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Footnote 7 supplies an actual collision for every precollision of the
SAME cluster trajectory on its original closed window. -/
theorem Definition53MoleculeReductionWitness.collision_of_precollision
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule}
    {M : Definition53OneLayerCMolecule N ell} {initial : Definition51FullConfiguration d N}
    (witness : Definition53MoleculeReductionWitness truncated M initial)
    (query : ℝ≥0) (bounded : query ≤ tau)
    (pair : DistinctParticlePair M.data.incidence.lineCount)
    (precollision : ParticlePairPrecollisionalAt epsilon
      (definition53MoleculePartialTrajectory truncated M initial) query pair) :
    ParticlePairCollisionAt epsilon
      (definition53MoleculePartialTrajectory truncated M initial) query pair := by
  obtain ⟨atom, first, second, firstIncidence, secondIncidence, clock, pairEq⟩ :=
    witness.noUnexpectedPrecollisions query pair ⟨zero_le, bounded⟩ precollision
  have firstTouch := (witness.reduction.collision_incidence atom first .bottom firstIncidence).2
  have secondTouch := (witness.reduction.collision_incidence atom second .bottom secondIncidence).2
  rw [← witness.reduction.events.collision_time atom, clock] at firstTouch secondTouch
  obtain ⟨firstPartner, normal, firstCollision⟩ := firstTouch
  obtain ⟨secondPartner, secondNormal, secondCollision⟩ := secondTouch
  have different : (witness.reduction.segmentPieceEquiv first).1.particle ≠
      (witness.reduction.segmentPieceEquiv second).1.particle := by
    intro same
    apply pair.2
    rw [pairEq, same]
    exact Sym2.mk_isDiag_iff.mpr rfl
  rcases firstCollision.eq_or_swap secondCollision with same | swapped
  · exact False.elim (different same.1)
  · refine ⟨_, _, normal, pairEq, ?_⟩
    simpa only [swapped.2] using firstCollision

private theorem lift_pair_collision
    {d n m : ℕ} {epsilon : ℝ} {localTrajectory : RawTrajectory d n}
    {product : RawTrajectory d m} (embedding : Fin n → Fin m)
    (injective : Function.Injective embedding)
    (read : ∀ time particle, product time (embedding particle) = localTrajectory time particle)
    {horizon query : ℝ≥0}
    (admissible : AdmissibleTrajectoryOn epsilon product (Set.Icc 0 horizon))
    (bounded : query ≤ horizon) {first second : Fin n} {normal : Velocity d}
    (collision : CollisionAtPair epsilon localTrajectory query first second normal) :
    ∃ omega : Velocity d, CollisionAtPair epsilon product query
      (embedding first) (embedding second) omega := by
  have velocityRead (particle : Fin n) :
      trajectoryVelocity product (embedding particle) = trajectoryVelocity localTrajectory particle := by
    funext time
    exact congrArg Boltzmann.velocity (read time particle)
  have firstDisc : VelocityDiscontinuousAt product (embedding first) query := by
    simpa only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead] using
      collision.discontinuities.first
  have secondDisc : VelocityDiscontinuousAt product (embedding second) query := by
    simpa only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead] using
      collision.discontinuities.second
  have different := injective.ne collision.discontinuities.distinct
  obtain ⟨actualFirst, actualSecond, omega, actual⟩ :=
    admissible.collisionLaw ⟨zero_le, bounded⟩ ⟨embedding first, firstDisc⟩
  rcases (actual.discontinuities.only (embedding first)).mp firstDisc with firstEq | firstEq <;>
    rcases (actual.discontinuities.only (embedding second)).mp secondDisc with secondEq | secondEq
  · exact False.elim (different (firstEq.trans secondEq.symm))
  · exact ⟨omega, by simpa only [firstEq, secondEq] using actual⟩
  · exact ⟨-omega, by simpa only [firstEq, secondEq] using actual.swap⟩
  · exact False.elim (different (firstEq.trans secondEq.symm))

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

/-- ONE original physical-input AE precedes every actual family of source
cluster witnesses and every same-cluster pair. Footnote 7 yields a genuine
product collision whenever that physical pair is precollisional, including
both endpoints of the original one-layer window. -/
theorem ae_definition57PhysicalClusterProduct_collision_of_cluster_precollision
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial,
        ∀ (cluster : Definition57ExactCluster M.molecule)
          (first second : (boundary.clusters.molecule cluster).data.incidence.Line)
          (query : ℝ≥0) (pair : DistinctParticlePair M.molecule.data.incidence.lineCount),
          query ≤ tau →
          pair.1 = Sym2.mk
            (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv first).1)
            (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv second).1) →
          ParticlePairPrecollisionalAt epsilon
            (definition57PhysicalClusterProductTrajectory M boundary truncated initial) query pair →
          ParticlePairCollisionAt epsilon
            (definition57PhysicalClusterProductTrajectory M boundary truncated initial) query pair := by
  filter_upwards [ae_definition57PhysicalClusterProduct_admissible M boundary truncated hd positive]
    with initial productAdmissible
  intro witnesses cluster first second query pair bounded pairEq precollision
  let localTrajectory := definition53MoleculePartialTrajectory truncated
    (boundary.clusters.molecule cluster) initial
  let product := definition57PhysicalClusterProductTrajectory M boundary truncated initial
  let embedding : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount →
      Fin M.molecule.data.incidence.lineCount := fun particle =>
    Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv (Identity.equivFin.symm particle)).1
  have injective : Function.Injective embedding := by
    intro firstParticle secondParticle same
    apply Identity.equivFin.symm.injective
    apply (boundary.clusters.realizes cluster).lineEquiv.injective
    apply Subtype.ext
    exact Identity.equivFin.injective same
  have read (time : ℝ≥0) (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
      product time (embedding particle) = localTrajectory time particle := by
    simpa only [Equiv.apply_symm_apply] using
      definition57PhysicalClusterProductTrajectory_cluster M boundary truncated initial time
        cluster (Identity.equivFin.symm particle)
  have different : Identity.equivFin first ≠ Identity.equivFin second := by
    intro same
    have equal : first = second := Identity.equivFin.injective same
    apply pair.2
    rw [pairEq, equal]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have mappedPair : pair.1 = Sym2.mk (embedding (Identity.equivFin first))
      (embedding (Identity.equivFin second)) := by
    simpa only [embedding, Equiv.symm_apply_apply] using pairEq
  have productDifferent := injective.ne different
  have displayedPair : pair = distinctParticlePair (embedding (Identity.equivFin first))
      (embedding (Identity.equivFin second)) productDifferent := Subtype.ext mappedPair
  rw [displayedPair] at precollision
  obtain ⟨normal, contact⟩ :=
    (particlePairPrecollisionalAt_distinctParticlePair_iff productDifferent).mp precollision
  have localPre : PrecollisionalAt epsilon localTrajectory query
      (Identity.equivFin first) (Identity.equivFin second) normal :=
    ⟨different, by
      have actual := contact.2
      change PrecollisionalAtNormal epsilon (product query (embedding (Identity.equivFin first)))
        (product query (embedding (Identity.equivFin second))) normal at actual
      rw [read, read] at actual
      exact actual⟩
  have localCollision := (witnesses cluster).collision_of_precollision query bounded
    (distinctParticlePair _ _ different) ⟨_, _, normal, rfl, localPre⟩
  obtain ⟨collisionNormal, localCollision⟩ :=
    (particlePairCollisionAt_distinctParticlePair_iff different).mp localCollision
  have horizon : associatedTransportTime M.molecule.data tau = tau := by
    simp only [associatedTransportTime, associatedLayerCount, M.lowestLayer_eq,
      M.highestLayer_eq, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have admissible : AdmissibleTrajectoryOn epsilon product (Set.Icc 0 tau) := by
    simpa only [associatedReductionTimeWindow, horizon] using productAdmissible witnesses
  obtain ⟨actualNormal, actual⟩ := lift_pair_collision embedding injective read admissible bounded localCollision
  exact ⟨_, _, actualNormal, mappedPair, actual⟩

private theorem same_cluster_of_cAtom_lines
    (atom : M.molecule.data.incidence.CAtom)
    {first second : M.molecule.data.incidence.Line}
    (firstOn : M.molecule.data.incidence.AtomOnLine atom.1 first)
    (secondOn : M.molecule.data.incidence.AtomOnLine atom.1 second) :
    definition57ExactClusterOfLine M.molecule first =
      definition57ExactClusterOfLine M.molecule second := by
  obtain ⟨firstPort, firstAtom, firstOwner⟩ := firstOn
  obtain ⟨secondPort, secondAtom, secondOwner⟩ := secondOn
  have firstIncidence : M.molecule.data.incidence.EdgeAtAtomOnSide atom.1
      (M.molecule.data.incidence.portSide firstPort) (M.molecule.data.incidence.portEdge firstPort) := by
    rw [M.molecule.data.incidence.edgeAtAtomOnSide_iff]
    exact ⟨firstPort, firstAtom, rfl, rfl⟩
  have secondIncidence : M.molecule.data.incidence.EdgeAtAtomOnSide atom.1
      (M.molecule.data.incidence.portSide secondPort) (M.molecule.data.incidence.portEdge secondPort) := by
    rw [M.molecule.data.incidence.edgeAtAtomOnSide_iff]
    exact ⟨secondPort, secondAtom, rfl, rfl⟩
  have connected : M.molecule.data.incidence.SameDeletedCluster
      (M.molecule.data.incidence.portEdge firstPort) (M.molecule.data.incidence.portEdge secondPort) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨atom.1, _, _, atom.2, firstIncidence, secondIncidence⟩)
  exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M.molecule first _ firstOwner).symm.trans
    (((M.molecule.data.incidence.deletedClusterOfEdge_eq_iff _ _).mpr connected).trans
      (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M.molecule second _ secondOwner))

/-- The reverse local law needed by the physical source: an accepted
geometric C-pair belongs to one ORIGINAL cluster, where the EXISTING
Footnote-7 source witness makes every actual precollision a collision.
No identification or uniqueness of the arbitrary relative embedding is
needed. The history may be any admissible one; the precollision and the
resulting collision concern the same actual source product. -/
theorem ae_definition57PhysicalClusterProduct_collision_of_geometric_enabled
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth) {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau.1 Lambda Gamma rule)
    (hd : 0 < d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial,
        ∀ (query : ℝ≥0) (history : AdmissibleHistory d M.molecule.data.incidence.lineCount epsilon query)
          (pair : DistinctParticlePair M.molecule.data.incidence.lineCount),
          query ≤ tau.1 →
          ParticlePairPrecollisionalAt epsilon
            (definition57PhysicalClusterProductTrajectory M boundary truncated initial) query pair →
          Definition317ActualGeometricDynamics.allOGeometricGoverning
            boundary.clusters.globalDeletion Identity.equivFin tau query history pair = true →
          ParticlePairCollisionAt epsilon
            (definition57PhysicalClusterProductTrajectory M boundary truncated initial) query pair := by
  filter_upwards [ae_definition57PhysicalClusterProduct_collision_of_cluster_precollision
      M boundary truncated hd positive] with initial collide
  intro witnesses query history pair bounded precollision enabled
  obtain ⟨completed, _prefixGeometry, atom, ready, pairIntersects⟩ :=
    (Definition317ActualGeometricDynamics.allOGeometricGoverning_eq_true_iff
      boundary.clusters.globalDeletion Identity.equivFin tau query history pair).mp enabled
  let originalAtom : M.molecule.data.incidence.CAtom :=
    boundary.clusters.globalDeletion.deletion.cAtomEquiv.symm ⟨atom, ready.1⟩
  have originalIntersects : NormalizedParticlePairIntersectsAtAtom M.molecule.data
      Identity.equivFin pair originalAtom.1 := by
    apply (boundary.clusters.globalDeletion.deletion.normalizedParticlePairIntersectsAt_cAtomEquiv_iff
      Identity.equivFin pair originalAtom).mp
    simpa only [originalAtom, Equiv.apply_symm_apply] using pairIntersects
  obtain ⟨first, second, pairEq, firstOn, secondOn⟩ := originalIntersects
  let cluster := definition57ExactClusterOfLine M.molecule first
  have secondIn : definition57ExactClusterOfLine M.molecule second = cluster :=
    (same_cluster_of_cAtom_lines M originalAtom firstOn secondOn).symm
  let localFirst := (boundary.clusters.realizes cluster).lineEquiv.symm ⟨first, rfl⟩
  let localSecond := (boundary.clusters.realizes cluster).lineEquiv.symm ⟨second, secondIn⟩
  apply collide witnesses cluster localFirst localSecond query pair bounded
  · simpa only [localFirst, localSecond, Equiv.apply_symm_apply] using pairEq
  · exact precollision

/-- The reverse governing implication on the EXISTING nonzero literal
paper multiplier. The original cluster factors supply Footnote 7; neither
that source condition nor a target gate/flow equality is supplied anew. -/
theorem ae_definition57PaperSupport_collision_of_geometric_enabled
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth) {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau.1 Lambda Gamma rule)
    (hd : 0 < d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        definition57ExactTotalPaperIndicatorProduct truncated M boundary initial indexing ≠ 0 →
        ∀ (query : ℝ≥0) (history : AdmissibleHistory d M.molecule.data.incidence.lineCount epsilon query)
          (pair : DistinctParticlePair M.molecule.data.incidence.lineCount),
          query ≤ tau.1 →
          ParticlePairPrecollisionalAt epsilon
            (definition57PhysicalClusterProductTrajectory M boundary truncated initial) query pair →
          Definition317ActualGeometricDynamics.allOGeometricGoverning
            boundary.clusters.globalDeletion Identity.equivFin tau query history pair = true →
          ParticlePairCollisionAt epsilon
            (definition57PhysicalClusterProductTrajectory M boundary truncated initial) query pair := by
  filter_upwards [ae_definition57PhysicalClusterProduct_collision_of_geometric_enabled
      M boundary tau truncated hd positive] with initial collide
  intro indexing supported
  obtain ⟨_times, clusters, _order⟩ := definition57ExactTotalPaperIndicatorProduct_support
    truncated M boundary initial indexing supported
  exact collide (fun cluster => Classical.choice (clusters cluster))

end
end Boltzmann.HardSphere
