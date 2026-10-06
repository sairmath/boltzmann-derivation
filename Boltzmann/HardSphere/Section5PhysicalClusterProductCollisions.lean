module

public import Boltzmann.HardSphere.Section5PhysicalClusterProductAdmissible

/-!
# Actual collision correspondence for the original cluster product

The original C-atoms are partitioned by their actual deleted-cluster
owners and the given exact reconstruction maps. On the SAME original
physical-input AE set, the literal cluster C-times biject onto all
collisions of the genuine product. Cross-cluster time separation gives
injectivity, while the original particle partition and each actual cluster
reduction give surjectivity. Every reconstructed C-atom retains its exact
existing event time. No collision correspondence is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

private theorem cAtom_owner_unique (atom : M.molecule.data.incidence.CAtom)
    (first second : Definition57ExactCluster M.molecule)
    (inFirst : atom ∈ definition57ExactClusterCAtoms M.molecule first)
    (inSecond : atom ∈ definition57ExactClusterCAtoms M.molecule second) : first = second := by
  obtain ⟨firstEdge, firstSide, firstOwner, firstIncidence⟩ :=
    (definition57_mem_exactClusterCAtoms_iff M.molecule first atom).mp inFirst
  obtain ⟨secondEdge, secondSide, secondOwner, secondIncidence⟩ :=
    (definition57_mem_exactClusterCAtoms_iff M.molecule second atom).mp inSecond
  have joined : M.molecule.data.incidence.SameDeletedCluster firstEdge secondEdge :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨atom.1, firstSide, secondSide,
      atom.2, firstIncidence, secondIncidence⟩)
  exact firstOwner.symm.trans
    (((M.molecule.data.incidence.deletedClusterOfEdge_eq_iff _ _).mpr joined).trans secondOwner)

private def cAtomPartition :
    (Σ cluster : Definition57ExactCluster M.molecule,
      (boundary.clusters.molecule cluster).data.incidence.CollisionAtom) ≃
        M.molecule.data.incidence.CollisionAtom :=
  (Equiv.sigmaCongrRight fun cluster => (boundary.clusters.realizes cluster).cAtomEquiv).trans
    (Equiv.ofBijective
      (fun atom : Σ cluster : Definition57ExactCluster M.molecule,
        Definition57ExactClusterCAtom M.molecule cluster => atom.2.1) (by
      constructor
      · rintro ⟨first, firstAtom⟩ ⟨second, secondAtom⟩ same
        change firstAtom.1 = secondAtom.1 at same
        have owners := cAtom_owner_unique M firstAtom.1 first second firstAtom.2
          (same.symm ▸ secondAtom.2)
        subst second
        exact congrArg (Sigma.mk first) (Subtype.ext same)
      · intro atom
        let pair := M.molecule.data.incidence.bottomPortPair
          M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1
        let edge := M.molecule.data.incidence.portEdge pair.first
        let cluster := definition57ExactClusterOfEdge M.molecule edge
        have member : atom ∈ definition57ExactClusterCAtoms M.molecule cluster :=
          (definition57_mem_exactClusterCAtoms_iff M.molecule cluster atom).mpr
            ⟨edge, .bottom, rfl, M.molecule.data.incidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
        exact ⟨⟨cluster, atom, member⟩, rfl⟩))

private def particlePartition :
    (Σ cluster : Definition57ExactCluster M.molecule,
      Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) ≃
        Fin M.molecule.data.incidence.lineCount :=
  (Equiv.sigmaCongrRight fun cluster =>
    Identity.equivFin.symm.trans (boundary.clusters.realizes cluster).lineEquiv).trans
      ((Equiv.sigmaFiberEquiv (definition57ExactClusterOfLine M.molecule)).trans Identity.equivFin)

/-- The original C-atoms biject onto the actual product's collisions,
with the exact old event time on every original reconstructed cluster.
Both witness choice and correspondence construction follow ONE physical AE. -/
theorem ae_definition57PhysicalClusterProduct_collisionEquiv
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization d N epsilon tau Lambda Gamma rule)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (cluster : Definition57ExactCluster M.molecule) →
          Definition53MoleculeReductionWitness truncated (boundary.clusters.molecule cluster) initial,
        ∃ correspondence : M.molecule.data.incidence.CollisionAtom ≃
            CollisionOccurrenceOn epsilon
              (definition57PhysicalClusterProductTrajectory M boundary truncated initial)
              (associatedTransportTime M.molecule.data tau),
          ∀ (cluster : Definition57ExactCluster M.molecule)
            (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom),
            (correspondence ((boundary.clusters.realizes cluster).cAtomEquiv atom).1).time =
              (witnesses cluster).reduction.events.eventTime atom.1 := by
  filter_upwards [ae_definition57PhysicalClusterProduct_cluster_atom_times_ne
      truncated M boundary hd hepsilon,
    ae_definition57PhysicalClusterProduct_admissible M boundary truncated hd hepsilon]
    with initial separated admissible
  intro witnesses
  let product := definition57PhysicalClusterProductTrajectory M boundary truncated initial
  let clusterTrajectory := fun cluster =>
    definition53MoleculePartialTrajectory truncated (boundary.clusters.molecule cluster) initial
  let partition := particlePartition M boundary
  have velocityRead (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) :
      trajectoryVelocity product (partition ⟨cluster, particle⟩) =
        trajectoryVelocity (clusterTrajectory cluster) particle := by
    funext time
    apply congrArg Boltzmann.velocity
    change definition57PhysicalClusterProductTrajectory M boundary truncated initial time
        (Identity.equivFin ((boundary.clusters.realizes cluster).lineEquiv
          (Identity.equivFin.symm particle)).1) = _
    simpa only [Equiv.apply_symm_apply] using
      definition57PhysicalClusterProductTrajectory_cluster M boundary truncated initial time
        cluster (Identity.equivFin.symm particle)
  have discontinuous_iff (cluster : Definition57ExactCluster M.molecule)
      (particle : Fin (boundary.clusters.molecule cluster).data.incidence.lineCount) (time : ℝ≥0) :
      VelocityDiscontinuousAt product (partition ⟨cluster, particle⟩) time ↔
        VelocityDiscontinuousAt (clusterTrajectory cluster) particle time := by
    simp only [VelocityDiscontinuousAt, VelocityContinuousAt, velocityRead]
  have originalHorizon : associatedTransportTime M.molecule.data tau = tau := by
    simp only [associatedTransportTime, associatedLayerCount, M.lowestLayer_eq,
      M.highestLayer_eq, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have localAdmissible (cluster : Definition57ExactCluster M.molecule) :
      AdmissibleTrajectoryOn epsilon (clusterTrajectory cluster) (Set.Icc 0 tau) := by
    simpa only [associatedReductionTimeWindow,
      (boundary.clusters.molecule cluster).associatedTransportTime_eq] using
      (witnesses cluster).reduction.trajectoryAdmissible
  let collisionMap :
      (Σ cluster : Definition57ExactCluster M.molecule,
        (boundary.clusters.molecule cluster).data.incidence.CollisionAtom) →
      CollisionOccurrenceOn epsilon product (associatedTransportTime M.molecule.data tau) := by
    rintro ⟨cluster, atom⟩
    let localEvent := (witnesses cluster).reduction.events.collisionEquiv atom
    have inWindow : localEvent.time ∈ Set.Icc 0 (associatedTransportTime M.molecule.data tau) := by
      rw [originalHorizon]
      simpa only [(boundary.clusters.molecule cluster).associatedTransportTime_eq] using
        localEvent.time_mem_window
    refine ⟨localEvent.time, inWindow, ?_⟩
    obtain ⟨particle, discontinuous⟩ := collisionTimes_subset_velocityDiscontinuityTimes
      localEvent.collisionAt
    exact (admissible witnesses).collisionLaw inWindow
      ⟨partition ⟨cluster, particle⟩, (discontinuous_iff cluster particle localEvent.time).mpr discontinuous⟩
  have timeRead (cluster : Definition57ExactCluster M.molecule)
      (atom : (boundary.clusters.molecule cluster).data.incidence.CollisionAtom) :
      (collisionMap ⟨cluster, atom⟩).time =
        (witnesses cluster).reduction.events.eventTime atom.1 :=
    ((witnesses cluster).reduction.events.collision_time atom).symm
  have bijective : Function.Bijective collisionMap := by
    constructor
    · rintro ⟨first, firstAtom⟩ ⟨second, secondAtom⟩ same
      have times : (witnesses first).reduction.events.eventTime firstAtom.1 =
          (witnesses second).reduction.events.eventTime secondAtom.1 :=
        (timeRead first firstAtom).symm.trans
          ((congrArg CollisionOccurrenceOn.time same).trans (timeRead second secondAtom))
      by_cases sameOwner : first = second
      · subst second
        have atoms : firstAtom = secondAtom := by
          apply (witnesses first).reduction.events.collisionEquiv.injective
          apply Subtype.ext
          exact ((witnesses first).reduction.events.collision_time firstAtom).symm.trans
            (times.trans ((witnesses first).reduction.events.collision_time secondAtom))
        exact congrArg (Sigma.mk first) atoms
      · exact False.elim (separated first second sameOwner
          (witnesses first) (witnesses second) firstAtom.1 secondAtom.1 times)
    · intro event
      obtain ⟨particle, discontinuous⟩ := collisionTimes_subset_velocityDiscontinuityTimes event.collisionAt
      obtain ⟨⟨cluster, localParticle⟩, particleEq⟩ := partition.surjective particle
      rw [← particleEq] at discontinuous
      have localDiscontinuous := (discontinuous_iff cluster localParticle event.time).mp discontinuous
      have inWindow : event.time ∈ Set.Icc 0 tau := by
        simpa only [originalHorizon] using event.time_mem_window
      have inAssociated : event.time ∈ Set.Icc 0
          (associatedTransportTime (boundary.clusters.molecule cluster).data tau) := by
        simpa only [(boundary.clusters.molecule cluster).associatedTransportTime_eq] using inWindow
      let localEvent : CollisionOccurrenceOn epsilon (clusterTrajectory cluster)
          (associatedTransportTime (boundary.clusters.molecule cluster).data tau) :=
        ⟨event.time, inAssociated,
          (localAdmissible cluster).collisionLaw inWindow ⟨localParticle, localDiscontinuous⟩⟩
      obtain ⟨atom, atomEq⟩ := (witnesses cluster).reduction.events.collisionEquiv.surjective localEvent
      refine ⟨⟨cluster, atom⟩, ?_⟩
      apply Subtype.ext
      have clockEq := congrArg CollisionOccurrenceOn.time atomEq
      exact clockEq
  let correspondence := (cAtomPartition M boundary).symm.trans (Equiv.ofBijective collisionMap bijective)
  refine ⟨correspondence, ?_⟩
  intro cluster atom
  have original : (cAtomPartition M boundary) ⟨cluster, atom⟩ =
      ((boundary.clusters.realizes cluster).cAtomEquiv atom).1 := rfl
  change (collisionMap ((cAtomPartition M boundary).symm _)).time = _
  rw [← original, Equiv.symm_apply_apply]
  exact timeRead cluster atom

end

end Boltzmann.HardSphere
