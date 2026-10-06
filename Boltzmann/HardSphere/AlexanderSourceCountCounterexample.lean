module

public import Boltzmann.HardSphere.AlexanderScheduledFiniteTrajectory
public import Boltzmann.HardSphere.AlexanderThreeParticleCountWord
public import Boltzmann.HardSphere.AlexanderSourceCountComparison
public import Boltzmann.HardSphere.AlexanderIncomingHistoryGate

/-!
# A genuine positive-history counterexample to same-cap count-gate equality

Three physical particles have one nonzero radial reflection at time one.
Their actual incoming history at time two constructs a genuine positive
source view, with the existing full history-reduction witness and all
particle-count gate comparisons. At `Lambda = 2`, for EVERY natural Gamma,
the printed atom gate accepts `{0,2}` while the particle gate rejects it.

The physical path, collision carrier, word and source view are constructed.
No count equality, source reduction, oracle soundness or replacement physical
certificate is assumed. The path's certificate is for its time-only schedule,
NOT claimed to be a certificate for either truncated governing rule.
This refutes general gate equivalence, not existence of either dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace Boltzmann.HardSphere

open Set Boltzmann.Molecule
open scoped NNReal

/-- In every source Euclidean dimension there is a genuine unit-diameter
scheduled physical certificate with EXACTLY the event at one, on pair
`{0,1}`, and its actual incoming one-event word at two. -/
theorem exists_threeParticle_singleCollision_certificate
    {d : ℕ} (dimension : 2 ≤ d) :
    ∃ (Pro : ModifiedGoverningProperty d 3 1) (Z : Boltzmann.Configuration d 3)
      (certificate : ModifiedDynamicsCertificate 1 Pro Z),
      collisionTimes 1 certificate.trajectory = {1} ∧
        ActualBackwardCollisionWord 1 certificate.trajectory 2
          alexanderSingleCollisionThreeParticleWord := by
  let normal : Boltzmann.Velocity d := PiLp.single 2 (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  let transverse : Boltzmann.Position d := PiLp.single 2 (⟨1, by omega⟩ : Fin d) (3 : ℝ)
  have unit : ‖normal‖ = 1 := by simp [normal]
  let position : BFK.Configuration 3 d :=
    PiLp.single 2 (0 : Fin 3) normal + PiLp.single 2 (2 : Fin 3) transverse
  have contact : position 0 - position 1 = normal := by simp [position]
  let path := (BFK.radialSingleReflectionTrajectory position 0 1 (by decide)
    normal unit contact).unitDiameterPhysical
  let k : Fin path.collisionCount := ⟨0, by change 0 < 1; decide⟩
  have eventTime (index : Fin path.collisionCount) : path.eventTime index = 1 := by
    have indexZero : (index : ℕ) = 0 := by
      have bound := index.isLt
      change (index : ℕ) < 1 at bound
      omega
    apply Subtype.ext
    change path.knotTime ((index : ℕ) + 1) = (1 : ℝ)
    rw [indexZero]
    simp [BFK.PhysicalFiniteTrajectory.knotTime, path,
      BFK.FiniteTrajectory.unitDiameterPhysical, BFK.radialSingleReflectionTrajectory]
  have carrier : collisionTimes 1 path.rawTrajectory = {1} := by
    rw [path.rawTrajectory_collisionTimes_eq]
    ext t
    constructor
    · rintro ⟨index, rfl⟩
      exact eventTime index
    · intro member
      exact ⟨k, (eventTime k).trans (Set.mem_singleton_iff.mp member).symm⟩
  have collision : CollisionAtPair 1 path.rawTrajectory 1 0 1 normal := by
    have event := path.rawTrajectory_collisionAtPair k
    rw [eventTime k] at event
    exact event
  have actual : ActualBackwardCollisionWord 1 path.rawTrajectory 2
      alexanderSingleCollisionThreeParticleWord := by
    refine .cons ⟨(0, 1), by decide⟩ normal ⟨by norm_num, ?_⟩ collision (.nil ?_)
    · rw [carrier]
      apply Set.disjoint_left.mpr
      intro t inside member
      have equal := Set.mem_singleton_iff.mp member
      exact (ne_of_gt inside.1) equal
    · intro t before event
      have member : t ∈ collisionTimes 1 path.rawTrajectory := event
      rw [carrier] at member
      exact (ne_of_lt before) (Set.mem_singleton_iff.mp member)
  exact ⟨path.scheduledGoverningProperty, path.rawTrajectory 0,
    path.scheduledCertificate dimension (by norm_num), carrier, actual⟩

/-- A genuine full incoming-history reduction at positive duration and a
positive layer has UNEQUAL source gates at the SAME cap `Lambda = 2`.
The collision at one is strictly inside the terminal two; no first-band or
terminal outgoing-germ ambiguity is used. Diameter is the positive value one.
The unchanged source witness includes actual maximal pieces and side laws. -/
theorem exists_threeParticle_positiveHistory_countGate_discrepancy
    {d : ℕ} (dimension : 2 ≤ d) :
    ∃ (gamma : RawTrajectory d 3) (admissible : AdmissibleTrajectory 1 gamma),
      collisionTimes 1 gamma = {1} ∧
        ∃ view : Definition43PositiveCMoleculePrefixView 3,
          Nonempty (Definition43HistoryReductionWitness (tau := 1)
            (admissibleHistoryOfTrajectory gamma admissible 2) (.positiveLayers view)) ∧
          ∀ Gamma : ℕ,
            Definition43ClusterGate .printedAtomCount 2 Gamma (.positiveLayers view)
              (distinctParticlePair 0 2 (by decide)) ∧
            ¬ Definition43ClusterGate .particleLineCount 2 Gamma (.positiveLayers view)
              (distinctParticlePair 0 2 (by decide)) := by
  obtain ⟨Pro, Z, certificate, carrier, actual⟩ :=
    exists_threeParticle_singleCollision_certificate dimension
  have finite : (collisionTimes 1 certificate.trajectory ∩ Iio 2).Finite := by
    rw [carrier]
    exact (Set.finite_singleton 1).inter_of_left (Iio 2)
  obtain ⟨view, witness, comparisons⟩ := certificate.finiteIncoming_exists_positiveHistoryGate
    finite 2 (by norm_num) 1 (by norm_num) (by norm_num [InPrescribedLayerBand, InPrescribedPositiveLayerBand])
  have comparison (cap Gamma : ℕ) :
      Definition43ClusterGate .particleLineCount cap Gamma (.positiveLayers view)
        (distinctParticlePair 0 2 (by decide)) ↔ 3 ≤ cap :=
    (comparisons cap Gamma (distinctParticlePair 0 2 (by decide))).trans
      ((alexanderTruncatedHistoryGoverningProperty_eq_true_iff certificate.admissible actual
        0 2 (by decide)).trans (alexanderSingleCollisionThreeParticleWord_gate_iff cap Gamma))
  have allowed : Definition43ClusterGate .particleLineCount 4 0 (.positiveLayers view)
      (distinctParticlePair 0 2 (by decide)) := (comparison 4 0).mpr (by norm_num)
  have printedZero : Definition43ClusterGate .printedAtomCount 2 0 (.positiveLayers view)
      (distinctParticlePair 0 2 (by decide)) := by
    exact alexander_particleGate_implies_printedGate_shifted (.positiveLayers view)
      4 0 _ allowed
  refine ⟨certificate.trajectory, certificate.admissible, carrier, view, witness, ?_⟩
  intro Gamma
  constructor
  · change Definition43OrderedClusterGate .printedAtomCount 2 Gamma (.positiveLayers view) 0 2
    change Definition43OrderedClusterGate .printedAtomCount 2 0 (.positiveLayers view) 0 2 at printedZero
    rcases printedZero with ⟨same, rank⟩ | ⟨different, size, rank⟩
    · refine Or.inl ⟨same, ?_⟩
      unfold Definition43SameComponentRecollisionThreshold at rank ⊢
      omega
    · refine Or.inr ⟨different, size, ?_⟩
      unfold Definition43DistinctComponentRecollisionThreshold at rank ⊢
      omega
  · intro particleGate
    have impossible := (comparison 2 Gamma).mp particleGate
    omega

end Boltzmann.HardSphere
