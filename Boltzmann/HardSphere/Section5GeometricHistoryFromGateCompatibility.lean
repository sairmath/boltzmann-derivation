module

public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness
public import Boltzmann.Molecule.StrictPrefixCollisionLocality

/-!
# Selected geometric history from actual physical gate compatibility

The existing actual C replay supplies a genuine regular candidate with
its pointwise free-flight law. Gate compatibility along the SAME actual
closed history gives that candidate's geometric collision iff strictly
before the original horizon. Existing finite local governing uniqueness
then identifies the selected geometric CLOSED history, without global
rule equality, a supplied target certificate or an endpoint-germ premise.
Compatibility is an explicit intermediate input; the original full-piece
support construction supplies it separately on one original conull set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- On one physical-initial conull set, actual C history plus contactwise
geometric/actual gate compatibility determines the SAME selected geometric
closed history. The actual replay candidate and all its dynamical laws are
constructed from existing results, not assumed as a semantic certificate. -/
theorem ae_actualReduction_geometric_history_of_gate_compatibility
    {data : MoleculeData} (wf : data.WellFormed) (onlyC : data.IsCMolecule)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (actual : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → actual.lineParticleEquiv = labels →
        (∀ query : ℝ≥0, query < associatedTransportTime data tau.1 →
          ∀ pair : DistinctParticlePair data.incidence.lineCount,
            ParticlePairPrecollisionalAt epsilon gamma query pair →
            ∀ history : AdmissibleHistory d data.incidence.lineCount epsilon query,
              history.1 = restrictTrajectory gamma query →
              (definition317GeometricGoverning tau.1 labels query history pair = true ↔
                MoleculePrescribedGate data labels (actual.completedBefore query) pair)) →
        TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (definition317GeometricGoverning tau.1 labels)).trajectory initial) gamma := by
  let deletion := AllODeletion.done data wf onlyC
  let old := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) labels)
  let geometric := alexanderModifiedDynamicsRegularRealization hd positive
    (definition317GeometricGoverning (d := d) (epsilon := epsilon) tau.1 labels)
  have physical := AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deletion hd positive tau lowest labels wf.definition73AtomBranchPresentationFamily
    wf.parentAcyclic.definition73AtomLinearization
  filter_upwards [physical] with initial reader
  intro gamma actual initialized named compatible
  obtain ⟨outside, _oldReduction, _oldNamed, _oldDomain, same⟩ := reader gamma actual initialized named
  have oldGood : initial ∉ old.exceptional := outside
  have geometricGood : initial ∉ geometric.exceptional := outside
  let oldCertificate := old.certificate initial oldGood
  let certificate := geometric.certificate initial geometricGood
  have oldSelected : old.trajectory initial = oldCertificate.trajectory :=
    old.extendTrajectory_eq_certificate (fun state _ => state) oldGood
  have shared : TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
      oldCertificate.trajectory gamma := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time bounded
    exact (congrFun oldSelected.symm time).trans (funext (same time bounded))
  let candidateRegular := oldCertificate.regularTrajectoryOn_of_notMem_exceptional oldGood
    (associatedTransportTime data tau.1)
  have collisions : ∀ query : ℝ≥0, query < associatedTransportTime data tau.1 → ∀ pair,
      ParticlePairCollisionAt epsilon oldCertificate.trajectory query pair ↔
        ModifiedCollisionEnabledAt (definition317GeometricGoverning tau.1 labels)
          oldCertificate.trajectory candidateRegular.admissible query pair := by
    intro query before pair
    have atQuery := (trajectoryPrefixEquivalent_iff.mp shared) query before.le
    have pre : ParticlePairPrecollisionalAt epsilon oldCertificate.trajectory query pair ↔
        ParticlePairPrecollisionalAt epsilon gamma query pair := by
      simp only [ParticlePairPrecollisionalAt, PrecollisionalAt, atQuery]
    have historyEq : (oldCertificate.history query).1 = restrictTrajectory gamma query := by
      funext time particle
      exact congrFun ((trajectoryPrefixEquivalent_iff.mp shared) time.1 (time.2.2.trans before.le)) particle
    have physicalCollision : ParticlePairCollisionAt epsilon oldCertificate.trajectory query pair ↔
        ParticlePairCollisionAt epsilon gamma query pair := by
      constructor
      · rintro ⟨first, second, normal, pairEq, event⟩
        exact ⟨first, second, normal, pairEq,
          (shared.collisionAtPair_iff_of_lt before epsilon first second normal).mp event⟩
      · rintro ⟨first, second, normal, pairEq, event⟩
        exact ⟨first, second, normal, pairEq,
          (shared.collisionAtPair_iff_of_lt before epsilon first second normal).mpr event⟩
    have actualRule := actual.section5_particlePairCollision_iff_completedBeforeGate query before.le pair
    rw [named] at actualRule
    constructor
    · intro event
      have actualEvent := physicalCollision.mp event
      have accepted := compatible query before pair (pre.mp event.precollisional)
        (oldCertificate.history query) historyEq
      exact ⟨event.precollisional, accepted.mpr (actualRule.mp actualEvent).2⟩
    · rintro ⟨precollision, accepted⟩
      have atContact := compatible query before pair (pre.mp precollision)
        (oldCertificate.history query) historyEq
      exact physicalCollision.mpr (actualRule.mpr ⟨pre.mp precollision, atContact.mp accepted⟩)
  have identical := certificate.prefixEquivalent_of_localGoverningLaws
    (certificate.regularTrajectoryOn_of_notMem_exceptional geometricGood (associatedTransportTime data tau.1))
    candidateRegular oldCertificate.initial collisions (by
      intro particle query before disabled
      apply oldCertificate.originalFreeFlightTrajectory particle query
      intro originalCollision
      obtain ⟨partner, normal, event⟩ :=
        (oldCertificate.admissible.particleCollisionAt_iff_originalParticleCollisionAt particle query).mpr originalCollision
      have occurred : ParticlePairCollisionAt epsilon oldCertificate.trajectory query
          (distinctParticlePair particle partner event.precollisional.1) :=
        ⟨particle, partner, normal, rfl, event⟩
      exact disabled ⟨partner, event.precollisional.1, (collisions query before _).mp occurred⟩)
  have selected : geometric.trajectory initial = certificate.trajectory :=
    geometric.extendTrajectory_eq_certificate (fun state _ => state) geometricGood
  change TrajectoryPrefixEquivalent _ (geometric.trajectory initial) gamma
  rw [selected]
  exact identical.trans shared

end
end Boltzmann.HardSphere
