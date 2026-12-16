module

public import Boltzmann.HardSphere.Definition317PhysicalClusterPrecollision
public import Boltzmann.Molecule.Definition317ActualRelativePrefixAE
public import Boltzmann.HardSphere.Section5PhysicalCreatedPaperReadback
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness

/-!
# The original physical source has the geometric prescribed closed history

The literal paper weight provides actual cluster witnesses and the actual
mixed reduction. The original selected replay is used only as an existing
regular candidate for this SAME source history. Its genuine C-reduction
supplies the new full geometric prefix; Footnote 7 supplies the reverse
collision law on this source. Local uniqueness then identifies the new
selected geometric trajectory throughout the original CLOSED layer.
No equality between the two governing properties on arbitrary histories,
no unique ambient embedding and no additional source support is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule
open Section5OriginalAllOReplayNaturality Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

private theorem selected_count_readback
    {d N K : ℕ} {epsilon : ℝ} (same : N = K)
    (property : ModifiedGoverningProperty d K epsilon)
    (hd : 2 ≤ d) (positive : 0 < epsilon)
    (initial : Configuration d N) (query : ℝ≥0) (particle : Fin N) :
    (alexanderModifiedDynamicsRegularRealization hd positive
      (reindexGoverningPropertyParticleCount same property)).trajectory initial query particle =
      (alexanderModifiedDynamicsRegularRealization hd positive property).trajectory
        (fun target => initial ((finCongr same).symm target)) query (finCongr same particle) := by
  cases same
  rfl

private theorem geometric_enabled_of_collision
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (tau : PositiveLayerWidth)
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {gamma : RawTrajectory d data.incidence.lineCount}
    {targetTrajectory : RawTrajectory d deleted.target.incidence.lineCount}
    (conjugacy : TrajectoryConjugate gamma targetTrajectory (finCongr deleted.deletion.lineCount_eq))
    (r : AssociatedTopologicalReduction deleted.target epsilon targetTrajectory tau.1)
    (named : r.lineParticleEquiv = deleted.deletion.transportNormalizedLineLabeling labels)
    (geometry : ∀ query ≤ associatedTransportTime deleted.target tau.1,
      Definition317GeometricPrefix (epsilon := epsilon) tau.1
        (deleted.deletion.transportNormalizedLineLabeling labels)
        (restrictTrajectory targetTrajectory query) (r.completedBefore query))
    (admissible : AdmissibleTrajectory epsilon gamma)
    (query : ℝ≥0) (bounded : query ≤ associatedTransportTime deleted.target tau.1)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (collision : ParticlePairCollisionAt epsilon gamma query pair) :
    allOGeometricGoverning deleted labels tau query
      (admissibleHistoryOfTrajectory gamma admissible query) pair = true := by
  have actual : ParticlePairCollisionAt epsilon targetTrajectory query
      (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) := by
    obtain ⟨first, second, normal, pairEq, event⟩ := collision
    refine ⟨_, _, normal, ?_, (conjugacy.collisionAtPair_iff epsilon query first second normal).mp event⟩
    change Sym2.map _ pair.1 = _
    rw [pairEq, Sym2.map_mk]
  have gate := (r.section5_particlePairCollision_iff_completedBeforeGate query bounded
    (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair)).mp actual |>.2
  rw [named] at gate
  have history : finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query
      (restrictTrajectory gamma query) = restrictTrajectory targetTrajectory query := by
    funext time particle
    change gamma time.1 ((finCongr deleted.deletion.lineCount_eq).symm particle) = targetTrajectory time.1 particle
    simpa only [Equiv.apply_symm_apply] using
      conjugacy time.1 ((finCongr deleted.deletion.lineCount_eq).symm particle)
  rw [allOGeometricGoverning_eq_true_iff]
  exact ⟨r.completedBefore query, history.symm ▸ geometry query bounded, gate⟩

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- On ONE original physical-input AE set, every nonzero literal paper
source has exactly the new geometric selected history through the original
closed one-layer endpoint. The multiplier, source product and coordinate
chart are all the existing ones. -/
theorem ae_definition510PhysicalCreatedPaper_geometric_history
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        definition57ExactTotalPaperIndicatorProduct truncated M boundary.toExactBoundary initial indexing ≠ 0 →
        ∀ query ≤ tau.1,
          geometricTrajectory boundary.clusters.globalDeletion Identity.equivFin hd positive tau
            (chart initial) query =
          definition57PhysicalClusterProductTrajectory M boundary.toExactBoundary truncated initial query := by
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let deleted := boundary.clusters.globalDeletion
  let wf := target.1.wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  let old := alexanderModifiedDynamicsRegularRealization hd positive
    (reindexGoverningPropertyParticleCount deleted.deletion.lineCount_eq
      (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels))
  let targetOld := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  let new := geometricRealization deleted Identity.equivFin hd positive tau
  have dimension : 0 < d := by omega
  have lowest : 1 ≤ target.1.data.layers.bounds.ellLo := by
    change 1 ≤ M.molecule.data.layers.bounds.ellLo
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have sourceHorizon : associatedTransportTime target.1.data tau.1 = tau.1 :=
    definition57ExactAssociatedTransportTime_eq M tau.1
  have targetHorizon : associatedTransportTime deleted.target tau.1 = tau.1 :=
    (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).symm.trans sourceHorizon
  have preserving := measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv target d
  have deletionPreserving : MeasurePreserving (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin deleted.target.incidence.lineCount => PhasePoint d) (finCongr deleted.deletion.lineCount_eq)
  have targetGeometry := Definition317ActualRelativePrefix.ae_actualReduction_geometricPrefix
    deleted.wellFormed.parentAcyclic.definition73AtomLinearization deleted.wellFormed deleted.isCMolecule
    targetLabels deleted.wellFormed.definition73AtomBranchPresentationFamily dimension positive tau
  have oldHistory := AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest Identity.equivFin wf.definition73AtomBranchPresentationFamily
    wf.parentAcyclic.definition73AtomLinearization
  filter_upwards [ae_definition510PhysicalCreatedPaper_originalAllO_readback hd positive tau truncated target,
    preserving.quasiMeasurePreserving.ae oldHistory,
    preserving.quasiMeasurePreserving.ae (deletionPreserving.quasiMeasurePreserving.ae targetGeometry),
    preserving.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := target.1.data.incidence.lineCount) positive)),
    ae_definition57PaperSupport_collision_of_geometric_enabled M boundary.toExactBoundary tau truncated dimension positive]
      with initial originalReadback selected geometry outside reverse
  intro indexing active
  obtain ⟨originalReduction, originalLabels, productHistory⟩ := originalReadback indexing active
  have oldRead (time : ℝ≥0) (particle : Fin target.1.data.incidence.lineCount) :
      old.trajectory (chart initial) time particle =
        originalAllOReplay deleted Identity.equivFin hd positive (chart initial) time particle :=
    selected_count_readback deleted.deletion.lineCount_eq _ hd positive (chart initial) time particle
  have oldZero : originalAllOReplay deleted Identity.equivFin hd positive (chart initial) 0 = chart initial := by
    exact (funext (oldRead 0)).symm.trans (old.trajectory_zero _)
  obtain ⟨targetOutside, actual, actualLabels, _actualDomain, _same⟩ :=
    selected _ originalReduction oldZero originalLabels
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d (chart initial)
  have actualGeometry := geometry (targetOld.trajectory targetInitial) actual
    (targetOld.trajectory_zero targetInitial) actualLabels
  have oldGood : chart initial ∉ old.exceptional := outside
  have newGood : chart initial ∉ new.exceptional := outside
  let oldCertificate := old.certificate (chart initial) oldGood
  let newCertificate := new.certificate (chart initial) newGood
  have oldSelected : old.trajectory (chart initial) = oldCertificate.trajectory :=
    old.extendTrajectory_eq_certificate _ oldGood
  have conjugacy : TrajectoryConjugate oldCertificate.trajectory
      (targetOld.trajectory targetInitial) (finCongr deleted.deletion.lineCount_eq) := by
    intro time particle
    exact (congrFun (congrFun oldSelected.symm time) particle).trans (oldRead time particle)
  have sameProduct : TrajectoryPrefixEquivalent tau.1 oldCertificate.trajectory
      (definition57PhysicalClusterProductTrajectory M boundary.toExactBoundary truncated initial) := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    exact (congrFun oldSelected.symm query).trans ((funext (oldRead query)).trans (productHistory query bounded))
  have candidateRegular := oldCertificate.regularTrajectoryOn_of_notMem_exceptional outside tau.1
  have collisions : ∀ query : ℝ≥0, query < tau.1 → ∀ pair,
      ParticlePairCollisionAt epsilon oldCertificate.trajectory query pair ↔
        ModifiedCollisionEnabledAt (allOGeometricGoverning deleted Identity.equivFin tau)
          oldCertificate.trajectory candidateRegular.admissible query pair := by
    intro query before pair
    constructor
    · intro collision
      exact ⟨collision.precollisional, geometric_enabled_of_collision tau deleted Identity.equivFin
        conjugacy actual actualLabels actualGeometry candidateRegular.admissible query
        (targetHorizon.symm ▸ before.le) pair collision⟩
    · rintro ⟨precollision, enabled⟩
      have read := (trajectoryPrefixEquivalent_iff.mp sameProduct) query before.le
      have productPre : ParticlePairPrecollisionalAt epsilon
          (definition57PhysicalClusterProductTrajectory M boundary.toExactBoundary truncated initial) query pair := by
        obtain ⟨first, second, normal, pairEq, pre⟩ := precollision
        refine ⟨first, second, normal, pairEq, ?_⟩
        exact ⟨pre.1, by simpa only [read] using pre.2⟩
      obtain ⟨first, second, normal, pairEq, event⟩ := reverse indexing active query
        (admissibleHistoryOfTrajectory oldCertificate.trajectory candidateRegular.admissible query)
        pair before.le productPre enabled
      exact ⟨first, second, normal, pairEq,
        (sameProduct.collisionAtPair_iff_of_lt before epsilon first second normal).mpr event⟩
  have equal := newCertificate.prefixEquivalent_of_localGoverningLaws
    (newCertificate.regularTrajectoryOn_of_notMem_exceptional outside tau.1)
    candidateRegular oldCertificate.initial collisions (by
      intro particle query before disabled
      apply oldCertificate.originalFreeFlightTrajectory particle query
      intro originalCollision
      obtain ⟨partner, normal, collision⟩ :=
        (oldCertificate.admissible.particleCollisionAt_iff_originalParticleCollisionAt particle query).mpr originalCollision
      have actualCollision : ParticlePairCollisionAt epsilon oldCertificate.trajectory query
          (distinctParticlePair particle partner collision.precollisional.1) :=
        ⟨particle, partner, normal, rfl, collision⟩
      exact disabled ⟨partner, collision.precollisional.1, (collisions query before _).mp actualCollision⟩)
  have selectedNew : geometricTrajectory deleted Identity.equivFin hd positive tau (chart initial) =
      newCertificate.trajectory := by
    change new.trajectory (chart initial) = newCertificate.trajectory
    exact new.extendTrajectory_eq_certificate (fun state _ => state) newGood
  intro query bounded
  exact (congrFun selectedNew query).trans
    (((trajectoryPrefixEquivalent_iff.mp equal) query bounded).trans
      ((trajectoryPrefixEquivalent_iff.mp sameProduct) query bounded))

end
end Boltzmann.HardSphere
