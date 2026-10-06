module

public import Boltzmann.HardSphere.Section5ActualAEDeletedReduction
public import Boltzmann.Molecule.Definition317ActualRelativePrefixAE
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.HardSphere.Section5PhysicalCreatedClusterProductCoordinates
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness

/-!
# Geometric prescribed flow of the supported actual AE cluster product

Every actual cluster event retains the original ungated Footnote 7. The
first cluster factor alone constructs the genuine all-O C-target reduction;
the actual relative-prefix geometry and local uniqueness then identify the
selected geometric flow with that SAME actual product on the CLOSED layer.
This theorem neither defines the full three-factor paper weight nor claims
that the literal cluster events partition arbitrary truncated inputs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

private def reduction_count_cast
    {d n k : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d n} (same : n = k)
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    AssociatedTopologicalReduction data epsilon
      (fun time particle => gamma time ((finCongr same).symm particle)) tau := by
  cases same
  exact r

private theorem reduction_count_cast_particle
    {d n k : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d n} (same : n = k)
    (r : AssociatedTopologicalReduction data epsilon gamma tau) (line : data.incidence.Line) :
    (reduction_count_cast same r).lineParticle line = finCongr same (r.lineParticle line) := by
  cases same
  rfl

private theorem ae_C_reduction_selected_history
    {d : ℕ} {data : MoleculeData} (wf : data.WellFormed) (onlyC : data.IsCMolecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (labels : NormalizedLineLabeling data.incidence) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        let selected := (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning labels)).trajectory initial
        ∃ actual : AssociatedTopologicalReduction data epsilon selected tau.1,
          actual.lineParticleEquiv = labels ∧
          ∀ query ≤ associatedTransportTime data tau.1, ∀ particle,
            selected query particle = gamma query particle := by
  let deletion := AllODeletion.done data wf onlyC
  have labelsEq : deletion.transportNormalizedLineLabeling labels = labels := by
    apply Equiv.ext
    intro line
    rfl
  have selected := AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deletion hd positive tau lowest labels wf.definition73AtomBranchPresentationFamily
    wf.parentAcyclic.definition73AtomLinearization
  filter_upwards [selected] with initial selected
  intro gamma r initialized named
  obtain ⟨_outside, actual, actualNamed, _domain, same⟩ := selected gamma r initialized named
  simp only [labelsEq] at actual actualNamed same
  exact ⟨actual, actualNamed, same⟩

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

/-- On ONE original full-input conull set, nonzero actual cluster-event
support identifies the geometric selected trajectory with the same actual
subset product through the original closed one-layer endpoint. All source
reductions and rule compatibility are constructed; there is no TOTAL
partial-dynamics or semantic oracle parameter. This is the first-factor
support theorem, not the full paper multiplier or a partition theorem. -/
theorem ae_physicalCreatedClusterSupport_geometric_history
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      clusterSupportIndicator M boundary.toExactBoundary hd positive
        parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 →
      ∀ query ≤ tau.1,
        geometricTrajectory boundary.clusters.globalDeletion Identity.equivFin hd positive tau
          (chart initial) query =
        physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
          parameters.Lambda parameters.Gamma initial query := by
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let deleted := boundary.clusters.globalDeletion
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  let old := alexanderModifiedDynamicsRegularRealization hd positive
    (reindexGoverningPropertyParticleCount deleted.deletion.lineCount_eq
      (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels))
  let targetOld := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  let new := geometricRealization deleted Identity.equivFin hd positive tau
  have dimension : 0 < d := by omega
  have bounds : ∀ line : target.1.data.incidence.Line, target.1.labels line ∈ Finset.Icc 1 N := by
    intro line
    apply definition510Equation525PhysicalCreatedTarget_labels_subset target
    exact (target.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  have lowest : 1 ≤ deleted.target.layers.bounds.ellLo := by
    rw [← deleted.deletion.bounds_eq]
    change 1 ≤ M.molecule.data.layers.bounds.ellLo
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have productReduction := ae_canonicalClusterProduct_deletedReduction M deleted bounds
    target.1.labels.injective hd positive parameters.Lambda parameters.Gamma tau
  rw [← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target bounds] at productReduction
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
  have oldHistory := ae_C_reduction_selected_history deleted.wellFormed deleted.isCMolecule
    hd positive tau lowest targetLabels
  filter_upwards [productReduction,
    preserving.quasiMeasurePreserving.ae (deletionPreserving.quasiMeasurePreserving.ae oldHistory),
    preserving.quasiMeasurePreserving.ae (deletionPreserving.quasiMeasurePreserving.ae targetGeometry),
    preserving.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := target.1.data.incidence.lineCount) positive)),
    ae_clusterSupport_collision_of_geometric_enabled M boundary.toExactBoundary hd positive
      parameters.Lambda parameters.Gamma tau]
      with initial reduced selected geometry outside reverse
  intro active
  have events := (clusterSupportIndicator_ne_zero_iff M boundary.toExactBoundary hd positive
    parameters.Lambda parameters.Gamma tau.1 initial).mp active
  obtain ⟨productReduction, productParticles⟩ := reduced (fun cluster => Classical.choice (events cluster))
  let product := physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
    parameters.Lambda parameters.Gamma initial
  let targetProduct : RawTrajectory d deleted.target.incidence.lineCount :=
    fun time particle => product time ((finCongr deleted.deletion.lineCount_eq).symm particle)
  let castReduction : AssociatedTopologicalReduction deleted.target epsilon targetProduct tau.1 :=
    reduction_count_cast deleted.deletion.lineCount_eq productReduction
  have castLabels : castReduction.lineParticleEquiv = targetLabels := by
    apply Equiv.ext
    intro line
    change (reduction_count_cast deleted.deletion.lineCount_eq productReduction).lineParticle line = _
    rw [reduction_count_cast_particle, productParticles]
    rfl
  have productZero : product 0 = chart initial := by
    funext particle
    obtain ⟨line, rfl⟩ := (Identity.equivFin : target.1.data.incidence.Line ≃
      Fin target.1.data.incidence.lineCount).surjective particle
    exact (physicalClusterProductTrajectory_zero M boundary.toExactBoundary hd positive
      parameters.Lambda parameters.Gamma initial line).trans
        (definition510PhysicalCreatedCanonicalInputEquiv_apply_line target d initial line).symm
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d (chart initial)
  have targetProductZero : targetProduct 0 = targetInitial := by
    funext particle
    change product 0 ((finCongr deleted.deletion.lineCount_eq).symm particle) = _
    rw [productZero]
    rfl
  obtain ⟨actual, actualLabels, productHistory⟩ := selected targetProduct castReduction targetProductZero castLabels
  have actualGeometry := geometry (targetOld.trajectory targetInitial) actual
    (targetOld.trajectory_zero targetInitial) actualLabels
  have oldRead (time : ℝ≥0) (particle : Fin target.1.data.incidence.lineCount) :
      old.trajectory (chart initial) time particle =
        targetOld.trajectory targetInitial time (finCongr deleted.deletion.lineCount_eq particle) :=
    selected_count_readback deleted.deletion.lineCount_eq _ hd positive (chart initial) time particle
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
  have sameProduct : TrajectoryPrefixEquivalent tau.1 oldCertificate.trajectory product := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    funext particle
    have same := productHistory query (targetHorizon.symm ▸ bounded)
      (finCongr deleted.deletion.lineCount_eq particle)
    change _ = product query ((finCongr deleted.deletion.lineCount_eq).symm
      (finCongr deleted.deletion.lineCount_eq particle)) at same
    rw [Equiv.symm_apply_apply] at same
    exact (congrFun (congrFun oldSelected.symm query) particle).trans
      ((oldRead query particle).trans same)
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
          product query pair := by
        obtain ⟨first, second, normal, pairEq, pre⟩ := precollision
        refine ⟨first, second, normal, pairEq, ?_⟩
        exact ⟨pre.1, by simpa only [read] using pre.2⟩
      obtain ⟨first, second, normal, pairEq, event⟩ := reverse active query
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
end Boltzmann.HardSphere.Section5ActualAE
