module

public import Boltzmann.HardSphere.Section5TopologicalDeletedReduction
public import Boltzmann.HardSphere.Section5PhysicalCreatedComponentCaps
public import Boltzmann.HardSphere.Section5TopologicalClusterSubsystem
public import Boltzmann.Molecule.Definition317GeometricPrefixTruncatedGate
public import Boltzmann.Molecule.Definition317ActualRelativePrefixAE
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.HardSphere.Section5PhysicalCreatedClusterProductCoordinates
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness

/-!
# Closed geometric history on the original body cluster factor

All cluster events are the main Definition 5.3 topological events. Their
same actual product reduces to the genuine all-O C target. That target's
original component caps give ambient finite gate acceptance; the original
cluster is an isolated actual T subsystem, where that gate produces the
collision. Local uniqueness identifies the geometric path on CLOSED time.
The full weight, O indexing and AL(F) factors are separate consumers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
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

private theorem finiteGate_of_counted_geometry
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    (count : N = data.incidence.lineCount)
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    {Lambda Gamma : ℕ}
    (caps : (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma)
    {gamma : RawTrajectory d N} (regular : RegularTrajectoryOn epsilon gamma query)
    {completed : AtomSubmolecule data}
    (geometry : Definition317GeometricPrefix (epsilon := epsilon) tau labels
      (finiteLabelHistoryEquiv (finCongr count) query (restrictTrajectory gamma query)) completed)
    (pair : DistinctParticlePair N)
    (gate : MoleculePrescribedGate data labels completed (distinctLabelPairCongr (finCongr count) pair)) :
    regular.section4FiniteHistoryPairGate .particleLineCount Lambda Gamma pair := by
  subst N
  have history : finiteLabelHistoryEquiv (finCongr rfl) query (restrictTrajectory gamma query) =
      restrictTrajectory gamma query := rfl
  have pairs : distinctLabelPairCongr (finCongr rfl) pair = pair := by
    apply Subtype.ext
    change Sym2.map id pair.1 = pair.1
    exact congrFun Sym2.map_id pair.1
  rw [history] at geometry
  rw [pairs] at gate
  exact Definition317GeometricPrefixTruncatedGate.finiteHistoryGate_of_geometricPrefix
    wf labels caps regular geometry pair gate

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)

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

private theorem geometric_pair_in_original_cluster
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth) (query : ℝ≥0)
    (history : AdmissibleHistory d M.molecule.data.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair M.molecule.data.incidence.lineCount)
    (enabled : allOGeometricGoverning boundary.clusters.globalDeletion Identity.equivFin
      tau query history pair = true) :
    ∃ (cluster : Definition57ExactCluster M.molecule)
      (first second : (boundary.clusters.molecule cluster).data.incidence.Line),
      pair.1 = Sym2.mk
        (clusterParticleEmbedding M boundary cluster (Identity.equivFin first))
        (clusterParticleEmbedding M boundary cluster (Identity.equivFin second)) := by
  obtain ⟨completed, _prefixGeometry, atom, ready, pairIntersects⟩ :=
    (allOGeometricGoverning_eq_true_iff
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
  refine ⟨cluster, localFirst, localSecond, ?_⟩
  simpa only [clusterParticleEmbedding, Function.Embedding.coeFn_mk,
    localFirst, localSecond, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using pairEq

/-- Literal first factor of (5.10), using the main topological events. -/
def clusterSupportIndicator {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N) : ℝ :=
  ∏ cluster : Definition57ExactCluster M.molecule,
    if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial
      then 1 else 0

/-- Nonzero first-factor support supplies exactly the literal original
cluster events, from the body of Definition 5.3. -/
theorem clusterSupportIndicator_ne_zero_iff {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial ≠ 0 ↔
      ∀ cluster : Definition57ExactCluster M.molecule,
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial := by
  unfold clusterSupportIndicator
  rw [definition55_finiteIndicatorProduct_eq_indicator_forall]
  split_ifs <;> simp_all

/-- The existing closed-history comparison in arbitrary physical subset
coordinates. The chart and static caps are explicit; the retained-source
application constructs both from its original labels and deletion. -/
theorem ae_canonicalClusterSupport_geometric_history
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
    (chart : Definition51FullConfiguration d N → Configuration d M.molecule.data.incidence.lineCount)
    (chartLine : ∀ initial line, chart initial (Identity.equivFin line) =
      initial ⟨M.molecule.labels line, bounds line⟩)
    (preserving : MeasureTheory.QuasiMeasurePreserving chart volume volume)
    (caps : (deleted.target.incidence.lineCollisionGraph deleted.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps Lambda Gamma) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 initial ≠ 0 →
      ∀ query ≤ tau.1,
        geometricTrajectory deleted Identity.equivFin hd positive tau (chart initial) query =
          physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial query := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  let old := alexanderModifiedDynamicsRegularRealization hd positive
    (reindexGoverningPropertyParticleCount deleted.deletion.lineCount_eq
      (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels))
  let targetOld := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  let new := geometricRealization deleted Identity.equivFin hd positive tau
  have dimension : 0 < d := by omega
  have lowest : 1 ≤ deleted.target.layers.bounds.ellLo := by
    rw [← deleted.deletion.bounds_eq]
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have productReduction := ae_canonicalClusterProduct_deletedReduction M deleted bounds
    M.molecule.labels.injective hd positive Lambda Gamma tau
  have sourceHorizon : associatedTransportTime M.molecule.data tau.1 = tau.1 :=
    definition57ExactAssociatedTransportTime_eq M tau.1
  have targetHorizon : associatedTransportTime deleted.target tau.1 = tau.1 :=
    (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).symm.trans sourceHorizon
  have deletionPreserving : MeasurePreserving (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin deleted.target.incidence.lineCount => PhasePoint d) (finCongr deleted.deletion.lineCount_eq)
  have targetGeometry := Definition317ActualRelativePrefix.ae_actualReduction_geometricPrefix
    deleted.wellFormed.parentAcyclic.definition73AtomLinearization deleted.wellFormed deleted.isCMolecule
    targetLabels deleted.wellFormed.definition73AtomBranchPresentationFamily dimension positive tau
  have oldHistory := ae_C_reduction_selected_history deleted.wellFormed deleted.isCMolecule
    hd positive tau lowest targetLabels
  filter_upwards [productReduction,
    preserving.ae (deletionPreserving.quasiMeasurePreserving.ae oldHistory),
    preserving.ae (deletionPreserving.quasiMeasurePreserving.ae targetGeometry),
    preserving.ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := M.molecule.data.incidence.lineCount) positive)),
    ae_product_collision_of_sameCluster_finiteGate M boundary hd positive
      Lambda Gamma tau.1]
      with initial reduced selected geometry outside reverse
  intro active
  have events := (clusterSupportIndicator_ne_zero_iff M boundary hd positive
    Lambda Gamma tau.1 initial).mp active
  let witnesses := fun cluster => Classical.choice (events cluster)
  obtain ⟨productReduction, productParticles⟩ := reduced witnesses
  let product := physicalClusterProductTrajectory M boundary hd positive
    Lambda Gamma initial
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
    obtain ⟨line, rfl⟩ := (Identity.equivFin : M.molecule.data.incidence.Line ≃
      Fin M.molecule.data.incidence.lineCount).surjective particle
    exact (physicalClusterProductTrajectory_zero M boundary hd positive
      Lambda Gamma initial line).trans
        (chartLine initial line).symm
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d (chart initial)
  have targetProductZero : targetProduct 0 = targetInitial := by
    funext particle
    change product 0 ((finCongr deleted.deletion.lineCount_eq).symm particle) = _
    rw [productZero]
    rfl
  obtain ⟨actual, actualLabels, productHistory⟩ := selected targetProduct castReduction targetProductZero castLabels
  have actualGeometry := geometry (targetOld.trajectory targetInitial) actual
    (targetOld.trajectory_zero targetInitial) actualLabels
  have oldRead (time : ℝ≥0) (particle : Fin M.molecule.data.incidence.lineCount) :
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
      obtain ⟨completed, prefixGeometry, gate⟩ :=
        (allOGeometricGoverning_eq_true_iff deleted Identity.equivFin tau query
          (admissibleHistoryOfTrajectory oldCertificate.trajectory candidateRegular.admissible query) pair).mp enabled
      have queryRegular := oldCertificate.regularTrajectoryOn_of_notMem_exceptional outside query
      have finiteGate := finiteGate_of_counted_geometry deleted.deletion.lineCount_eq
        deleted.wellFormed targetLabels caps queryRegular prefixGeometry pair gate
      obtain ⟨cluster, first, second, pairEq⟩ := geometric_pair_in_original_cluster
        M boundary tau query
        (admissibleHistoryOfTrajectory oldCertificate.trajectory candidateRegular.admissible query) pair enabled
      have different : Identity.equivFin first ≠ Identity.equivFin second := by
        intro equal
        apply pair.2
        rw [pairEq, equal]
        exact Sym2.mk_isDiag_iff.mpr rfl
      let embedding := clusterParticleEmbedding M boundary cluster
      have displayed : pair = distinctParticlePair (embedding (Identity.equivFin first))
          (embedding (Identity.equivFin second)) (embedding.injective.ne different) := Subtype.ext pairEq
      rw [displayed] at finiteGate precollision ⊢
      exact reverse cluster (witnesses cluster) _ _ _ oldCertificate (Equiv.refl _)
        (by intro time bounded particle
            exact congrFun (trajectoryPrefixEquivalent_iff.mp sameProduct time bounded) particle)
        query before queryRegular (Identity.equivFin first) (Identity.equivFin second) different
        finiteGate precollision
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
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let deleted := (definition510PhysicalCreatedCanonicalCarrierBoundary target).clusters.globalDeletion
  have bounds : ∀ line : target.1.data.incidence.Line, target.1.labels line ∈ Finset.Icc 1 N := by
    intro line
    apply definition510Equation525PhysicalCreatedTarget_labels_subset target
    exact (target.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  have result := ae_canonicalClusterSupport_geometric_history M deleted bounds hd positive
    parameters.Lambda parameters.Gamma tau (definition510PhysicalCreatedCanonicalInputEquiv target d)
    (definition510PhysicalCreatedCanonicalInputEquiv_apply_line target d)
    (measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv target d).quasiMeasurePreserving
    (physicalCreated_deleted_componentCaps target deleted)
  rw [← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target bounds] at result
  exact result



end
end Boltzmann.HardSphere.Section5ActualAE.Topological
