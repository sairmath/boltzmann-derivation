module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary
public import Boltzmann.HardSphere.ExactPenroseEquation510PaperOrderFactorBoundary
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.HardSphere.AlexanderGlobalConstruction
public import Boltzmann.HardSphere.Section15ActualCollisionHistory
public import Boltzmann.Molecule.ComponentRestrictionAssociatedHistory
public import Boltzmann.Molecule.Definition73AllODeletionOriginalParticleCandidate
public import Boltzmann.Molecule.Definition73AlmostEverywhereAssembledReduction
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.Molecule.AssociatedReductionCollisionPair
public import Boltzmann.Molecule.AssociatedReductionOverlapPair
public import Boltzmann.Molecule.AssociatedReductionPieceTimeCell
public import Boltzmann.Molecule.ActualContactOInsertion

/-!
# Original extra contacts supply the actual O-insertion qualifications

The original whole-domain regular joint source produces its genuine mixed
associated reduction. Its actual bottom marginal pulls back the physical
initial-volume conull set of the existing finite all-O replay. That replay
supplies nongrazing and unique contact pairs on the same closed history;
it is not a comparison with the Gamma-truncated component evolution.

The component candidate is exactly the canonical reconstructed C assembly
of the original all-O transported state. A contact outside its original C
catalogue cannot occur at an original C clock: a simultaneous original
collision would restrict to a collision in that same candidate and hence
to an original catalogue entry. Original foresthood makes every old O join
different deleted clusters, whereas both extra-contact lines lie in the
one selected cluster. Unique contact pairs therefore also exclude O clocks.

Actual represented pieces give two literal original edges and their time
cells at q = time + the original origin. Clock separation gives upperStrict;
nongrazing gives the strict incoming sign and radius equation. The original
strict physical window gives the new atom's strict original layer window.
These are produced qualifications, not a target regularity, BODY, majorant,
prescribed-flow matching or integral premise. The signed residual estimate
and its complete original Q remain the subsequent consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualOriginalExtraContactInsertionQualifications

open Classical MeasureTheory Set Boltzmann.Molecule
open scoped NNReal InnerProductSpace

noncomputable section

private def origin {ell : ℕ} (tau : PositiveLayerWidth) : ℝ :=
  ((ell : ℝ) - 1) * (tau.1 : ℝ)

private def originNN {ell : ℕ} (tau : PositiveLayerWidth) : ℝ≥0 :=
  ((ell - 1 : ℕ) : ℝ≥0) * tau.1

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have allTwo : ∀ j : Fin 2, j = 0 ∨ j = 1 :=
    Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  exact allTwo i

private theorem originNN_coe {ell : ℕ} (positive : 1 ≤ ell)
    (tau : PositiveLayerWidth) : (originNN (ell := ell) tau : ℝ) = origin (ell := ell) tau := by
  simp only [originNN, origin, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub positive, Nat.cast_one]

private abbrev boundary {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) :=
  definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective

private abbrev clusterMolecule {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) :=
  (boundary M deleted bounds).clusters.molecule cluster

private def clusterState {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (clusterMolecule M deleted bounds cluster).data.incidence :=
  (definition57ExactClusterReconstructionData_realization M deleted cluster).pullbackAllEdgeRealAssociatedState
    (deleted.deletion.definition73RealAssociatedStateTransport state)

private def clusterShifted {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
  (definition73AllEdgeClockOriginMeasurableEquiv (origin (ell := ell) tau)).symm
    (clusterState M deleted bounds cluster state)

/-- The literal canonical C candidate used by the original BODY-failure
predecessor: actual all-O state transport, the same complete component
restriction, and the same inverse source-clock change. -/
def originalClusterContactCandidate {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    RawTrajectory d (clusterMolecule M deleted bounds cluster).data.incidence.lineCount :=
  let C := clusterMolecule M deleted bounds cluster
  let shifted := clusterShifted M deleted bounds cluster tau state
  C.wellFormed.linePathWellFormed.definition73AssembledTrajectory Identity.equivFin shifted.1 shifted.2

/-- The same original C-atom catalogue, retaining the literal pulled clock
and the unordered pair of the genuine two incoming presentation ports. -/
def OriginalClusterContactCatalogue {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (time : ℝ≥0)
    (pair : DistinctParticlePair (clusterMolecule M deleted bounds cluster).data.incidence.lineCount) : Prop :=
  let C := clusterMolecule M deleted bounds cluster
  let shifted := clusterShifted M deleted bounds cluster tau state
  let presentations := C.wellFormed.definition73AtomBranchPresentationFamily
  ∃ atom : C.data.incidence.CollisionAtom, shifted.2 atom.1 = (time : ℝ) ∧
    pair.1 = Sym2.mk
      (Identity.equivFin (C.data.incidence.lineOfEdge
        (C.data.incidence.portEdge (presentations atom.1).bottomFirst)))
      (Identity.equivFin (C.data.incidence.lineOfEdge
        (C.data.incidence.portEdge (presentations atom.1).bottomSecond)))

private def assembly {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    RawTrajectory d M.molecule.data.incidence.lineCount :=
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((M.molecule.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
  M.molecule.wellFormed.linePathWellFormed.definition73AssembledTrajectory
    Identity.equivFin shifted.1 shifted.2

private def physicalInitial {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Configuration d M.molecule.data.incidence.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (origin (ell := ell) tau)).symm
      (definition73BottomEndPhaseRestriction state.1))

private def clusterParticleEmbedding {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) :
    Fin (clusterMolecule M deleted bounds cluster).data.incidence.lineCount ↪
      Fin M.molecule.data.incidence.lineCount where
  toFun particle := Identity.equivFin
    (definition57ExactClusterSourceLine M deleted cluster (Identity.equivFin.symm particle))
  inj' := by
    intro first second equal
    apply Identity.equivFin.symm.injective
    exact definition57ExactClusterSourceLine_injective M deleted cluster
      (Identity.equivFin.injective equal)

private theorem sourceLine_cluster {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule)
    (line : (clusterMolecule M deleted bounds cluster).data.incidence.Line) :
    definition57ExactClusterOfLine M.molecule
      (definition57ExactClusterSourceLine M deleted cluster line) = cluster := by
  let realizes := (boundary M deleted bounds).clusters.realizes cluster
  have same : (realizes.lineEquiv line).1 = definition57ExactClusterSourceLine M deleted cluster line := by
    apply deleted.deletion.lineEquiv.injective
    calc
      _ = (realizes.targetLineEquiv line).1 := (realizes.targetLineEquiv_source line).symm
      _ = ((definition57ExactClusterReconstructionData_realization M deleted cluster).lineEquiv.symm line).1 := rfl
      _ = _ := (deleted.deletion.lineEquiv.apply_symm_apply _).symm
  exact same ▸ (realizes.lineEquiv line).2

private theorem edge_cluster_of_sourceLine {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (edge : M.molecule.data.incidence.Edge) :
    definition57ExactClusterOfEdge M.molecule edge =
      definition57ExactClusterOfLine M.molecule (M.molecule.data.incidence.lineOfEdge edge) := by
  apply M.molecule.data.incidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq
    M.molecule.wellFormed.linePathWellFormed
  exact (M.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _).symm

private theorem assembly_horizon {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : ℝ≥0) : associatedTransportTime M.molecule.data tau = tau := by
  simp only [associatedTransportTime, associatedLayerCount, M.lowestLayer_eq, M.highestLayer_eq,
    Nat.sub_self, zero_add, Nat.cast_one, one_mul]

private theorem clusterState_regular_domain_injective {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau)
    (distinct : Function.Injective state.2) :
    let C := clusterMolecule M deleted bounds cluster
    let pulled := clusterState M deleted bounds cluster state
    (∀ atom, pulled ∈ (C.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) ∧
      pulled.2 ∈ definition73RealAssociatedTimeDomain C.data.layers tau ∧ Function.Injective pulled.2 := by
  let restriction := definition57ExactClusterReconstructionData_realization M deleted cluster
  let transported := deleted.deletion.definition73RealAssociatedStateTransport state
  let targetPresentations := deleted.wellFormed.definition73AtomBranchPresentationFamily
  have targetRegular := deleted.deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    presentations epsilon state regular targetPresentations
  have targetDomain := deleted.deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    tau state domain
  have targetTime (atom : deleted.target.incidence.Atom) :
      transported.2 atom = state.2
        (deleted.deletion.cAtomEquiv.symm ⟨atom, deleted.isCMolecule atom⟩).1 := by
    have read := deleted.deletion.definition73RealAssociatedStateTransport_clockOrigin_symm_atomTime
      (d := d) 0 state atom
    change transported.2 atom - 0 = state.2
      (deleted.deletion.cAtomEquiv.symm ⟨atom, deleted.isCMolecule atom⟩).1 - 0 at read
    simpa only [sub_zero] using read
  have targetDistinct : Function.Injective transported.2 := by
    intro first second equal
    have decoded : (deleted.deletion.cAtomEquiv.symm ⟨first, deleted.isCMolecule first⟩).1 =
        (deleted.deletion.cAtomEquiv.symm ⟨second, deleted.isCMolecule second⟩).1 :=
      distinct ((targetTime first).symm.trans (equal.trans (targetTime second)))
    exact congrArg Subtype.val (deleted.deletion.cAtomEquiv.symm.injective (Subtype.ext decoded))
  refine ⟨?_, restriction.pullbackRealAtomTimes_mem_realAssociatedTimeDomain tau transported.2 targetDomain, ?_⟩
  · intro atom
    exact (restriction.definition73RegularContactStateSet_pullback_iff
      ((clusterMolecule M deleted bounds cluster).wellFormed.definition73AtomBranchPresentationFamily atom)
      (targetPresentations (restriction.atomEquiv.symm atom).1) transported epsilon).mpr (targetRegular _)
  · intro first second equal
    exact restriction.atomEquiv.symm.injective (Subtype.ext (targetDistinct equal))

private theorem candidate_closed_reader {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau)
    (query : ℝ≥0) (particle : Fin (clusterMolecule M deleted bounds cluster).data.incidence.lineCount) :
    originalClusterContactCandidate M deleted bounds cluster tau state query particle =
      assembly M tau state query (clusterParticleEmbedding M deleted bounds cluster particle) := by
  let restriction := definition57ExactClusterReconstructionData_realization M deleted cluster
  let transported := deleted.deletion.definition73RealAssociatedStateTransport state
  let sourceLabels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  let line : (clusterMolecule M deleted bounds cluster).data.incidence.Line :=
    Identity.equivFin.symm particle
  let sourceLine := definition57ExactClusterSourceLine M deleted cluster line
  have decoded : (restriction.lineEquiv.symm line).1 = deleted.deletion.lineEquiv sourceLine := by
    exact (deleted.deletion.lineEquiv.apply_symm_apply _).symm
  have targetOrder := deleted.deletion.strictParentOrder_definition73RealAssociatedStateTransport state domain.2
  have deletedRead := deleted.deletion.definition73LocalClockAssembledTrajectory_eq
    Identity.equivFin presentations tau state regular domain
  rw [M.lowestLayer_eq] at deletedRead
  have localRead := restriction.pullbackAllEdgeRealAssociatedState_localHistory
    transported targetOrder sourceLabels Identity.equivFin (originNN (ell := ell) tau) query line
  dsimp only at localRead
  rw [originNN_coe M.layer_positive tau, decoded, AllODeletion.transportNormalizedLineLabeling_apply] at localRead
  have originalRead := congrFun (congrFun deletedRead query) (Identity.equivFin sourceLine)
  have chain := localRead.trans originalRead
  simp only [originalClusterContactCandidate, clusterShifted, clusterState,
    assembly, M.lowestLayer_eq, origin, clusterParticleEmbedding]
  exact chain

private theorem bottom_clock_preserving {raw : RawIncidence} {d : ℕ} (clockOrigin : ℝ) :
    MeasurePreserving (definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) clockOrigin)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d raw)) volume := by
  have law := measurePreserving_definition73BottomClockOriginMeasurableEquiv
    (M := raw) (d := d) clockOrigin
  have same : Fintype.ofFinite raw.BottomEnd = Subtype.fintype raw.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem physicalInitial_quasiMeasurePreserving {ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (tau : PositiveLayerWidth)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (physicalInitial M (d := d) tau)
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}) volume := by
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let bottom := fun state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence =>
    definition73BottomEndPhaseRestriction state.1
  have measurableDomain : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers tau).preimage measurable_snd
  have law := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    M.molecule.wellFormed.linePathWellFormed presentations epsilon domain measurableDomain
  have same : Fintype.ofFinite M.molecule.data.incidence.BottomEnd =
      Subtype.fintype M.molecule.data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at law
  have bottomQMP : MeasureTheory.QuasiMeasurePreserving bottom (joint.restrict domain) volume := by
    refine ⟨measurable_definition73BottomEndPhaseRestriction.comp measurable_fst, ?_⟩
    rw [law]
    exact Measure.absolutelyContinuous_restrict
  let chart := (definition73BottomClockOriginMeasurableEquiv
    (M := M.molecule.data.incidence) (d := d) (origin (ell := ell) tau)).symm.trans
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d)
  have preserving : MeasurePreserving chart volume volume :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) M.molecule.wellFormed.lineEndWellFormed Identity.equivFin).comp
      ((bottom_clock_preserving (raw := M.molecule.data.incidence) (d := d)
        (origin (ell := ell) tau)).symm (definition73BottomClockOriginMeasurableEquiv (origin (ell := ell) tau)))
  exact preserving.quasiMeasurePreserving.comp bottomQMP

private theorem ae_any_originalReduction_contactRegular {ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization) :
    ∀ᵐ initial : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d M.molecule.data.incidence.lineCount)
        (r : AssociatedTopologicalReduction M.molecule.data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = Identity.equivFin →
        ∀ query ≤ tau.1,
          HasNoGrazingContact epsilon (gamma query) ∧ HasUniqueContactPair epsilon (gamma query) := by
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest Identity.equivFin presentations schedule]
    with initial selectedHistory
  intro gamma r initialized named query bounded
  obtain ⟨outside, _actual, _actualNamed, _domain, same⟩ := selectedHistory gamma r initialized named
  let labels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning labels)
  let input := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  obtain ⟨certificate, nongrazing, unique, _bound⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd positive (section5CausalReplayGoverning labels) input outside
  have selected : realization.trajectory input = certificate.trajectory :=
    (realization.extendTrajectory_eq_certificate _ outside).trans
      (realization.trajectory_unique input outside certificate).symm
  let particles := finCongr deleted.deletion.lineCount_eq
  have read (particle : Fin M.molecule.data.incidence.lineCount) :
      certificate.trajectory query (particles particle) = gamma query particle := by
    have original := same query ((assembly_horizon M tau.1).symm ▸ bounded) particle
    change realization.trajectory input query (particles particle) = gamma query particle at original
    rw [selected] at original
    exact original
  constructor
  · intro first second active
    have mappedActive : ActiveContact epsilon (certificate.trajectory query)
        (particles first) (particles second) := by
      refine ⟨particles.injective.ne active.1, ?_⟩
      simpa only [read] using active.2
    have nonzero := nongrazing query mappedActive
    simpa only [contactNormalVelocityScalar, read] using nonzero
  · intro first second third fourth different otherDifferent contact otherContact
    have result := unique query (particles first) (particles second) (particles third) (particles fourth)
      (particles.injective.ne different) (particles.injective.ne otherDifferent)
      (by simpa only [read] using contact) (by simpa only [read] using otherContact)
    rcases result with direct | swapped
    · exact Or.inl ⟨particles.injective direct.1, particles.injective direct.2⟩
    · exact Or.inr ⟨particles.injective swapped.1, particles.injective swapped.2⟩

private theorem strictContact_of_readers {d K : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (configuration : Configuration d K) (first second : Fin K) (different : first ≠ second)
    (phases : PhasePoint d × PhasePoint d) (clock : ℝ)
    (firstRead : configuration first = Kinetic.freeTransport clock phases.1)
    (secondRead : configuration second = Kinetic.freeTransport clock phases.2)
    (contact : Precollisional epsilon (configuration first) (configuration second))
    (nongrazing : HasNoGrazingContact epsilon configuration) :
    clock ∈ definition73IncomingTimes (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) ∧
      ‖phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2)‖ = epsilon := by
  obtain ⟨normal, pre⟩ := contact
  have scalarNonzero := nongrazing ⟨different, contactAtNormal_dist positive.le pre.1⟩
  have coefficientNonzero :=
    (contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero positive
      configuration first second normal pre.1).not.mp scalarNonzero
  have scalarNegative : contactNormalVelocityScalar configuration first second < 0 := by
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient configuration first second normal pre.1]
    exact mul_neg_of_pos_of_neg positive (lt_of_le_of_ne pre.2 coefficientNonzero)
  have relative : phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2) = epsilon • normal := by
    have equation := pre.1.1
    rw [firstRead, secondRead] at equation
    calc
      _ = (phases.1.1 + clock • phases.1.2) - (phases.2.1 + clock • phases.2.2) := by module
      _ = _ := equation
  constructor
  · rw [contactNormalVelocityScalar, firstRead, secondRead] at scalarNegative
    change ⟪phases.1.2 - phases.2.2,
      (phases.1.1 + clock • phases.1.2) - (phases.2.1 + clock • phases.2.2)⟫_ℝ < 0 at scalarNegative
    change ⟪phases.1.2 - phases.2.2, phases.1.1 - phases.2.1 + clock • (phases.1.2 - phases.2.2)⟫_ℝ < 0
    convert scalarNegative using 2
    module
  · rw [relative, norm_smul, pre.1.2, mul_one, Real.norm_eq_abs, abs_of_pos positive]

private theorem bottom_port_clusters_ne {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (forest : Definition57ExactClusterGraphIsForest M.molecule)
    {atom : M.molecule.data.incidence.Atom}
    (presentation : M.molecule.data.incidence.Definition73AtomBranchPresentation atom)
    (overlap : M.molecule.data.incidence.atomKind atom = .O) :
    definition57ExactClusterOfEdge M.molecule
        (M.molecule.data.incidence.portEdge presentation.bottomFirst) ≠
      definition57ExactClusterOfEdge M.molecule
        (M.molecule.data.incidence.portEdge presentation.bottomSecond) := by
  let ports : M.molecule.data.incidence.BottomPortPair atom :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  let layerAtom := M.layerOAtom ⟨atom, overlap⟩
  obtain ⟨first, second, distinct, pair⟩ :=
    definition57ExactEveryOAtomCrossesDeletedClusters_of_forest M forest layerAtom
  have selected := definition57ExactOAtomClusterEdgePair_eq_pair M layerAtom ports
  have owners := congrArg
    (Sym2.map (fun endpoint : Definition57ExactClusterEdge M => endpoint.1))
    (selected.symm.trans pair)
  simp only [Sym2.map_mk] at owners
  rcases Sym2.eq_iff.mp owners with direct | swapped
  · intro equal
    exact distinct (direct.1.symm.trans (equal.trans direct.2))
  · intro equal
    exact distinct (swapped.2.symm.trans (equal.symm.trans swapped.1))

private theorem catalogue_of_candidate_collision {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau)
    (injective : Function.Injective state.2)
    (time : ℝ≥0) (bounded : time ≤ tau.1)
    (pair : DistinctParticlePair (clusterMolecule M deleted bounds cluster).data.incidence.lineCount)
    (first second : Fin (clusterMolecule M deleted bounds cluster).data.incidence.lineCount)
    (normal : Velocity d) (pairRead : pair.1 = Sym2.mk first second)
    (collision : CollisionAtPair epsilon
      (originalClusterContactCandidate M deleted bounds cluster tau state) time first second normal) :
    OriginalClusterContactCatalogue M deleted bounds cluster tau state time pair := by
  let C := clusterMolecule M deleted bounds cluster
  let pulled := clusterState M deleted bounds cluster state
  let localPresentations := C.wellFormed.definition73AtomBranchPresentationFamily
  obtain ⟨localRegular, localDomain, localInjective⟩ :=
    clusterState_regular_domain_injective M deleted bounds cluster tau epsilon presentations
      state regular domain injective
  have lowest : 1 ≤ C.data.layers.bounds.ellLo := by
    rw [C.lowestLayer_eq]
    exact C.layer_positive
  let reduction := C.wellFormed.definition73AssembledGeneralAssociatedReduction
    hd lowest Identity.equivFin localPresentations tau positive pulled
      localRegular localDomain localInjective
  have originRead : ((C.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) =
      origin (ell := ell) tau := by rw [C.lowestLayer_eq]; rfl
  let delta : RawTrajectory d C.data.incidence.lineCount :=
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((C.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm pulled
    C.wellFormed.linePathWellFormed.definition73AssembledTrajectory
      Identity.equivFin shifted.1 shifted.2
  let actual : AssociatedTopologicalReduction C.data epsilon delta tau.1 := reduction
  have candidateRead : delta = originalClusterContactCandidate M deleted bounds cluster tau state := by
    simp only [delta, originalClusterContactCandidate, clusterShifted, originRead, pulled]
  have localCollision : CollisionAtPair epsilon delta time first second normal := by
    rw [candidateRead]
    exact collision
  have named : actual.lineParticleEquiv = Identity.equivFin := by
    have original := C.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      hd lowest Identity.equivFin localPresentations tau positive pulled
        localRegular localDomain localInjective
    exact original
  let event : CollisionOccurrenceOn epsilon delta
      (associatedTransportTime C.data tau.1) :=
    ⟨time, ⟨zero_le, (C.associatedTransportTime_eq tau.1).symm ▸ bounded⟩,
      first, second, normal, localCollision⟩
  let atom := actual.events.collisionEquiv.symm event
  have clock : actual.events.eventTime atom.1 = time := by
    rw [actual.events.collision_time]
    exact congrArg CollisionOccurrenceOn.time (actual.events.collisionEquiv.apply_symm_apply event)
  have originalClock : (actual.events.eventTime atom.1 : ℝ) =
      (clusterShifted M deleted bounds cluster tau state).2 atom.1 := by
    have read := C.wellFormed.definition73AssembledGeneralAssociatedReduction_eventTime
      hd lowest Identity.equivFin localPresentations tau positive pulled
        localRegular localDomain localInjective atom.1
    change (actual.events.eventTime atom.1 : ℝ) =
      pulled.2 atom.1 - ((C.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) at read
    rw [originRead] at read
    change (actual.events.eventTime atom.1 : ℝ) =
      (clusterState M deleted bounds cluster state).2 atom.1 - origin (ell := ell) tau
    exact read
  obtain ⟨atomNormal, atomCollision⟩ :=
    actual.exists_collisionAtPair_incomingPieceParticles (localPresentations atom.1) atom.2
  rw [actual.segmentPiece_particle_eq_lineParticle,
    actual.segmentPiece_particle_eq_lineParticle,
    ← actual.lineParticleEquiv_apply, ← actual.lineParticleEquiv_apply, named,
    clock] at atomCollision
  refine ⟨atom, originalClock.symm.trans (congrArg (fun query : ℝ≥0 => (query : ℝ)) clock), ?_⟩
  rw [pairRead]
  rcases localCollision.eq_or_swap atomCollision with direct | swapped
  · exact congrArg₂ Sym2.mk direct.1 direct.2
  · rw [swapped.1, swapped.2, Sym2.eq_swap]

private theorem extra_contact_ne_original_eventTime {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (forest : Definition57ExactClusterGraphIsForest M.molecule)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau)
    (injective : Function.Injective state.2)
    (r : AssociatedTopologicalReduction M.molecule.data epsilon (assembly M tau state) tau.1)
    (named : r.lineParticleEquiv = Identity.equivFin)
    (time : ℝ≥0) (bounded : time ≤ tau.1)
    (pair : DistinctParticlePair (clusterMolecule M deleted bounds cluster).data.incidence.lineCount)
    (first second : Fin (clusterMolecule M deleted bounds cluster).data.incidence.lineCount)
    (normal : Velocity d) (pairRead : pair.1 = Sym2.mk first second)
    (pre : PrecollisionalAt epsilon
      (originalClusterContactCandidate M deleted bounds cluster tau state) time first second normal)
    (missing : ¬ OriginalClusterContactCatalogue M deleted bounds cluster tau state time pair)
    (unique : HasUniqueContactPair epsilon (assembly M tau state time))
    (atom : M.molecule.data.incidence.Atom) : time ≠ r.events.eventTime atom := by
  let embedding := clusterParticleEmbedding M deleted bounds cluster
  have same : originalClusterContactCandidate M deleted bounds cluster tau state =
      Section15.subsystemTrajectory (assembly M tau state) embedding := by
    funext query particle
    exact candidate_closed_reader M deleted bounds cluster tau epsilon presentations
      state regular domain query particle
  have globalPre : PrecollisionalAt epsilon (assembly M tau state) time
      (embedding first) (embedding second) normal := by
    refine ⟨embedding.injective.ne pre.1, ?_⟩
    have firstRead := candidate_closed_reader M deleted bounds cluster tau epsilon presentations
      state regular domain time first
    have secondRead := candidate_closed_reader M deleted bounds cluster tau epsilon presentations
      state regular domain time second
    simpa only [PrecollisionalAtNormal, firstRead, secondRead] using pre.2
  have sourceOwner
      (particle : Fin (clusterMolecule M deleted bounds cluster).data.incidence.lineCount) :
      definition57ExactClusterOfLine M.molecule
      (Identity.equivFin.symm (embedding particle)) = cluster := by
    change definition57ExactClusterOfLine M.molecule
      (Identity.equivFin.symm (Identity.equivFin
        (definition57ExactClusterSourceLine M deleted cluster (Identity.equivFin.symm particle)))) = cluster
    rw [Equiv.symm_apply_apply]
    exact sourceLine_cluster M deleted bounds cluster (Identity.equivFin.symm particle)
  intro clock
  let presentation := presentations atom
  let firstEdge := M.molecule.data.incidence.portEdge presentation.bottomFirst
  let secondEdge := M.molecule.data.incidence.portEdge presentation.bottomSecond
  cases kind : M.molecule.data.incidence.atomKind atom with
  | C =>
      obtain ⟨atomNormal, atomCollision⟩ := r.exists_collisionAtPair_incomingPieceParticles presentation kind
      rw [r.segmentPiece_particle_eq_lineParticle, r.segmentPiece_particle_eq_lineParticle,
        ← r.lineParticleEquiv_apply, ← r.lineParticleEquiv_apply, named, ← clock] at atomCollision
      have pairs := unique _ _ _ _ globalPre.1 atomCollision.precollisional.1
        (contactAtNormal_dist positive.le globalPre.2.1)
        (contactAtNormal_dist positive.le atomCollision.precollisional.2.1)
      have mappedCollision : ∃ omega : Velocity d,
          CollisionAtPair epsilon (assembly M tau state) time (embedding first) (embedding second) omega := by
        rcases pairs with direct | swapped
        · refine ⟨atomNormal, ?_⟩
          simpa only [direct.1, direct.2] using atomCollision
        · refine ⟨-atomNormal, ?_⟩
          simpa only [swapped.1, swapped.2] using atomCollision.swap
      obtain ⟨omega, collision⟩ := mappedCollision
      have localCollision := Section15.collisionAtPair_restrict_subsystem embedding collision
      rw [← same] at localCollision
      exact missing (catalogue_of_candidate_collision M deleted bounds cluster hd positive tau
        presentations state regular domain injective time bounded pair first second omega pairRead localCollision)
  | O =>
      obtain ⟨atomNormal, atomOverlap⟩ := r.exists_overlapAtPair_incomingPieceParticles presentation kind
      rw [r.segmentPiece_particle_eq_lineParticle, r.segmentPiece_particle_eq_lineParticle,
        ← r.lineParticleEquiv_apply, ← r.lineParticleEquiv_apply, named, ← clock] at atomOverlap
      have pairs := unique _ _ _ _ globalPre.1 atomOverlap.precollisional.1
        (contactAtNormal_dist positive.le globalPre.2.1)
        (contactAtNormal_dist positive.le atomOverlap.precollisional.2.1)
      apply bottom_port_clusters_ne M forest presentation kind
      rw [edge_cluster_of_sourceLine M firstEdge, edge_cluster_of_sourceLine M secondEdge]
      rcases pairs with direct | swapped
      · have firstOwner := sourceOwner first
        have secondOwner := sourceOwner second
        rw [direct.1, Equiv.symm_apply_apply] at firstOwner
        rw [direct.2, Equiv.symm_apply_apply] at secondOwner
        exact firstOwner.trans secondOwner.symm
      · have firstOwner := sourceOwner first
        have secondOwner := sourceOwner second
        rw [swapped.1, Equiv.symm_apply_apply] at firstOwner
        rw [swapped.2, Equiv.symm_apply_apply] at secondOwner
        exact secondOwner.trans firstOwner.symm

private theorem original_edge_at_particle {ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) {epsilon : ℝ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (r : AssociatedTopologicalReduction M.molecule.data epsilon (assembly M tau state) tau.1)
    (named : r.lineParticleEquiv = Identity.equivFin)
    (particle : Fin M.molecule.data.incidence.lineCount) (time : ℝ≥0) (bounded : time ≤ tau.1) :
    ∃ edge : M.molecule.data.incidence.Edge,
      Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge) = particle ∧
      time ∈ (r.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.times ∧
      time ∈ definition73EdgeTimeCell (fun atom => (r.events.eventTime atom : ℝ)) edge := by
  obtain ⟨piece, properties, _unique⟩ := existsUnique_maximalTrajectoryLinearPiece_through_time
    (assembly M tau state) (associatedTransportTime M.molecule.data tau.1) particle time
    ((assembly_horizon M tau.1).symm ▸ bounded)
  obtain ⟨segment, represented⟩ := r.segmentPieceEquiv.surjective piece
  have member : time ∈ (r.segmentPieceEquiv segment).1.times := by
    rw [represented]
    exact properties.2
  obtain ⟨edge, edgeMember, cell⟩ :=
    r.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece segment time member
  have canonical : M.molecule.data.incidence.maximalOvSegmentOf edge = segment :=
    (M.molecule.data.incidence.eq_maximalOvSegmentOf_of_mem segment edgeMember).symm
  refine ⟨edge, ?_, ?_, cell⟩
  · rw [← named, r.lineParticleEquiv_apply, ← r.segmentPiece_particle_eq_lineParticle,
      canonical, represented]
    exact properties.1
  · simpa only [canonical] using member

/-- The insertion time in the same original absolute clock. No clock is
changed independently of its original associated edge phases. -/
def originalExtraContactClock {ell : ℕ} (tau : PositiveLayerWidth) (time : ℝ≥0) : ℝ≥0 :=
  time + ((ell - 1 : ℕ) : ℝ≥0) * tau.1

/-- Qualifications for the registered actual O factory, all on the two
literal original edges. The physical unordered pair is the same embedded
component pair; all old clocks are avoided, not merely the two endpoints.
The strict sign and radius use the original absolute-clock phases. -/
def OriginalExtraContactInsertionQualifications {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (time : ℝ≥0)
    (pair : DistinctParticlePair (clusterMolecule M deleted bounds cluster).data.incidence.lineCount) : Prop :=
  let q := originalExtraContactClock (ell := ell) tau time
  ∃ edges : Fin 2 → M.molecule.data.incidence.Edge,
    edges 0 ≠ edges 1 ∧
    M.molecule.data.incidence.lineOfEdge (edges 0) ≠ M.molecule.data.incidence.lineOfEdge (edges 1) ∧
    (∀ i, definition57ExactClusterOfEdge M.molecule (edges i) = cluster) ∧
    Sym2.mk (Identity.equivFin (M.molecule.data.incidence.lineOfEdge (edges 0)))
        (Identity.equivFin (M.molecule.data.incidence.lineOfEdge (edges 1))) =
      Sym2.map (fun particle => Identity.equivFin
        (definition57ExactClusterSourceLine M deleted cluster (Identity.equivFin.symm particle))) pair.1 ∧
    (∀ i, q ∈ definition73EdgeTimeCell state.2 (edges i)) ∧
    (∀ atom, (q : ℝ) ≠ state.2 atom) ∧
    (∀ i atom, M.molecule.data.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
      (q : ℝ) < state.2 atom) ∧
    ActualContactOInsertion.FiniteInsertable edges ∧
    (q : ℝ) ∈ definition73IncomingTimes
      ((state.1 (edges 0)).1 - (state.1 (edges 1)).1)
      ((state.1 (edges 0)).2 - (state.1 (edges 1)).2) ∧
    ‖(state.1 (edges 0)).1 - (state.1 (edges 1)).1 + (q : ℝ) •
      ((state.1 (edges 0)).2 - (state.1 (edges 1)).2)‖ = epsilon ∧
    ((((M.molecule.data.layers.bounds.top).1 : ℝ) - 1) * (tau.1 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < ((M.molecule.data.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ))

private theorem qualifications_of_contact {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (forest : Definition57ExactClusterGraphIsForest M.molecule)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau)
    (injective : Function.Injective state.2)
    (time : ℝ≥0) (afterZero : 0 < time) (before : time < tau.1)
    (pair : DistinctParticlePair (clusterMolecule M deleted bounds cluster).data.incidence.lineCount)
    (precollision : ParticlePairPrecollisionalAt epsilon
      (originalClusterContactCandidate M deleted bounds cluster tau state) time pair)
    (missing : ¬ OriginalClusterContactCatalogue M deleted bounds cluster tau state time pair)
    (contactRegular : HasNoGrazingContact epsilon (assembly M tau state time) ∧
      HasUniqueContactPair epsilon (assembly M tau state time)) :
    OriginalExtraContactInsertionQualifications M deleted bounds cluster epsilon tau state time pair := by
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  let r : AssociatedTopologicalReduction M.molecule.data epsilon (assembly M tau state) tau.1 :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction
      hd lowest Identity.equivFin presentations tau positive state regular domain injective
  have named : r.lineParticleEquiv = Identity.equivFin :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      hd lowest Identity.equivFin presentations tau positive state regular domain injective
  have phases : r.absoluteClockEdgePhase = state.1 :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
      hd lowest Identity.equivFin presentations tau positive state regular domain injective
  have clocks : r.absoluteClockAtomTimes = state.2 :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
      hd lowest Identity.equivFin presentations tau positive state regular domain injective
  have sourceOrigin : r.realClockOrigin = origin (ell := ell) tau := by
    change ((M.molecule.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) = _
    rw [M.lowestLayer_eq]
    rfl
  let q := originalExtraContactClock (ell := ell) tau time
  have clockRead : (q : ℝ) = (time : ℝ) + r.realClockOrigin := by
    change (time : ℝ) + (originNN (ell := ell) tau : ℝ) = (time : ℝ) + r.realClockOrigin
    rw [originNN_coe M.layer_positive tau, sourceOrigin]
  obtain ⟨first, second, normal, pairRead, pre⟩ := precollision
  let embedding := clusterParticleEmbedding M deleted bounds cluster
  have different : embedding first ≠ embedding second := embedding.injective.ne pre.1
  have globalPre : PrecollisionalAt epsilon (assembly M tau state) time
      (embedding first) (embedding second) normal := by
    refine ⟨different, ?_⟩
    have firstRead := candidate_closed_reader M deleted bounds cluster tau epsilon presentations
      state regular domain time first
    have secondRead := candidate_closed_reader M deleted bounds cluster tau epsilon presentations
      state regular domain time second
    simpa only [PrecollisionalAtNormal, firstRead, secondRead] using pre.2
  have eventSeparated : ∀ atom, time ≠ r.events.eventTime atom :=
    extra_contact_ne_original_eventTime M deleted forest bounds cluster hd positive tau
      presentations state regular domain injective r named time before.le pair first second normal
        pairRead pre missing contactRegular.2
  obtain ⟨firstEdge, firstOwner, firstMember, firstCell⟩ :=
    original_edge_at_particle M tau state r named (embedding first) time before.le
  obtain ⟨secondEdge, secondOwner, secondMember, secondCell⟩ :=
    original_edge_at_particle M tau state r named (embedding second) time before.le
  let edges : Fin 2 → M.molecule.data.incidence.Edge := ![firstEdge, secondEdge]
  have lineDistinct : M.molecule.data.incidence.lineOfEdge firstEdge ≠
      M.molecule.data.incidence.lineOfEdge secondEdge := by
    intro same
    apply different
    exact firstOwner.symm.trans ((congrArg Identity.equivFin same).trans secondOwner)
  have edgeDistinct : firstEdge ≠ secondEdge := by
    intro same
    exact lineDistinct (congrArg M.molecule.data.incidence.lineOfEdge same)
  have edgeOwners : ∀ i, definition57ExactClusterOfEdge M.molecule (edges i) = cluster := by
    intro i
    rcases fin_two_cases i with rfl | rfl
    · change definition57ExactClusterOfEdge M.molecule firstEdge = cluster
      rw [edge_cluster_of_sourceLine M firstEdge]
      have owner : M.molecule.data.incidence.lineOfEdge firstEdge =
          definition57ExactClusterSourceLine M deleted cluster (Identity.equivFin.symm first) :=
        Identity.equivFin.injective firstOwner
      rw [owner]
      exact sourceLine_cluster M deleted bounds cluster (Identity.equivFin.symm first)
    · change definition57ExactClusterOfEdge M.molecule secondEdge = cluster
      rw [edge_cluster_of_sourceLine M secondEdge]
      have owner : M.molecule.data.incidence.lineOfEdge secondEdge =
          definition57ExactClusterSourceLine M deleted cluster (Identity.equivFin.symm second) :=
        Identity.equivFin.injective secondOwner
      rw [owner]
      exact sourceLine_cluster M deleted bounds cluster (Identity.equivFin.symm second)
  have cells : ∀ i, q ∈ definition73EdgeTimeCell state.2 (edges i) := by
    intro i
    have localCell : time ∈ definition73EdgeTimeCell
        (fun atom => (r.events.eventTime atom : ℝ)) (edges i) := by
      rcases fin_two_cases i with rfl | rfl
      · exact firstCell
      · exact secondCell
    constructor
    · intro atom incident
      have boundary := localCell.1 atom incident
      have atomClock := congrFun clocks atom
      change (r.events.eventTime atom : ℝ) + r.realClockOrigin = state.2 atom at atomClock
      rw [clockRead, ← atomClock]
      simpa only [add_comm] using add_lt_add_right boundary r.realClockOrigin
    · intro atom incident
      have boundary := localCell.2 atom incident
      have atomClock := congrFun clocks atom
      change (r.events.eventTime atom : ℝ) + r.realClockOrigin = state.2 atom at atomClock
      rw [clockRead, ← atomClock]
      simpa only [add_comm] using add_le_add_right boundary r.realClockOrigin
  have separated : ∀ atom, (q : ℝ) ≠ state.2 atom := by
    intro atom equal
    apply eventSeparated atom
    apply NNReal.coe_injective
    have atomClock := congrFun clocks atom
    change (r.events.eventTime atom : ℝ) + r.realClockOrigin = state.2 atom at atomClock
    rw [clockRead] at equal
    exact add_right_cancel (equal.trans atomClock.symm)
  have upperStrict := ActualContactOInsertion.upperStrict_of_cells_of_ne
    M.molecule.data edges state.2 q cells (fun _ atom _ => separated atom)
  have firstRead : assembly M tau state time (embedding first) =
      Kinetic.freeTransport (q : ℝ) (state.1 firstEdge) := by
    have read := r.eq_freeTransport_absoluteClockEdgePhase_of_mem firstEdge firstMember
    rw [r.segmentPiece_particle_eq_lineParticle, ← r.lineParticleEquiv_apply, named,
      firstOwner, phases, ← clockRead] at read
    exact read
  have secondRead : assembly M tau state time (embedding second) =
      Kinetic.freeTransport (q : ℝ) (state.1 secondEdge) := by
    have read := r.eq_freeTransport_absoluteClockEdgePhase_of_mem secondEdge secondMember
    rw [r.segmentPiece_particle_eq_lineParticle, ← r.lineParticleEquiv_apply, named,
      secondOwner, phases, ← clockRead] at read
    exact read
  have strictContact := strictContact_of_readers positive (assembly M tau state time)
    (embedding first) (embedding second) different (state.1 firstEdge, state.1 secondEdge)
      (q : ℝ) firstRead secondRead ⟨normal, globalPre.2⟩ contactRegular.1
  have newWindow : (((M.molecule.data.layers.bounds.top).1 : ℝ) - 1) * (tau.1 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < ((M.molecule.data.layers.bounds.top).1 : ℝ) * (tau.1 : ℝ) := by
    change ((M.molecule.data.layers.bounds.ellHi : ℝ) - 1) * (tau.1 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (M.molecule.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    rw [M.highestLayer_eq, clockRead, sourceOrigin]
    have afterReal := NNReal.coe_lt_coe.mpr afterZero
    have beforeReal := NNReal.coe_lt_coe.mpr before
    change 0 < (time : ℝ) at afterReal
    dsimp only [origin]
    constructor <;> nlinarith
  refine ⟨edges, edgeDistinct, lineDistinct, edgeOwners, ?_, cells, separated, upperStrict,
    ActualContactOInsertion.finiteInsertable_of_common_cells domain cells,
    strictContact.1, strictContact.2, newWindow⟩
  change Sym2.mk (Identity.equivFin (M.molecule.data.incidence.lineOfEdge firstEdge))
      (Identity.equivFin (M.molecule.data.incidence.lineOfEdge secondEdge)) = Sym2.map embedding pair.1
  rw [firstOwner, secondOwner, pairRead]
  exact (Sym2.map_mk embedding first second).symm

/-- On the original whole-domain regular joint source, before choosing any
cluster, query or physical pair, every strict interior uncatalogued contact
of the literal reconstructed C candidate produces the registered actual
O-insertion qualifications on original M. The retained regular source,
whole domain and old-clock injectivity are produced on the same AE set.

The forest condition is the actual Definition-5.7/Definition-3.20 T-source
qualification. No component BODY, Gamma-flow agreement, new regularity,
contact cover, majorant or integral bound is a premise or conclusion. -/
theorem ae_originalTforest_extraContact_insertionQualifications
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (forest : Definition57ExactClusterGraphIsForest M.molecule)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence
      ∂((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}),
      (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau ∧
      Function.Injective state.2 ∧
      ∀ (cluster : Definition57ExactCluster M.molecule) (time : ℝ≥0)
        (pair : DistinctParticlePair (clusterMolecule M deleted bounds cluster).data.incidence.lineCount),
        0 < time → time < tau.1 →
        ParticlePairPrecollisionalAt epsilon
          (originalClusterContactCandidate M deleted bounds cluster tau state) time pair →
        ¬ OriginalClusterContactCatalogue M deleted bounds cluster tau state time pair →
        OriginalExtraContactInsertionQualifications M deleted bounds cluster epsilon tau state time pair := by
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  have measurableDomain : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers tau).preimage measurable_snd
  have regularAE : ∀ᵐ state ∂joint.restrict domain,
      ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    ae_restrict_of_ae (schedule.ae_definition73ScheduledRegularJointMeasure_contact
      M.molecule.wellFormed.linePathWellFormed presentations epsilon)
  have distinctAE : ∀ᵐ state ∂joint.restrict domain, Function.Injective state.2 := by
    rw [ae_restrict_iff' measurableDomain, ae_iff]
    simpa only [domain, Set.mem_ofPred_eq, Classical.not_imp] using
      schedule.definition73ScheduledRegularJointMeasure_wholeDomain_tie_null
        M.molecule.wellFormed.linePathWellFormed presentations (by omega : 0 < d)
        positive M.molecule.data.layers tau
  have domainAE : ∀ᵐ state ∂joint.restrict domain, state ∈ domain := ae_restrict_mem measurableDomain
  have physicalAE := (physicalInitial_quasiMeasurePreserving M tau schedule presentations epsilon).ae
    (ae_any_originalReduction_contactRegular M deleted hd positive tau presentations schedule)
  filter_upwards [regularAE, distinctAE, domainAE, physicalAE] with state regular injective membership physical
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  let r : AssociatedTopologicalReduction M.molecule.data epsilon (assembly M tau state) tau.1 :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction
      hd lowest Identity.equivFin presentations tau positive state regular membership injective
  have named : r.lineParticleEquiv = Identity.equivFin :=
    M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      hd lowest Identity.equivFin presentations tau positive state regular membership injective
  have initialized : assembly M tau state 0 = physicalInitial M tau state := by
    have original := M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_initialConfiguration
      hd lowest Identity.equivFin presentations tau positive state regular membership injective
    simpa only [assembly, physicalInitial, M.lowestLayer_eq, origin] using original
  refine ⟨regular, membership, injective, ?_⟩
  intro cluster time pair afterZero before precollision missing
  exact qualifications_of_contact M deleted forest bounds cluster hd positive tau presentations
    state regular membership injective time afterZero before pair precollision missing
      (physical (assembly M tau state) r initialized named time before.le)

end
end Boltzmann.HardSphere.Section14ActualOriginalExtraContactInsertionQualifications
