module

public import Boltzmann.HardSphere.Section14ActualOriginalClusterCaps
public import Boltzmann.HardSphere.Section14ActualSubsetEndpointContactExclusion
public import Boltzmann.HardSphere.Section5ActualAEPartialRelabel
public import Boltzmann.HardSphere.Section5ActualBodyMeasurability
public import Boltzmann.HardSphere.Section5CanonicalProductCoordinates
public import Boltzmann.HardSphere.Section5ActualGeometricPrefix
public import Boltzmann.HardSphere.Section5TopologicalClusterGeometricHistory
public import Boltzmann.HardSphere.Section5GeometricComponentProduct
public import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
public import Boltzmann.Molecule.ComponentRestrictionAssociatedHistory
public import Boltzmann.Molecule.Definition73AllODeletionOriginalParticleCandidate
public import Boltzmann.Molecule.Definition73AssembledClockOriginSourceCriterion
public import Boltzmann.Molecule.Definition73AlmostEverywhereAssembledReduction
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.AssociatedReductionStrictDomainBoundary
public import Boltzmann.Molecule.Definition317GeometricPrefixTruncatedGate

/-!
# An original BODY failure produces an extra physical precollision

The original regular joint measure retains its whole strict time domain.
Its actual bottom marginal is below ordinary bottom volume. The complete
physical chart, together with the original complement volume, therefore
pulls back the genuine full-input exceptional sets. No arbitrary fixed
complement slice is used.

Every original exact cluster uses its canonical reconstruction, the actual
all-O state transport, and its genuine complete-component pullback. Original
regularity constructs its associated reduction. The actual geometric prefix
and inherited original caps enable every prescribed C collision for the
causal particle-count rule. Internally, absence of any extra ungated contact
then supplies the concrete finite-candidate source criterion. Closed-history
transport produces the original weak Topological BODY witness.

Consequently failure of that BODY implies a strict interior physical
precollision outside the literal reconstructed C catalogue. Disabled and
grazing precontacts are retained. This is the source predecessor for the
extra-O residual in (5.85), not an O-insertion qualification producer or the
completed residual estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualGeometricPrefix Definition317GeometricPrefixTruncatedGate
open scoped NNReal

noncomputable section

private def componentInitial {d N ell : ℕ}
    (C : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) : Configuration d C.data.incidence.lineCount :=
  fun particle => initial (C.particleLabel (Identity.equivFin.symm particle))

private theorem componentInitial_line {d N ell : ℕ}
    (C : Definition53OneLayerCMolecule N ell) (initial : Definition51FullConfiguration d N)
    (line : C.data.incidence.Line) :
    componentInitial C initial (Identity.equivFin line) = initial (C.particleLabel line) := by
  simp only [componentInitial, Equiv.symm_apply_apply]

private theorem componentInitial_eq_actualMoleculeInitial {d N ell : ℕ}
    (C : Definition53OneLayerCMolecule N ell) (initial : Definition51FullConfiguration d N) :
    componentInitial C initial = actualMoleculeInitial C initial := by
  funext particle
  obtain ⟨line, rfl⟩ := (Identity.equivFin : C.data.incidence.Line ≃ _).surjective particle
  rw [componentInitial_line]
  change initial (C.particleLabel line) =
    definition51SubsetConfigurationEquiv d C.particleSet
      (definition51RestrictConfiguration C.particleSet initial)
      (C.lineToSubsetIndexEquiv (Identity.equivFin line))
  simp only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  change initial (C.particleLabel line) =
    initial ((Fintype.equivFin (Definition51SubsetLabel C.particleSet)).symm
      ((Fintype.equivFin (Definition51SubsetLabel C.particleSet)) (C.lineLabelEquiv line))).1
  rw [Equiv.symm_apply_apply]
  rfl

private theorem componentInitial_quasiMeasurePreserving {d N ell : ℕ}
    (C : Definition53OneLayerCMolecule N ell) :
    MeasureTheory.QuasiMeasurePreserving (componentInitial C (d := d)) volume volume := by
  have same : componentInitial C (d := d) = actualMoleculeInitial C := by
    funext initial
    exact componentInitial_eq_actualMoleculeInitial C initial
  rw [same]
  exact actualMoleculeInitial_quasiMeasurePreserving C

private theorem ae_component_certificate {d N ell : ℕ}
    (C : Definition53OneLayerCMolecule N ell) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∃ source : ModifiedDynamicsCertificate epsilon
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
          (componentInitial C initial),
        source.trajectory = Section5ActualAE.moleculePartialTrajectory
          hd positive Lambda Gamma C initial ∧
        ∀ query, RegularTrajectoryOn epsilon source.trajectory query := by
  have selected := ae_moleculePartialTrajectory_eq_lineSelection
    hd positive Lambda Gamma C
  have regular := (componentInitial_quasiMeasurePreserving (d := d) C).ae
    (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet
        (d := d) (N := C.data.incidence.lineCount) positive))
  filter_upwards [regular, selected] with initial good same
  let realization := alexanderModifiedDynamicsRegularRealization
    (N := C.data.incidence.lineCount) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
  let source := realization.certificate (componentInitial C initial) good
  refine ⟨source, ?_, fun query => source.regularTrajectoryOn_of_notMem_exceptional good query⟩
  have path : source.trajectory = realization.trajectory (componentInitial C initial) := by
    change source.trajectory = realization.extendTrajectory (fun point _ => point) _
    exact (realization.extendTrajectory_eq_certificate (fun point _ => point) good).symm
  rw [path]
  rw [componentInitial_eq_actualMoleculeInitial C initial]
  exact same.symm

private abbrev ComponentPrefixGeometry {d N ell : ℕ} {epsilon : ℝ}
    (C : Definition53OneLayerCMolecule N ell) (tau : PositiveLayerWidth)
    (initial : Configuration d C.data.incidence.lineCount) : Prop :=
  ∀ (gamma : RawTrajectory d C.data.incidence.lineCount)
    (r : AssociatedTopologicalReduction C.data epsilon gamma tau.1),
    gamma 0 = initial → r.lineParticleEquiv = Identity.equivFin →
    ∀ query : ℝ≥0, query ≤ associatedTransportTime C.data tau.1 →
      ∃ completed,
        Definition317GeometricPrefix (epsilon := epsilon) tau.1 Identity.equivFin
          (restrictTrajectory gamma query) completed ∧
        ∀ pair : DistinctParticlePair C.data.incidence.lineCount,
          query < associatedTransportTime C.data tau.1 →
          ParticlePairCollisionAt epsilon gamma query pair →
          MoleculePrescribedGate C.data Identity.equivFin completed pair

private theorem ae_component_prefixGeometry {d N ell : ℕ}
    (C : Definition53OneLayerCMolecule N ell) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ComponentPrefixGeometry (epsilon := epsilon) C tau (componentInitial C initial) := by
  let deleted := allODeletedCMoleculeSelf C.data C.wellFormed C.isCMolecule
  have lowest : 1 ≤ C.data.layers.bounds.ellLo := by
    rw [C.lowestLayer_eq]
    exact C.layer_positive
  have original := (componentInitial_quasiMeasurePreserving (d := d) C).ae
    (ae_actualReduction_allO_prefix_geometry deleted Identity.equivFin hd positive tau lowest)
  have cast : finCongr deleted.deletion.lineCount_eq =
      Equiv.refl (Fin C.data.incidence.lineCount) := by
    ext particle
    rfl
  have labels : deleted.deletion.transportNormalizedLineLabeling Identity.equivFin =
      (Identity.equivFin : NormalizedLineLabeling C.data.incidence) := by
    ext line
    rfl
  filter_upwards [original] with initial geometry
  intro gamma r initialized named query bounded
  obtain ⟨completed, geometricPrefix, gate⟩ := geometry gamma r initialized named query bounded
  rw [labels, cast] at geometricPrefix
  change Definition317GeometricPrefix (epsilon := epsilon) tau.1 Identity.equivFin
    (restrictTrajectory gamma query) completed at geometricPrefix
  refine ⟨completed, geometricPrefix, ?_⟩
  intro pair before collision
  have unchanged : distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair = pair := by
    apply Subtype.ext
    rw [distinctLabelPairCongr_coe, cast]
    exact congrFun Sym2.map_id pair.1
  have accepted := gate pair before collision
  rwa [labels, unchanged] at accepted

private theorem component_noContact_of_subset {d N ell : ℕ}
    (C : Definition53OneLayerCMolecule N ell) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0)
    (initial : Definition51FullConfiguration d N)
    (noContact : ∀ lambda : Definition51ParticleSubset N,
      ∀ first second : Fin (Fintype.card (Definition51SubsetLabel lambda)),
        dist (position (Section5ActualAE.subsetRawTrajectory hd positive Lambda Gamma lambda
          (definition51RestrictConfiguration lambda initial) query first))
          (position (Section5ActualAE.subsetRawTrajectory hd positive Lambda Gamma lambda
            (definition51RestrictConfiguration lambda initial) query second)) ≠ epsilon) :
    ∀ first second : Fin C.data.incidence.lineCount,
      dist (position (Section5ActualAE.moleculePartialTrajectory hd positive Lambda Gamma C initial query first))
        (position (Section5ActualAE.moleculePartialTrajectory hd positive Lambda Gamma C initial query second)) ≠ epsilon :=
  fun first second => noContact C.particleSet
    (C.lineToSubsetIndexEquiv first) (C.lineToSubsetIndexEquiv second)

private def originalOrigin {ell : ℕ} (tau : PositiveLayerWidth) : ℝ :=
  ((ell : ℝ) - 1) * (tau.1 : ℝ)

private abbrev originalBoundary {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) :=
  definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective

private abbrev originalCluster {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) :=
  (originalBoundary M deleted bounds).clusters.molecule cluster

private def originalClusterState {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (originalCluster M deleted bounds cluster).data.incidence :=
  (definition57ExactClusterReconstructionData_realization M deleted cluster).pullbackAllEdgeRealAssociatedState
    (deleted.deletion.definition73RealAssociatedStateTransport state)

private def originalClusterShifted {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
  (definition73AllEdgeClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)).symm
    (originalClusterState M deleted bounds cluster state)

private def originalClusterCandidate {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    RawTrajectory d (originalCluster M deleted bounds cluster).data.incidence.lineCount :=
  let C := originalCluster M deleted bounds cluster
  let shifted := originalClusterShifted M deleted bounds cluster tau state
  C.wellFormed.linePathWellFormed.definition73AssembledTrajectory Identity.equivFin shifted.1 shifted.2

private abbrev OriginalClusterCatalogue {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (time : ℝ≥0) (pair : DistinctParticlePair (originalCluster M deleted bounds cluster).data.incidence.lineCount) : Prop :=
  let C := originalCluster M deleted bounds cluster
  let shifted := originalClusterShifted M deleted bounds cluster tau state
  let presentations := C.wellFormed.definition73AtomBranchPresentationFamily
  ∃ atom : C.data.incidence.CollisionAtom, shifted.2 atom.1 = (time : ℝ) ∧
    pair.1 = Sym2.mk
      (Identity.equivFin (C.data.incidence.lineOfEdge
        (C.data.incidence.portEdge (presentations atom.1).bottomFirst)))
      (Identity.equivFin (C.data.incidence.lineOfEdge
        (C.data.incidence.portEdge (presentations atom.1).bottomSecond)))

private def originalPhysicalInitial {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Configuration d M.molecule.data.incidence.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)).symm
      (definition73BottomEndPhaseRestriction state.1))

private def originalAmbientInitial {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
    Definition51FullConfiguration d N :=
  (canonicalProductCoordinates M bounds d).symm (originalPhysicalInitial M tau input.1, input.2)

private theorem originalClusterState_regular_domain_injective {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau)
    (distinct : Function.Injective state.2) :
    let C := originalCluster M deleted bounds cluster
    let pulled := originalClusterState M deleted bounds cluster state
    (∀ atom, pulled ∈ (C.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) ∧
      pulled.2 ∈ definition73RealAssociatedTimeDomain C.data.layers tau ∧
      Function.Injective pulled.2 := by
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
    intro first second same
    have decoded : (deleted.deletion.cAtomEquiv.symm ⟨first, deleted.isCMolecule first⟩).1 =
        (deleted.deletion.cAtomEquiv.symm ⟨second, deleted.isCMolecule second⟩).1 :=
      distinct ((targetTime first).symm.trans (same.trans (targetTime second)))
    exact congrArg Subtype.val (deleted.deletion.cAtomEquiv.symm.injective (Subtype.ext decoded))
  dsimp only
  refine ⟨?_, restriction.pullbackRealAtomTimes_mem_realAssociatedTimeDomain tau transported.2 targetDomain, ?_⟩
  · intro atom
    exact (restriction.definition73RegularContactStateSet_pullback_iff
      ((originalCluster M deleted bounds cluster).wellFormed.definition73AtomBranchPresentationFamily atom)
      (targetPresentations (restriction.atomEquiv.symm atom).1) transported epsilon).mpr (targetRegular _)
  · intro first second same
    exact restriction.atomEquiv.symm.injective (Subtype.ext (targetDistinct same))

private theorem originalClusterCandidate_initial {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))
    (regular : ∀ atom, input.1 ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : input.1.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau)
    (distinct : Function.Injective input.1.2) :
    originalClusterCandidate M deleted bounds cluster tau input.1 0 =
      componentInitial (originalCluster M deleted bounds cluster) (originalAmbientInitial M bounds tau input) := by
  let restriction := definition57ExactClusterReconstructionData_realization M deleted cluster
  let transported := deleted.deletion.definition73RealAssociatedStateTransport input.1
  let sourceLabels := deleted.deletion.transportNormalizedLineLabeling Identity.equivFin
  let origin : ℝ≥0 := ((ell - 1 : ℕ) : ℝ≥0) * tau.1
  have originEq : (origin : ℝ) = originalOrigin (ell := ell) tau := by
    simp only [origin, originalOrigin, NNReal.coe_mul, NNReal.coe_natCast,
      Nat.cast_sub M.layer_positive, Nat.cast_one]
  have targetOrder := deleted.deletion.strictParentOrder_definition73RealAssociatedStateTransport input.1 domain.2
  have deletedRead := deleted.deletion.definition73LocalClockAssembledTrajectory_eq
    Identity.equivFin presentations tau input.1 regular domain
  have lowest : 1 ≤ M.molecule.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have sourceZero := M.molecule.wellFormed.definition73AssembledGeneralAssociatedReduction_initialConfiguration
    hd lowest Identity.equivFin presentations tau positive input.1 regular domain distinct
  rw [M.lowestLayer_eq] at sourceZero deletedRead
  have physical : canonicalPhysicalInput M bounds (originalAmbientInitial M bounds tau input) =
      originalPhysicalInitial M tau input.1 := by
    have chart := congrArg Prod.fst ((canonicalProductCoordinates M bounds d).apply_symm_apply
      (originalPhysicalInitial M tau input.1, input.2))
    exact (canonicalProductCoordinates_fst M bounds _).symm.trans chart
  funext particle
  obtain ⟨line, rfl⟩ :=
    (Identity.equivFin : (originalCluster M deleted bounds cluster).data.incidence.Line ≃ _).surjective particle
  let sourceLine := definition57ExactClusterSourceLine M deleted cluster line
  have decoded : (restriction.lineEquiv.symm line).1 = deleted.deletion.lineEquiv sourceLine := by
    change (restriction.lineEquiv.symm line).1 =
      deleted.deletion.lineEquiv (deleted.deletion.lineEquiv.symm (restriction.lineEquiv.symm line).1)
    exact (deleted.deletion.lineEquiv.apply_symm_apply _).symm
  have localRead := restriction.pullbackAllEdgeRealAssociatedState_localHistory
    transported targetOrder sourceLabels Identity.equivFin origin 0 line
  dsimp only at localRead
  rw [originEq, decoded, AllODeletion.transportNormalizedLineLabeling_apply] at localRead
  have originalRead := congrFun (congrFun deletedRead 0) (Identity.equivFin sourceLine)
  calc
    _ = originalPhysicalInitial M tau input.1 (Identity.equivFin sourceLine) :=
      localRead.trans (originalRead.trans (congrFun sourceZero (Identity.equivFin sourceLine)))
    _ = canonicalPhysicalInput M bounds (originalAmbientInitial M bounds tau input)
        (Identity.equivFin sourceLine) := (congrFun physical _).symm
    _ = _ := by
      rw [canonicalPhysicalInput_line, componentInitial_line]
      rfl

private theorem original_bottom_clock_preserving {raw : RawIncidence} {d : ℕ} (origin : ℝ) :
    MeasurePreserving (definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d raw)) volume := by
  have law := measurePreserving_definition73BottomClockOriginMeasurableEquiv
    (M := raw) (d := d) origin
  have same : Fintype.ofFinite raw.BottomEnd = Subtype.fintype raw.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem original_productCoordinates_preserving {N ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (d : ℕ) :
    MeasurePreserving (canonicalProductCoordinates M bounds d) volume
      ((volume : Measure (Configuration d M.molecule.data.incidence.lineCount)).prod
        (volume : Measure (Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)))) := by
  have law := canonicalProductCoordinates_measurePreserving M bounds d
  have same : canonicalComplementLabelFintype
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) =
      Boltzmann.Combinatorics.FiniteUndirectedMultigraph.keptVertexFintype
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) := Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem originalAmbientInitial_quasiMeasurePreserving {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (originalAmbientInitial M bounds (d := d) tau)
      (((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume) volume := by
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let bottom := fun state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence =>
    definition73BottomEndPhaseRestriction state.1
  letI : SFinite joint := schedule.sFinite_definition73ScheduledRegularJointMeasure presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))) := Measure.pi.sigmaFinite _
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
    (M := M.molecule.data.incidence) (d := d) (originalOrigin (ell := ell) tau)).symm.trans
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d)
  have preserving : MeasurePreserving chart volume volume :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) M.molecule.wellFormed.lineEndWellFormed Identity.equivFin).comp
      ((original_bottom_clock_preserving (raw := M.molecule.data.incidence) (d := d)
        (originalOrigin (ell := ell) tau)).symm
          (definition73BottomClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)))
  have physicalQMP := preserving.quasiMeasurePreserving.comp bottomQMP
  have productQMP := MeasureTheory.QuasiMeasurePreserving.prodMap physicalQMP (MeasurePreserving.id
    (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)))).quasiMeasurePreserving
  exact ((original_productCoordinates_preserving M bounds d).symm
    (canonicalProductCoordinates M bounds d)).quasiMeasurePreserving.comp productQMP

private theorem originalCluster_event_of_no_extra {N ell d : ℕ}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (parameters : Definition57Parameters)
    (capsBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (cluster : Definition57ExactCluster M.molecule) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, input.1 ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : input.1.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau)
    (distinct : Function.Injective input.1.2)
    (geometry : ComponentPrefixGeometry (epsilon := epsilon) (originalCluster M deleted bounds cluster) tau
      (componentInitial (originalCluster M deleted bounds cluster) (originalAmbientInitial M bounds tau input)))
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)
      (componentInitial (originalCluster M deleted bounds cluster) (originalAmbientInitial M bounds tau input)))
    (sourcePath : source.trajectory = Section5ActualAE.moleculePartialTrajectory
      hd positive parameters.Lambda parameters.Gamma (originalCluster M deleted bounds cluster)
        (originalAmbientInitial M bounds tau input))
    (sourceRegular : ∀ query, RegularTrajectoryOn epsilon source.trajectory query)
    (noContact : ∀ query ∈ ({0, tau.1} : Set ℝ≥0), ∀ first second,
      dist (position (source.trajectory query first)) (position (source.trajectory query second)) ≠ epsilon)
    (noExtra : ∀ (time : ℝ≥0), 0 < time → time < tau.1 →
      ∀ pair : DistinctParticlePair (originalCluster M deleted bounds cluster).data.incidence.lineCount,
        ParticlePairPrecollisionalAt epsilon (originalClusterCandidate M deleted bounds cluster tau input.1) time pair →
        OriginalClusterCatalogue M deleted bounds cluster tau input.1 time pair) :
    Section5ActualAE.actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
      (originalCluster M deleted bounds cluster) (originalAmbientInitial M bounds tau input) := by
  let C := originalCluster M deleted bounds cluster
  let pulled := originalClusterState M deleted bounds cluster input.1
  let shifted := originalClusterShifted M deleted bounds cluster tau input.1
  let pres := C.wellFormed.definition73AtomBranchPresentationFamily
  let candidate := originalClusterCandidate M deleted bounds cluster tau input.1
  have ⟨localRegular, localDomain, localDistinct⟩ := originalClusterState_regular_domain_injective
    M deleted bounds cluster tau epsilon presentations input.1 regular domain distinct
  have shiftedRegular : ∀ atom, shifted ∈ (pres atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((pres atom).definition73RegularContactStateSet_clockOrigin_iff epsilon
      (originalOrigin (ell := ell) tau) shifted).mp
    simp only [shifted, originalClusterShifted]
    rw [MeasurableEquiv.apply_symm_apply]
    exact localRegular atom
  have shiftedOrder : ∀ parent child, C.data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child related
    exact sub_lt_sub_right (localDomain.2 parent child related) (originalOrigin (ell := ell) tau)
  have shiftedDistinct : Function.Injective shifted.2 := by
    intro first second same
    apply localDistinct
    change pulled.2 first - originalOrigin (ell := ell) tau =
      pulled.2 second - originalOrigin (ell := ell) tau at same
    linarith
  have lowest : 1 ≤ C.data.layers.bounds.ellLo := by
    rw [C.lowestLayer_eq]
    exact C.layer_positive
  have originEq : ((C.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) =
      originalOrigin (ell := ell) tau := by rw [C.lowestLayer_eq]; rfl
  let r := C.wellFormed.definition73AssembledGeneralAssociatedReduction
    hd lowest Identity.equivFin pres tau positive pulled localRegular localDomain localDistinct
  have constructed : ∃ reduction : AssociatedTopologicalReduction C.data epsilon
      (C.wellFormed.linePathWellFormed.definition73AssembledTrajectory Identity.equivFin
        ((definition73AllEdgeClockOriginMeasurableEquiv
          (((C.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm pulled).1
        ((definition73AllEdgeClockOriginMeasurableEquiv
          (((C.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm pulled).2) tau.1,
      reduction.lineParticleEquiv = Identity.equivFin ∧ reduction.absoluteClockAtomTimes = pulled.2 := by
    refine ⟨r, ?_, ?_⟩
    · exact C.wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
        hd lowest Identity.equivFin pres tau positive pulled localRegular localDomain localDistinct
    · exact C.wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
        hd lowest Identity.equivFin pres tau positive pulled localRegular localDomain localDistinct
  rw [originEq] at constructed
  change ∃ reduction : AssociatedTopologicalReduction C.data epsilon candidate tau.1,
    reduction.lineParticleEquiv = Identity.equivFin ∧ reduction.absoluteClockAtomTimes = pulled.2 at constructed
  obtain ⟨reduction, named, times⟩ := constructed
  have initialEq : candidate 0 = componentInitial C (originalAmbientInitial M bounds tau input) :=
    originalClusterCandidate_initial M deleted bounds cluster hd positive tau presentations input regular domain distinct
  have atZero : candidate 0 = source.trajectory 0 := initialEq.trans source.initial.symm
  have candidateRegular (query : ℝ≥0) : RegularTrajectoryOn epsilon candidate query :=
    C.wellFormed.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      Identity.equivFin pres positive shifted shiftedRegular shiftedOrder shiftedDistinct query
  have caps : (C.data.incidence.lineCollisionGraph C.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
      parameters.Lambda parameters.Gamma := originalExactCluster_componentCaps M deleted parameters capsBounds cluster
  have catalogue (time : ℝ≥0) (pair : DistinctParticlePair C.data.incidence.lineCount) :
      ParticlePairCollisionAt epsilon candidate time pair ↔
        OriginalClusterCatalogue M deleted bounds cluster tau input.1 time pair :=
    C.wellFormed.linePathWellFormed.particlePairCollisionAt_definition73AssembledTrajectory_iff_exists_collisionAtom
      Identity.equivFin pres positive shifted shiftedRegular shiftedOrder shiftedDistinct time pair
  have tested : ∀ time : ℝ≥0, time < tau.1 → ∀ pair : DistinctParticlePair C.data.incidence.lineCount,
      (ParticlePairPrecollisionalAt epsilon candidate time pair ∧
        section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma time
          (admissibleHistoryOfTrajectory candidate (candidateRegular tau.1).admissible time) pair = true) ↔
      OriginalClusterCatalogue M deleted bounds cluster tau input.1 time pair := by
    intro time before pair
    constructor
    · rintro ⟨pre, _enabled⟩
      by_cases zero : time = 0
      · subst time
        obtain ⟨first, second, normal, _pairEq, contact⟩ := pre
        have distance := contactAtNormal_dist positive.le contact.2.1
        rw [atZero] at distance
        exact False.elim (noContact 0 (by simp) first second distance)
      · exact noExtra time (lt_of_le_of_ne zero_le (Ne.symm zero)) before pair pre
    · intro represented
      have collision := (catalogue time pair).mpr represented
      have pre : ParticlePairPrecollisionalAt epsilon candidate time pair := by
        obtain ⟨first, second, normal, pairEq, event⟩ := collision
        exact ⟨first, second, normal, pairEq, event.precollisional⟩
      have bounded : time ≤ associatedTransportTime C.data tau.1 := by
        rw [C.associatedTransportTime_eq]
        exact before.le
      have strict : time < associatedTransportTime C.data tau.1 := by
        rwa [C.associatedTransportTime_eq]
      obtain ⟨completed, geometricPrefix, accepted⟩ := geometry candidate reduction initialEq named time bounded
      have finiteGate := finiteHistoryGate_of_geometricPrefix C.wellFormed Identity.equivFin caps
        (candidateRegular time) geometricPrefix pair (accepted pair strict collision)
      refine ⟨pre, ?_⟩
      exact (section4CausalHistoryGoverning_actual_iff (candidateRegular time)
        .particleLineCount parameters.Lambda parameters.Gamma pair).mpr finiteGate
  have prefixHistory : TrajectoryPrefixEquivalent tau.1 source.trajectory candidate :=
    (C.wellFormed.linePathWellFormed.prefixEquivalent_definition73AssembledTrajectory_iff_governingCollisionCatalogue
      Identity.equivFin pres positive shifted shiftedRegular shiftedOrder shiftedDistinct
      source tau.1 (sourceRegular tau.1) initialEq).mpr tested
  have history : TrajectoryPrefixEquivalent (associatedTransportTime C.data tau.1) candidate source.trajectory := by
    rw [C.associatedTransportTime_eq]
    exact prefixHistory.symm
  have noSource : ¬ CollisionAt epsilon candidate (associatedTransportTime C.data tau.1) := by
    apply reduction.noCollisionAt_associatedHorizon_of_realDomain
    rw [times]
    exact localDomain
  have noTarget : ¬ CollisionAt epsilon source.trajectory (associatedTransportTime C.data tau.1) := by
    rw [C.associatedTransportTime_eq]
    rintro ⟨first, second, normal, event⟩
    exact noContact tau.1 (by simp) first second
      (contactAtNormal_dist positive.le event.precollisional.2.1)
  have noOverlap : IsEmpty C.data.incidence.OverlapAtom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (C.isCMolecule atom.1).symm.trans atom.2
    cases impossible
  let transported := reduction.transportClosedHistoryOfNoOverlapAtoms history
    (continuousAt_pi.mp ((candidateRegular tau.1).admissible.continuousAt_of_not_collisionAt noSource))
    (continuousAt_pi.mp (source.admissible.continuousAt_of_not_collisionAt noTarget))
    noSource noTarget noOverlap
    (admissibleTrajectoryOn_of_admissibleTrajectory source.admissible source.freeFlightTrajectory
      (associatedReductionTimeWindow C.data tau.1))
  rw [Section5ActualAE.actualTopologicalMoleculeEvent, ← sourcePath]
  refine ⟨{ reduction := transported, particleLines := ?_ }⟩
  intro edge
  rw [reduction.transportClosedHistoryOfNoOverlapAtoms_particle,
    reduction.segmentPiece_particle_eq_lineParticle]
  exact DFunLike.congr_fun named (C.data.incidence.lineOfEdge edge)

/-- On the original whole-domain regular joint source and its untouched
complement volume, failure of the actual weak Topological BODY supplies a
strict interior ungated precollision outside one original reconstructed
C-catalogue. All initial coordinates, clocks and physical pairs are derived.
The empty-complement native row specializes by its genuine Dirac volume. -/
theorem ae_originalExactCluster_BODY_failure_extraPrecollision
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data) (parameters : Definition57Parameters)
    (capsBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
        Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
        ∂(((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume),
      clusterSupportIndicator M (originalBoundary M deleted bounds) hd positive parameters.Lambda parameters.Gamma tau.1
        (originalAmbientInitial M bounds tau input) = 0 →
      ∃ (cluster : Definition57ExactCluster M.molecule) (time : ℝ≥0)
        (pair : DistinctParticlePair (originalCluster M deleted bounds cluster).data.incidence.lineCount),
        0 < time ∧ time < tau.1 ∧
        ParticlePairPrecollisionalAt epsilon (originalClusterCandidate M deleted bounds cluster tau input.1) time pair ∧
        ¬ OriginalClusterCatalogue M deleted bounds cluster tau input.1 time pair := by
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  letI : SFinite joint := schedule.sFinite_definition73ScheduledRegularJointMeasure presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))) := Measure.pi.sigmaFinite _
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
  have states : ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
      ∂((joint.restrict domain).prod volume),
      ((∀ atom, input.1 ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
        Function.Injective input.1.2) ∧ input.1 ∈ domain :=
    Measure.quasiMeasurePreserving_fst.ae ((regularAE.and distinctAE).and domainAE)
  have components : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ cluster : Definition57ExactCluster M.molecule,
        ComponentPrefixGeometry (epsilon := epsilon) (originalCluster M deleted bounds cluster) tau
          (componentInitial (originalCluster M deleted bounds cluster) initial) ∧
        ∃ source : ModifiedDynamicsCertificate epsilon
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)
            (componentInitial (originalCluster M deleted bounds cluster) initial),
          source.trajectory = Section5ActualAE.moleculePartialTrajectory hd positive parameters.Lambda parameters.Gamma
            (originalCluster M deleted bounds cluster) initial ∧
          ∀ query, RegularTrajectoryOn epsilon source.trajectory query := by
    rw [ae_all_iff]
    intro cluster
    exact (ae_component_prefixGeometry (originalCluster M deleted bounds cluster) hd positive tau).and
      (ae_component_certificate (originalCluster M deleted bounds cluster) hd positive parameters.Lambda parameters.Gamma)
  have originalInputs := (originalAmbientInitial_quasiMeasurePreserving M bounds tau schedule presentations epsilon).ae
    ((components.and (Section5ActualAE.ae_allSubset_noContactAt (N := N) hd positive parameters.Lambda parameters.Gamma 0)).and
      (Section5ActualAE.ae_allSubset_noContactAt (N := N) hd positive parameters.Lambda parameters.Gamma tau.1))
  filter_upwards [states, originalInputs] with input stateGood initialGood
  intro failure
  by_contra noExtra
  have events : ∀ cluster : Definition57ExactCluster M.molecule,
      Section5ActualAE.actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
        (originalCluster M deleted bounds cluster) (originalAmbientInitial M bounds tau input) := by
    intro cluster
    obtain ⟨geometry, source, sourcePath, sourceRegular⟩ := initialGood.1.1 cluster
    apply originalCluster_event_of_no_extra M deleted parameters capsBounds bounds cluster hd positive tau
      input presentations stateGood.1.1 stateGood.2 stateGood.1.2 geometry source sourcePath sourceRegular
    · intro query atEndpoint first second
      rw [sourcePath]
      rcases Set.mem_insert_iff.mp atEndpoint with zero | terminal
      · subst query
        exact component_noContact_of_subset (originalCluster M deleted bounds cluster) hd positive
          parameters.Lambda parameters.Gamma 0 _ initialGood.1.2 first second
      · have terminalEq : query = tau.1 := Set.mem_singleton_iff.mp terminal
        subst query
        exact component_noContact_of_subset (originalCluster M deleted bounds cluster) hd positive
          parameters.Lambda parameters.Gamma tau.1 _ initialGood.2 first second
    · intro time afterZero before pair pre
      by_contra missing
      exact noExtra ⟨cluster, time, pair, afterZero, before, pre, missing⟩
  have active := (clusterSupportIndicator_ne_zero_iff M (originalBoundary M deleted bounds)
    hd positive parameters.Lambda parameters.Gamma tau.1 (originalAmbientInitial M bounds tau input)).mpr events
  exact active failure

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
