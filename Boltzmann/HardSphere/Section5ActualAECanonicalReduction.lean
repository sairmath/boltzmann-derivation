module

public import Boltzmann.HardSphere.Section5ActualAETopologicalEvent
public import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
public import Boltzmann.HardSphere.CanonicalPositiveBandLiteralLabels
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.HardSphere.AlexanderFixedTimeNullity

/-!
# A physical C-reduction of every actual subset path almost everywhere

The full-input conull set is chosen before ALL subsets and ALL positive
physical layer indices. The duration is fixed before AE. The constructed
molecule keeps the real chronological collision word and every particle,
uses the original subset labels, has no initial links or fixed ends, and
has all lines continuing to the original layer's root boundary.

Only existence is proved here. Uniqueness on the older, wider decorated
molecule carrier and the (5.2) sum are not asserted.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private def singleLayerWordData {K : ℕ}
    (word : List {pair : Fin K × Fin K // pair.1 ≠ pair.2}) (ell : ℕ) : MoleculeData where
  incidence := physicalCollisionWordRawIncidence word
  layers := {
    bounds := ⟨ell, ell, le_rfl⟩
    atomLayer := fun _ => ⟨ell, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    startLayer := fun _ => ⟨ell, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    finishLayer := fun _ => .rootSentinel }
  links := physicalCollisionWordInitialLinks word

private theorem singleLayerWordData_wellFormed {K : ℕ}
    (word : List {pair : Fin K × Fin K // pair.1 ≠ pair.2}) (ell : ℕ) :
    (singleLayerWordData word ell).WellFormed := by
  refine {
    linePathWellFormed := physicalCollisionWordRawIncidence_linePathWellFormed word
    atomsHaveTwoTopPorts := physicalCollisionWordRawIncidence_atomsHaveTwoTopPorts word
    atomsHaveTwoBottomPorts := physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word
    parentAcyclic := physicalCollisionWordRawIncidence_parentAcyclic word
    layerWellFormed := ⟨fun {_ _} _ => le_rfl, fun {_ _} _ => ⟨le_rfl, trivial⟩⟩
    initialLinkWellFormed := ?_ }
  exact {
    linkEnds_injective := fun first _ _ => (Identity.equivFin first).elim0
    ellLo_eq_one := fun link => (Identity.equivFin link).elim0
    endpoints_start_at_one := fun link => (Identity.equivFin link).elim0 }

private theorem singleLayerWordData_horizon {K : ℕ}
    (word : List {pair : Fin K × Fin K // pair.1 ≠ pair.2}) (ell : ℕ) (tau : ℝ≥0) :
    associatedTransportTime (singleLayerWordData word ell) tau = tau := by
  simp [associatedTransportTime, associatedLayerCount, singleLayerWordData]

private def singleLayerReduction {d K : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d K epsilon} {initial : Configuration d K}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (tau : PositiveLayerWidth)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory tau.1)
    (terminalFree : ¬ CollisionAt epsilon certificate.trajectory tau.1)
    (ell : ℕ) (ellPositive : 1 ≤ ell) :
    AssociatedTopologicalReduction
      (singleLayerWordData regular.strictPastCollisionOrderedPairs ell)
      epsilon certificate.trajectory tau.1 := by
  let source := regular.strictPastCollisionWordMoleculeData 1 le_rfl tau (by simp)
  let target := singleLayerWordData regular.strictPastCollisionOrderedPairs ell
  let r := certificate.strictPastCollisionWordOriginalReduction regular 1 le_rfl tau
    (by simp) terminalFree
  have same : associatedTransportTime source tau.1 = associatedTransportTime target tau.1 := by
    rw [singleLayerWordData_horizon]
    exact (regular.strictPastCollisionWordMoleculeData_associatedTransportTime 1 le_rfl tau
      (by simp)).trans (by simp)
  refine {
    dimension_at_least_two := r.dimension_at_least_two
    lowestLayerPositive := ellPositive
    epsilon_pos := r.epsilon_pos
    tau_pos := tau.2
    moleculeWellFormed := singleLayerWordData_wellFormed _ ell
    trajectoryAdmissible := ?_
    segmentPieceEquiv := r.segmentPieceEquiv.trans (maximalPieceHorizonCast same)
    events := {
      eventTime := r.events.eventTime
      collisionEquiv := r.events.collisionEquiv.trans (collisionOccurrenceHorizonCast same)
      overlapEmbedding := r.events.overlapEmbedding.trans (overlapOccurrenceHorizonCast same).toEmbedding
      collision_time := r.events.collision_time
      overlap_time := r.events.overlap_time }
    collision_incidence := ?_
    overlap_incidence := ?_
    parent_time_order := r.parent_time_order
    sameLine_sameParticle := ?_
    layer_time := ?_ }
  · change AdmissibleTrajectoryOn epsilon certificate.trajectory
      (Set.Icc 0 (associatedTransportTime target tau.1))
    rw [← same]
    exact r.trajectoryAdmissible
  · intro atom segment side incidence
    have touch := r.collision_incidence atom segment side incidence
    change (maximalPieceHorizonCast same (r.segmentPieceEquiv segment)).1.ApproachesTimeFromSide
        side (r.events.collisionEquiv atom).time ∧
      ParticleParticipatesInCollisionAt epsilon certificate.trajectory
        (r.events.collisionEquiv atom).time
        (maximalPieceHorizonCast same (r.segmentPieceEquiv segment)).1.particle
    constructor
    · have times := maximalPieceHorizonCast_times same (r.segmentPieceEquiv segment)
      have approach := touch.1
      unfold TrajectoryLinearPiece.ApproachesTimeFromSide at approach ⊢
      rw [times]
      exact approach
    · rw [maximalPieceHorizonCast_particle]
      exact touch.2
  · intro atom
    exact (AtomKind.noConfusion (atom.2 : AtomKind.C = .O))
  · intro first second sameLine
    change (maximalPieceHorizonCast same (r.segmentPieceEquiv first)).1.particle =
      (maximalPieceHorizonCast same (r.segmentPieceEquiv second)).1.particle
    rw [maximalPieceHorizonCast_particle, maximalPieceHorizonCast_particle]
    exact r.sameLine_sameParticle first second sameLine
  · intro atom
    have window := r.collisionTime_mem_associatedWindow
      ⟨atom, physicalCollisionWordRawIncidence_isCMolecule _ atom⟩
    rw [← r.events.collision_time] at window
    have sourceHorizon : associatedTransportTime source tau.1 = tau.1 :=
      same.trans (singleLayerWordData_horizon _ ell tau.1)
    change r.events.eventTime atom ∈ Set.Icc 0 (associatedTransportTime source tau.1) at window
    rw [sourceHorizon] at window
    simpa only [associatedLayerTimeWindow,
      target, singleLayerWordData, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
      Nat.cast_one, one_mul] using window

set_option maxHeartbeats 1000000 in
private theorem singleLayerReduction_particle {d K : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d K epsilon} {initial : Configuration d K}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (tau : PositiveLayerWidth)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory tau.1)
    (terminalFree : ¬ CollisionAt epsilon certificate.trajectory tau.1)
    (ell : ℕ) (ellPositive : 1 ≤ ell)
    (edge : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Edge) :
    ((singleLayerReduction certificate tau regular terminalFree ell ellPositive).segmentPieceEquiv
      ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).maximalOvSegmentOf edge)).1.particle =
      Identity.equivFin ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).lineOfEdge edge) := by
  dsimp only [singleLayerReduction, Equiv.trans_apply]
  erw [Equiv.trans_apply, maximalPieceHorizonCast_particle,
    certificate.strictPastCollisionWordOriginalReduction_particle]
  exact certificate.strictPastCollisionWordClosedReduction_segmentPiece_particle regular 1 le_rfl tau
    (by simp) _ edge ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).mem_maximalOvSegmentOf edge)

private def subsetWordMolecule {d N : ℕ} {epsilon : ℝ}
    (lambda : Definition51ParticleSubset N)
    {gamma : RawTrajectory d (Fintype.card (Definition51SubsetLabel lambda))}
    (tau : PositiveLayerWidth) (regular : RegularTrajectoryOn epsilon gamma tau.1)
    (ell : ℕ) (ellPositive : 1 ≤ ell) : Definition53OneLayerCMolecule N ell where
  data := singleLayerWordData regular.strictPastCollisionOrderedPairs ell
  wellFormed := singleLayerWordData_wellFormed _ ell
  isCMolecule := physicalCollisionWordRawIncidence_isCMolecule _
  layer_positive := ellPositive
  lowestLayer_eq := rfl
  highestLayer_eq := rfl
  particleSet := lambda
  lineLabelEquiv := Identity.equivFin.trans (Fintype.equivFin (Definition51SubsetLabel lambda)).symm

private theorem subsetWordMolecule_trajectory {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (lambda : Definition51ParticleSubset N)
    (initial : Definition51FullConfiguration d N)
    {gamma : RawTrajectory d (Fintype.card (Definition51SubsetLabel lambda))}
    (tau : PositiveLayerWidth) (regular : RegularTrajectoryOn epsilon gamma tau.1)
    (ell : ℕ) (ellPositive : 1 ≤ ell) :
    moleculePartialTrajectory hd positive Lambda Gamma
        (subsetWordMolecule lambda tau regular ell ellPositive) initial =
      subsetRawTrajectory hd positive Lambda Gamma lambda
        (definition51RestrictConfiguration lambda initial) := by
  funext time particle
  change subsetRawTrajectory hd positive Lambda Gamma lambda
      (definition51RestrictConfiguration lambda initial) time
      ((subsetWordMolecule lambda tau regular ell ellPositive).lineToSubsetIndexEquiv particle) = _
  change subsetRawTrajectory hd positive Lambda Gamma lambda
      (definition51RestrictConfiguration lambda initial) time
      ((Fintype.equivFin (Definition51SubsetLabel lambda))
        ((Fintype.equivFin (Definition51SubsetLabel lambda)).symm
          (Identity.equivFin (Identity.equivFin.symm particle)))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Fixed-time collision nullity on ONE full-input conull set before ALL
subsets. The observation time is fixed before AE. -/
theorem ae_allSubset_noCollisionAt {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (time : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ lambda : Definition51ParticleSubset N,
        ¬ CollisionAt epsilon (subsetRawTrajectory hd positive Lambda Gamma lambda
          (definition51RestrictConfiguration lambda initial)) time := by
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  rw [ae_all_iff]
  intro lambda
  letI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d lambda)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have free := measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderModifiedCollisionAtFixedTime (N := Fintype.card (Definition51SubsetLabel lambda))
      hd positive (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) time)
  have split := (measurePreserving_definition51SplitConfigurationMeasurableEquiv
    d lambda).quasiMeasurePreserving
  have selected := MeasureTheory.QuasiMeasurePreserving.fst split
  have composed := (measurePreserving_definition51SubsetConfigurationEquiv
    d lambda).quasiMeasurePreserving.comp selected
  exact composed.ae free

/-- The actual body event has a genuinely constructed physical C-molecule
on each subset and each positive physical layer. The actual raw dynamics,
input, closed duration and original particle set are unchanged. -/
theorem ae_allSubset_exists_topologicalMolecule {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (lambda : Definition51ParticleSubset N) (ell : ℕ), 1 ≤ ell →
        ∃ M : Definition53OneLayerCMolecule N ell,
          M.particleSet = lambda ∧ M.data.incidence.linkCount = 0 ∧ M.data.IsFull ∧
          (∀ line, M.data.layers.IsRootLine line) ∧
          actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M initial := by
  filter_upwards [ae_allSubset_certificates (N := N) hd positive Lambda Gamma,
    ae_allSubset_noCollisionAt (N := N) hd positive Lambda Gamma tau.1]
    with initial certificates noTerminal
  intro lambda ell ellPositive
  obtain ⟨certificate, selected, regular⟩ := certificates lambda
  have terminalFree : ¬ CollisionAt epsilon certificate.trajectory tau.1 := by
    rw [selected]
    exact noTerminal lambda
  let M := subsetWordMolecule lambda tau (regular tau.1) ell ellPositive
  have same : moleculePartialTrajectory hd positive Lambda Gamma M initial = certificate.trajectory :=
    (subsetWordMolecule_trajectory hd positive Lambda Gamma lambda initial tau
      (regular tau.1) ell ellPositive).trans selected.symm
  refine ⟨M, rfl, rfl, physicalCollisionWordRawIncidence_isFull _, fun _ => rfl, ?_⟩
  change Nonempty (TopologicalMoleculeWitness tau.1 M
    (moleculePartialTrajectory hd positive Lambda Gamma M initial))
  rw [same]
  exact ⟨{
    reduction := singleLayerReduction certificate tau (regular tau.1) terminalFree ell ellPositive
    particleLines := singleLayerReduction_particle certificate tau (regular tau.1) terminalFree
      ell ellPositive }⟩

end
end Boltzmann.HardSphere.Section5ActualAE
