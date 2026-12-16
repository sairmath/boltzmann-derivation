module

public import Boltzmann.Molecule.Definition317GeometricPrescriptionNaturality
public import Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral
public import Boltzmann.HardSphere.ModifiedDynamicsCertificateTransport
public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.Molecule.AssociatedSupportNaturality
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# Naturality of the selected geometric dynamics

The complete geometric Definition-3.17 property is transported through a
molecule-data isomorphism and the actual all-particle chart. Alexander's
property-independent exceptional set gives ONE initial conull set before
ALL layer widths and times. Genuine O-deletion confluence then identifies
arbitrary deletion choices in the original mixed coordinates. The original
mixed named support is transported using full associated reductions.
No old replay comparison or exceptional-input flow equality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition317GeometricDynamicsNaturality
open Classical Boltzmann.Molecule MeasureTheory
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- The independently selected geometric trajectories are conjugate on one
initial conull set before every positive width and all physical times.
The particle equivalence is the actual chart, including every empty line. -/
theorem ae_selectedGeometricTrajectory_particles
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount)
    (naming : ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) = particles (sourceLabels line))
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d target.incidence.lineCount ∂volume,
      ∀ tau : PositiveLayerWidth,
        TrajectoryConjugate
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (definition317GeometricGoverning tau.1 sourceLabels)).trajectory
              (fun p => initial (particles p)))
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (definition317GeometricGoverning tau.1 targetLabels)).trajectory initial) particles := by
  have preserving : MeasurePreserving
      (fun initial : Configuration d target.incidence.lineCount => fun p => initial (particles p)) volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin source.incidence.lineCount => PhasePoint d) particles.symm using 1
    funext initial particle
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply particles.symm
        (β := fun _ : Fin source.incidence.lineCount => PhasePoint d) initial (particles particle)).symm
  filter_upwards
    [preserving.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := source.incidence.lineCount) positive)),
     measure_eq_zero_iff_ae_notMem.mp
      (volume_alexanderDynamicalExceptionalSet (d := d) (N := target.incidence.lineCount) positive)]
      with initial outsideS outsideT
  intro tau
  let S := alexanderModifiedDynamicsRegularRealization hd positive
    (definition317GeometricGoverning tau.1 sourceLabels)
  let T := alexanderModifiedDynamicsRegularRealization hd positive
    (definition317GeometricGoverning tau.1 targetLabels)
  have goodS : (fun p => initial (particles p)) ∉ S.exceptional := outsideS
  have goodT : initial ∉ T.exceptional := outsideT
  let sourceCertificate := S.certificate (fun p => initial (particles p)) goodS
  let moved : ModifiedDynamicsCertificate epsilon
      (definition317GeometricGoverning tau.1 targetLabels) initial := by
    apply ModifiedDynamicsCertificate.reindex_of_governing_compatibility particles sourceCertificate
    intro query historyS historyT same pair
    have historyEq : admissibleHistoryEquiv particles epsilon query historyS = historyT := by
      apply Subtype.ext
      funext time particle
      change historyS.1 time (particles.symm particle) = historyT.1 time particle
      simpa only [Equiv.apply_symm_apply] using same time (particles.symm particle)
    rw [← historyEq]
    exact iso.definition317GeometricGoverning_particles tau.1 sourceLabels targetLabels
      particles naming query historyS pair
  have movedEq : moved.trajectory = T.trajectory initial :=
    (T.trajectory_unique initial goodT moved).trans
      (T.extendTrajectory_eq_certificate _ goodT).symm
  have sourceEq : S.trajectory (fun p => initial (particles p)) = sourceCertificate.trajectory :=
    S.extendTrajectory_eq_certificate _ goodS
  intro time particle
  change S.trajectory _ time particle = T.trajectory initial time (particles particle)
  rw [sourceEq, ← movedEq]
  change sourceCertificate.trajectory time particle =
    sourceCertificate.trajectory time (particles.symm (particles particle))
  rw [Equiv.symm_apply_apply]

/-- Arbitrary genuine complete O-deletion choices give conjugate selected
geometric trajectories in the ORIGINAL mixed coordinates, on ONE initial
conull set before ALL widths and times. Confluence constructs the terminal
isomorphism and the full original-line commuting square. -/
theorem ae_geometricAllOTrajectory_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d target.incidence.lineCount ∂volume,
      ∀ tau : PositiveLayerWidth,
        TrajectoryConjugate
          (geometricAllOTrajectory first sourceLabels hd positive tau (iso.configurationEquiv d initial))
          (geometricAllOTrajectory second targetLabels hd positive tau initial) iso.lineFinEquiv := by
  let witness := Classical.choice (allODeletionIsoNormalFormCriterion_proved iso first.deletion second.deletion)
  let terminal := witness.targetIso
  let firstLabels := first.deletion.transportNormalizedLineLabeling sourceLabels
  let secondLabels := second.deletion.transportNormalizedLineLabeling targetLabels
  let particles := firstLabels.symm.trans (terminal.incidenceIso.lineEquiv.trans secondLabels)
  have naming (line : first.target.incidence.Line) :
      secondLabels (terminal.incidenceIso.lineEquiv line) = particles (firstLabels line) := by
    simp only [particles, Equiv.trans_apply, Equiv.symm_apply_apply]
  have originalParticles (particle : Fin source.incidence.lineCount) :
      particles (finCongr first.deletion.lineCount_eq particle) =
        finCongr second.deletion.lineCount_eq (iso.lineFinEquiv particle) := by
    obtain ⟨line, rfl⟩ := sourceLabels.surjective particle
    rw [← first.deletion.transportNormalizedLineLabeling_apply sourceLabels line]
    change particles (firstLabels (first.deletion.lineEquiv line)) = _
    rw [← naming]
    change secondLabels (witness.targetIso.incidenceIso.lineEquiv (first.deletion.lineEquiv line)) = _
    rw [witness.lineEquiv_map]
    change second.deletion.transportNormalizedLineLabeling targetLabels
      (second.deletion.lineEquiv (iso.incidenceIso.lineEquiv line)) = _
    rw [second.deletion.transportNormalizedLineLabeling_apply, compatible]
  have trajectories := ae_selectedGeometricTrajectory_particles terminal
    firstLabels secondLabels particles naming hd positive
  have preserving : MeasurePreserving (second.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin second.target.incidence.lineCount => PhasePoint d)
      (finCongr second.deletion.lineCount_eq)
  filter_upwards [preserving.quasiMeasurePreserving.ae trajectories] with initial conjugate
  have inputEq : (fun particle => second.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
      (particles particle)) = first.deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (iso.configurationEquiv d initial) := by
    funext particle
    obtain ⟨original, rfl⟩ := (finCongr first.deletion.lineCount_eq).surjective particle
    rw [originalParticles, second.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply,
      first.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply]
    rfl
  intro tau time particle
  have equal := conjugate tau time (finCongr first.deletion.lineCount_eq particle)
  rw [inputEq, originalParticles] at equal
  exact equal

private theorem transported_labels
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d source.incidence.lineCount} {delta : RawTrajectory d target.incidence.lineCount}
    {particles : Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount}
    (conjugate : TrajectoryConjugate gamma delta particles)
    (targetWF : target.WellFormed)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (naming : ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) = particles (sourceLabels line))
    (actual : AssociatedTopologicalReduction source epsilon gamma tau)
    (named : actual.lineParticleEquiv = sourceLabels) :
    (actual.isoTransport iso conjugate targetWF).lineParticleEquiv = targetLabels := by
  apply Equiv.ext
  intro targetLine
  obtain ⟨line, rfl⟩ := iso.incidenceIso.lineEquiv.surjective targetLine
  let edge := (actual.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have moved := AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle iso conjugate targetWF actual
    (source.incidence.maximalOvSegmentOf edge)
  rw [iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
    (actual.isoTransport iso conjugate targetWF).segmentPiece_particle_eq_lineParticle,
    actual.segmentPiece_particle_eq_lineParticle, iso.incidenceIso.lineOfEdge_map] at moved
  have owner : source.incidence.lineOfEdge edge = line :=
    actual.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  rw [owner] at moved
  change (actual.isoTransport iso conjugate targetWF).lineParticleEquiv (iso.incidenceIso.lineEquiv line) =
    particles (actual.lineParticleEquiv line) at moved
  rw [named] at moved
  exact moved.trans (naming line).symm

/-- The OWN original mixed named supports agree on one initial conull
set before all positive widths. Every incidence, layer window, event and
particle owner comes from transporting an actual associated reduction. -/
theorem ae_geometricReductionSupport_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d target.incidence.lineCount ∂volume,
      ∀ tau : PositiveLayerWidth,
        iso.configurationEquiv d initial ∈ geometricReductionSupport first sourceLabels hd positive tau ↔
          initial ∈ geometricReductionSupport second targetLabels hd positive tau := by
  filter_upwards [ae_geometricAllOTrajectory_iso iso first second sourceLabels targetLabels compatible hd positive]
    with initial conjugate
  intro tau
  constructor
  · rintro ⟨actual, named⟩
    exact ⟨actual.isoTransport iso (conjugate tau) second.deletion.source_wellFormed,
      transported_labels iso (conjugate tau) second.deletion.source_wellFormed
        sourceLabels targetLabels compatible actual named⟩
  · rintro ⟨actual, named⟩
    have inverseNaming (line : target.incidence.Line) :
        sourceLabels (iso.incidenceIso.lineEquiv.symm line) = iso.lineFinEquiv.symm (targetLabels line) := by
      apply iso.lineFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      have forward := compatible (iso.incidenceIso.lineEquiv.symm line)
      rw [Equiv.apply_symm_apply] at forward
      exact forward.symm
    exact ⟨actual.isoTransport iso.symm (conjugate tau).symm first.deletion.source_wellFormed,
      transported_labels iso.symm (conjugate tau).symm first.deletion.source_wellFormed
        targetLabels sourceLabels inverseNaming actual named⟩

end
end Boltzmann.HardSphere.Definition317GeometricDynamicsNaturality
