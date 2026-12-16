module

public import Boltzmann.HardSphere.Section5CausalReplayAtomLineTransport
public import Boltzmann.Molecule.Definition73AllODeletionLiteralCoordinates
public import Boltzmann.Molecule.ODeletionGlobalConfluence
public import Boltzmann.Molecule.AssociatedSupportNaturality
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# Actual original mixed AllO replay under a genuine molecule isomorphism

Proved line-coherent O-deletion confluence supplies the true terminal
isomorphism for arbitrary genuine complete deletion choices. Actual
atom/line replay covariance and the original equal-count charts then give
all-time conjugacy over one original initial-volume conull set. Transport
of complete ORIGINAL mixed reductions preserves their named particle
owners. No supplied flow/support identity or total certified dynamics is
used, and empty particle lines remain in the configuration carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5OriginalAllOReplayNaturality
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- The genuine selected AllO replay, read in the original mixed molecule's
physical particle coordinates through the actual count equivalence. -/
def originalAllOReplay {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (initial : Configuration d data.incidence.lineCount) : RawTrajectory d data.incidence.lineCount :=
  fun time particle => (alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (deleted.deletion.transportNormalizedLineLabeling labels))).trajectory
    (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
    time (finCongr deleted.deletion.lineCount_eq particle)

/-- Independently selected actual original AllO replays are conjugate
through the genuine data map on ONE initial conull set before ALL times.
Both complete deletion choices are arbitrary; their terminal map and its
original-line square are constructed by the proved confluence theorem. -/
theorem ae_originalAllOReplay_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d target.incidence.lineCount ∂volume,
      TrajectoryConjugate (originalAllOReplay first sourceLabels hd positive (iso.configurationEquiv d initial))
        (originalAllOReplay second targetLabels hd positive initial) iso.lineFinEquiv := by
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
  have replay := Section5AtomLineTransport.ae_selectedReplay_of_atomLineCorrespondence
    terminal.incidenceIso.atomEquiv terminal.incidenceIso.lineEquiv terminal.incidenceIso.atomKind_map
    terminal.incidenceIso.parent_iff terminal.incidenceIso.atomOnLine_iff
    first.deletion.target_wellFormed.linePathWellFormed second.deletion.target_wellFormed.linePathWellFormed
    firstLabels secondLabels particles naming hd positive
  have preserving : MeasurePreserving (second.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin second.target.incidence.lineCount => PhasePoint d)
      (finCongr second.deletion.lineCount_eq)
  filter_upwards [preserving.quasiMeasurePreserving.ae replay] with initial conjugate
  have inputEq : (fun particle => second.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
      (particles particle)) = first.deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (iso.configurationEquiv d initial) := by
    funext particle
    obtain ⟨original, rfl⟩ := (finCongr first.deletion.lineCount_eq).surjective particle
    rw [originalParticles, second.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply,
      first.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply]
    rfl
  intro time particle
  have equal := conjugate time (finCongr first.deletion.lineCount_eq particle)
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

/-- The OWN original mixed named supports of the two actual AllO replays
agree at corresponding original inputs AE, before every positive layer
width. All incidence, C/O events, ordering, layer windows and physical
particle names are transported from full actual reductions. -/
theorem ae_originalAllOReplay_named_support_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d target.incidence.lineCount ∂volume,
      ∀ tau : PositiveLayerWidth,
        (∃ actual : AssociatedTopologicalReduction source epsilon
          (originalAllOReplay first sourceLabels hd positive (iso.configurationEquiv d initial)) tau.1,
          actual.lineParticleEquiv = sourceLabels) ↔
        (∃ actual : AssociatedTopologicalReduction target epsilon
          (originalAllOReplay second targetLabels hd positive initial) tau.1,
          actual.lineParticleEquiv = targetLabels) := by
  filter_upwards [ae_originalAllOReplay_iso iso first second sourceLabels targetLabels compatible hd positive]
    with initial conjugate
  intro tau
  constructor
  · rintro ⟨actual, named⟩
    exact ⟨actual.isoTransport iso conjugate second.deletion.source_wellFormed,
      transported_labels iso conjugate second.deletion.source_wellFormed sourceLabels targetLabels compatible actual named⟩
  · rintro ⟨actual, named⟩
    have inverseNaming (line : target.incidence.Line) :
        sourceLabels (iso.incidenceIso.lineEquiv.symm line) = iso.lineFinEquiv.symm (targetLabels line) := by
      apply iso.lineFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      have forward := compatible (iso.incidenceIso.lineEquiv.symm line)
      rw [Equiv.apply_symm_apply] at forward
      exact forward.symm
    exact ⟨actual.isoTransport iso.symm conjugate.symm first.deletion.source_wellFormed,
      transported_labels iso.symm conjugate.symm first.deletion.source_wellFormed targetLabels sourceLabels
        inverseNaming actual named⟩

end
end Boltzmann.HardSphere.Section5OriginalAllOReplayNaturality
