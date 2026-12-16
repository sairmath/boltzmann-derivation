module

public import Boltzmann.Molecule.AllODeletionTwoTargetActualReductions
public import Boltzmann.Molecule.AllODeletionTwoTargetTrajectory
public import Boltzmann.Molecule.AllODeletionLayerCutPhysicalComparison

/-!
# Actual temporal cutting commutes with deletion on original regular states

Both C reductions, the common physical trajectory, their inherited readers
and their strict domains are constructed from the original mixed state.
The previous complete physical comparison now yields the original full
molecule-data isomorphism with literal line/link maps and actual event
clocks. Original roots, empty lines, initial links and width are retained.

The original full mixed molecule and two genuine complete deletion chains
are explicit source data. This does not supply a deletion chain where no
such chain is given, nor identify a Fig. 11 piece with its temporal cut or
prove the original piece geometric certificate and reverse support glue.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem transported_lineParticle
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    {d N K : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d N} {delta : RawTrajectory d K}
    {particles : Fin N ≃ Fin K}
    (conjugate : TrajectoryConjugate gamma delta particles)
    (targetWF : target.WellFormed)
    (actual : AssociatedTopologicalReduction source epsilon gamma tau)
    (line : source.incidence.Line) :
    (actual.isoTransport iso conjugate targetWF).lineParticle (iso.incidenceIso.lineEquiv line) =
      particles (actual.lineParticle line) := by
  let edge := (actual.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have moved := AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle
    iso conjugate targetWF actual (source.incidence.maximalOvSegmentOf edge)
  rw [iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
    (actual.isoTransport iso conjugate targetWF).segmentPiece_particle_eq_lineParticle,
    actual.segmentPiece_particle_eq_lineParticle, iso.incidenceIso.lineOfEdge_map] at moved
  have owner : source.incidence.lineOfEdge edge = line :=
    actual.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  rw [owner] at moved
  exact moved

/-- The original regular mixed state constructs both actual reductions on
one common trajectory and a COMPLETE cut/deletion data isomorphism. No
actual reduction, target history, particle reader or endpoint agreement
is assumed; all of them are derived from the original input. -/
theorem AllODeletion.exists_layerCut_sourceAllO_constructed_dataIso
    {source target localTarget : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (full : source.IsFull)
    (layer : AtomLayer source.layers.bounds) (lowest : 1 ≤ layer.1)
    (localDeletion : AllODeletion
      (source.layerCutMoleculeData deletion.source_wellFormed layer) localTarget)
    (labels : NormalizedLineLabeling source.incidence)
    (cutLabels : NormalizedLineLabeling
      (source.layerCutMoleculeData deletion.source_wellFormed layer).incidence)
    (nativeLabels : NormalizedLineLabeling
      (target.layerCutMoleculeData deletion.target_wellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon) (dimension : 2 ≤ d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (distinct : Function.Injective state.2) :
    let nativeData := target.layerCutMoleculeData deletion.target_wellFormed
      (AtomLayer.cast deletion.bounds_eq layer)
    let gamma := source.layerCutDeletedLocalAssembly deletion.source_wellFormed
      layer localDeletion tau state labels cutLabels
    let localLabels := localDeletion.transportNormalizedLineLabeling cutLabels
    ∃ (nativeReduction : AssociatedTopologicalReduction nativeData epsilon gamma tau.1)
      (localReduction : AssociatedTopologicalReduction localTarget epsilon gamma tau.1)
      (iso : MoleculeDataIso nativeData localTarget),
      (∀ line, nativeReduction.lineParticle line =
        localLabels (localDeletion.lineEquiv ((deletion.layerCutOriginalLineEquiv layer).symm line))) ∧
      localReduction.lineParticleEquiv = localLabels ∧
      nativeReduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain nativeData.layers tau ∧
      localReduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain localTarget.layers tau ∧
      iso.incidenceIso.lineEquiv =
        (deletion.layerCutOriginalLineEquiv layer).symm.trans localDeletion.lineEquiv ∧
      iso.incidenceIso.linkEquiv =
        (deletion.layerCutOriginalLinkEquiv layer).symm.trans localDeletion.linkEquiv ∧
      ∀ atom, localReduction.events.eventTime (iso.incidenceIso.atomEquiv atom) =
        nativeReduction.events.eventTime atom := by
  let nativeData := target.layerCutMoleculeData deletion.target_wellFormed
    (AtomLayer.cast deletion.bounds_eq layer)
  let localLabels := localDeletion.transportNormalizedLineLabeling cutLabels
  obtain ⟨native, localReduction, nativeNamed, localNamed, nativeDomain, localDomain, _history⟩ :=
    deletion.exists_layerCut_twoTarget_actualReductions layer lowest localDeletion labels cutLabels
      nativeLabels presentations tau positive dimension state regular domain distinct
  have conjugate := deletion.layerCut_twoTargets_trajectoryConjugate layer lowest localDeletion
    labels cutLabels nativeLabels presentations tau state regular domain
  let moved := native.isoTransport (MoleculeDataIso.refl nativeData) conjugate native.moleculeWellFormed
  have nativeReader (line : nativeData.incidence.Line) : moved.lineParticle line =
      localLabels (localDeletion.lineEquiv ((deletion.layerCutOriginalLineEquiv layer).symm line)) := by
    have reader := transported_lineParticle (MoleculeDataIso.refl nativeData) conjugate
      native.moleculeWellFormed native line
    change moved.lineParticle line =
      deletion.layerCutTwoTargetParticleEquiv layer localDeletion cutLabels nativeLabels
        (native.lineParticleEquiv line) at reader
    rw [nativeNamed] at reader
    exact reader.trans (by
      simp only [AllODeletion.layerCutTwoTargetParticleEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl)
  have localReader (line : localTarget.incidence.Line) : localReduction.lineParticle line = localLabels line :=
    congrArg (fun chart => chart line) localNamed
  obtain ⟨iso, lines, links, times⟩ := deletion.exists_actualLayerCut_sourceAllO_dataIso full layer
    localDeletion moved localReduction localLabels localReader nativeReader
  refine ⟨moved, localReduction, iso, nativeReader, localNamed, ?_, localDomain, lines, links, times⟩
  exact nativeDomain

end
end Boltzmann.Molecule
