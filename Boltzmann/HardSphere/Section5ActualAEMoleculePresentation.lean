module

public import Boltzmann.HardSphere.Section5ActualAEClusterSupport
public import Boltzmann.HardSphere.Section5PhysicalComponentPresentation

/-!
# Actual molecule events under physical presentation isomorphism

Complete physical label preservation forces equal particle subsets. Both
presentations consequently use the same actual selected subset trajectory,
including exceptional inputs. Existing reduction isomorphism transport
preserves all carriers, event clocks and full piece time sets. The literal
Footnote-7 clause is transported as well. No total dynamics realization,
flow covariance premise or event-invariance premise is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Two physical presentations read the same selected subset path in
their respective line charts, pointwise on the full original input space. -/
theorem moleculePartialTrajectory_isoConjugate
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) =
      first.particleLabel line)
    (initial : Definition51FullConfiguration d N) :
    TrajectoryConjugate (moleculePartialTrajectory hd positive Lambda Gamma first initial)
      (moleculePartialTrajectory hd positive Lambda Gamma second initial)
      iso.incidenceIso.lineIndexEquiv := by
  have sets := section5ParticleSet_eq_of_labelMap iso labels
  rcases second with ⟨data, wf, isC, layer, lower, upper, particles, lineLabels⟩
  dsimp only at sets iso labels ⊢
  subst particles
  intro time index
  change partialTrajectory hd positive Lambda Gamma first.particleSet
      (definition51RestrictConfiguration first.particleSet initial) time
      (first.lineLabelEquiv (Identity.equivFin.symm index)) =
    partialTrajectory hd positive Lambda Gamma first.particleSet
      (definition51RestrictConfiguration first.particleSet initial) time
      (lineLabels (Identity.equivFin.symm (iso.incidenceIso.lineIndexEquiv index)))
  apply congrArg (partialTrajectory hd positive Lambda Gamma first.particleSet
    (definition51RestrictConfiguration first.particleSet initial) time)
  apply Subtype.ext
  simpa only [RawIncidenceIso.lineIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Definition53OneLayerCMolecule.particleLabel] using (labels (Identity.equivFin.symm index)).symm

private def witness_isoTransport
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    {gamma : RawTrajectory d first.data.incidence.lineCount}
    {delta : RawTrajectory d second.data.incidence.lineCount}
    (paths : TrajectoryConjugate gamma delta iso.incidenceIso.lineIndexEquiv)
    (witness : MoleculeReductionWitness (epsilon := epsilon) tau first gamma) :
    MoleculeReductionWitness (epsilon := epsilon) tau second delta where
  reduction := witness.reduction.isoTransport iso paths second.wellFormed
  particleLines := by
    intro targetEdge
    obtain ⟨edge, rfl⟩ := iso.incidenceIso.edgeEquiv.surjective targetEdge
    rw [← iso.incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
      AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle,
      witness.particleLines]
    change iso.incidenceIso.lineIndexEquiv
        (Identity.equivFin (first.data.incidence.lineOfEdge edge)) =
      Identity.equivFin (second.data.incidence.lineOfEdge (iso.incidenceIso.edgeEquiv edge))
    rw [iso.incidenceIso.lineOfEdge_map]
    simp only [RawIncidenceIso.lineIndexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  noUnexpectedPrecollisions := by
    intro time pair window contact
    let originalPair := (distinctLabelPairCongr iso.incidenceIso.lineIndexEquiv).symm pair
    have originalContact : ParticlePairPrecollisionalAt epsilon gamma time originalPair := by
      rw [paths.particlePairPrecollisionalAt_iff epsilon time, Equiv.apply_symm_apply]
      exact contact
    obtain ⟨atom, firstSegment, secondSegment, firstSide, secondSide, clock, particles⟩ :=
      witness.noUnexpectedPrecollisions time originalPair window originalContact
    refine ⟨iso.incidenceIso.collisionAtomEquiv atom,
      iso.incidenceIso.cSkeletonEdgeEquiv firstSegment,
      iso.incidenceIso.cSkeletonEdgeEquiv secondSegment,
      iso.incidenceIso.incidentAtOnSide_map firstSide,
      iso.incidenceIso.incidentAtOnSide_map secondSide, ?_, ?_⟩
    · exact (AssociatedTopologicalReduction.isoTransport_eventTime iso paths
        second.wellFormed witness.reduction atom.1).trans clock
    · have named := congrArg Subtype.val
        ((distinctLabelPairCongr iso.incidenceIso.lineIndexEquiv).apply_symm_apply pair)
      change Sym2.map iso.incidenceIso.lineIndexEquiv originalPair.1 = pair.1 at named
      rw [← named, particles, Sym2.map_mk,
        AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle,
        AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle]

/-- Every original actual witness transports along a complete physical
presentation isomorphism, with all clocks and the Footnote-7 clause. -/
def ActualMoleculeWitness.isoMap
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) =
      first.particleLabel line)
    {initial : Definition51FullConfiguration d N}
    (witness : ActualMoleculeWitness hd positive Lambda Gamma tau first initial) :
    ActualMoleculeWitness hd positive Lambda Gamma tau second initial :=
  witness_isoTransport iso
    (moleculePartialTrajectory_isoConjugate hd positive Lambda Gamma iso labels initial) witness

/-- The genuine actual event is independent of its complete physical
presentation at every initial point, including off-support inputs. -/
theorem actualMoleculeEvent_iso_iff
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (labels : ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) =
      first.particleLabel line)
    (initial : Definition51FullConfiguration d N) :
    actualMoleculeEvent hd positive Lambda Gamma tau first initial ↔
      actualMoleculeEvent hd positive Lambda Gamma tau second initial := by
  constructor
  · rintro ⟨witness⟩
    exact ⟨ActualMoleculeWitness.isoMap iso labels witness⟩
  · rintro ⟨witness⟩
    apply Nonempty.intro (ActualMoleculeWitness.isoMap iso.symm (fun line => ?_) witness)
    simpa only [MoleculeDataIso.symm, RawIncidenceIso.symm, Equiv.apply_symm_apply] using
      (labels (iso.incidenceIso.lineEquiv.symm line)).symm

end
end Boltzmann.HardSphere.Section5ActualAE
