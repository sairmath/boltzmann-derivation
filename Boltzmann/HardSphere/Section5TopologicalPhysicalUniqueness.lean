module

public import Boltzmann.HardSphere.Section5TopologicalMoleculePresentation
public import Boltzmann.Molecule.CanonicalCReductionUniqueness

/-!
# Actual same-input uniqueness on a fixed complete root marking

Two body witnesses on the same physical particle set use the same actual
subset dynamics in different line charts. The existing normalized C-reduction
uniqueness theorem is applied after the original particle-chart transport.
Free ends, absent initial links and the single fixed all-root marking are
explicit carrier conditions. There is no sum over root markings and no
uniqueness assertion on the older unrestricted decorated carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem sameSet_paths
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) {first second : Definition53OneLayerCMolecule N ell}
    (same : first.particleSet = second.particleSet) (initial : Definition51FullConfiguration d N) :
    ∃ particles : Fin first.data.incidence.lineCount ≃ Fin second.data.incidence.lineCount,
      TrajectoryConjugate (moleculePartialTrajectory hd positive Lambda Gamma first initial)
        (moleculePartialTrajectory hd positive Lambda Gamma second initial) particles ∧
      ∀ line, second.particleLabel (Identity.equivFin.symm (particles (Identity.equivFin line))) =
        first.particleLabel line := by
  rcases second with ⟨data, wf, isC, layer, lower, upper, subset, names⟩
  dsimp only at same ⊢
  subst subset
  let second : Definition53OneLayerCMolecule N ell := ⟨data, wf, isC, layer, lower, upper, first.particleSet, names⟩
  let particles := first.lineToSubsetIndexEquiv.trans second.lineToSubsetIndexEquiv.symm
  refine ⟨particles, ?_, ?_⟩
  · intro time particle
    change subsetRawTrajectory hd positive Lambda Gamma first.particleSet
        (definition51RestrictConfiguration first.particleSet initial) time (first.lineToSubsetIndexEquiv particle) =
      subsetRawTrajectory hd positive Lambda Gamma first.particleSet
        (definition51RestrictConfiguration first.particleSet initial) time
        (second.lineToSubsetIndexEquiv (second.lineToSubsetIndexEquiv.symm (first.lineToSubsetIndexEquiv particle)))
    rw [Equiv.apply_symm_apply]
  · intro line
    change (names (Identity.equivFin.symm (particles (Identity.equivFin line)))).1 = (first.lineLabelEquiv line).1
    have named : names (Identity.equivFin.symm (particles (Identity.equivFin line))) = first.lineLabelEquiv line := by
      simp only [particles, Definition53OneLayerCMolecule.lineToSubsetIndexEquiv,
        Equiv.trans_apply, Equiv.symm_trans_apply, second, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val named

private theorem reindexed_owner
    {d n k : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d n} {delta : RawTrajectory d k} {particles : Fin n ≃ Fin k}
    (paths : TrajectoryConjugate gamma delta particles)
    (r : AssociatedTopologicalReduction data epsilon gamma tau) (line : data.incidence.Line) :
    (r.isoTransport (MoleculeDataIso.refl data) paths r.moleculeWellFormed).lineParticle line =
      particles (r.lineParticle line) := by
  let edge := (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have moved := AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle
    (MoleculeDataIso.refl data) paths r.moleculeWellFormed r (data.incidence.maximalOvSegmentOf edge)
  rw [(MoleculeDataIso.refl data).incidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf] at moved
  change ((r.isoTransport (MoleculeDataIso.refl data) paths r.moleculeWellFormed).segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf edge)).1.particle =
    particles ((r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle) at moved
  rw [(r.isoTransport (MoleculeDataIso.refl data) paths r.moleculeWellFormed).segmentPiece_particle_eq_lineParticle,
    r.segmentPiece_particle_eq_lineParticle, r.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at moved
  exact moved

/-- Actual body witnesses at the same physical input select the same
free-ended C-molecule, up to complete data isomorphism preserving every
particle label, when a single all-root marking is fixed. The incidence
comparison is the existing actual normalized-reduction uniqueness theorem. -/
theorem actualTopologicalMoleculeEvent_normalized_unique
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    {first second : Definition53OneLayerCMolecule N ell}
    (sameSet : first.particleSet = second.particleSet)
    (firstFull : first.data.IsFull) (secondFull : second.data.IsFull)
    (firstNoLinks : first.data.incidence.linkCount = 0)
    (secondNoLinks : second.data.incidence.linkCount = 0)
    (firstRoots : ∀ line, first.data.layers.IsRootLine line)
    (secondRoots : ∀ line, second.data.layers.IsRootLine line)
    {initial : Definition51FullConfiguration d N}
    (firstEvent : actualTopologicalMoleculeEvent hd positive Lambda Gamma tau first initial)
    (secondEvent : actualTopologicalMoleculeEvent hd positive Lambda Gamma tau second initial) :
    ∃ iso : MoleculeDataIso first.data second.data,
      ∀ line, second.particleLabel (iso.incidenceIso.lineEquiv line) = first.particleLabel line := by
  obtain ⟨firstWitness⟩ := firstEvent
  obtain ⟨secondWitness⟩ := secondEvent
  obtain ⟨particles, paths, labels⟩ := sameSet_paths hd positive Lambda Gamma sameSet initial
  let firstReduction := firstWitness.reduction.isoTransport (MoleculeDataIso.refl first.data)
    paths first.wellFormed
  have firstOwner (line : first.data.incidence.Line) :
      firstReduction.lineParticle line = (Identity.equivFin.trans particles) line := by
    have moved := reindexed_owner paths firstWitness.reduction line
    rw [show firstWitness.reduction.lineParticle line = Identity.equivFin line from
      DFunLike.congr_fun firstWitness.lineParticleEquiv_eq line] at moved
    exact moved
  have secondOwner (line : second.data.incidence.Line) :
      secondWitness.reduction.lineParticle line = Identity.equivFin line :=
    DFunLike.congr_fun secondWitness.lineParticleEquiv_eq line
  obtain ⟨iso, owners⟩ := exists_normalizedC_dataIso (ell := ell) firstReduction secondWitness.reduction
    first.isCMolecule second.isCMolecule firstFull secondFull firstNoLinks secondNoLinks
    first.lowestLayer_eq first.highestLayer_eq second.lowestLayer_eq second.highestLayer_eq
    firstRoots secondRoots (Identity.equivFin.trans particles) Identity.equivFin firstOwner secondOwner
  refine ⟨iso, fun line => ?_⟩
  have owner : iso.incidenceIso.lineEquiv line = Identity.equivFin.symm (particles (Identity.equivFin line)) := by
    apply Identity.equivFin.injective
    rw [Equiv.apply_symm_apply]
    exact owners line
  rw [owner]
  exact labels line

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
