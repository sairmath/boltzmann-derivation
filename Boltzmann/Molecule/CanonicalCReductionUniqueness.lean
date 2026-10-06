module

public import Boltzmann.Molecule.CanonicalCReductionIncidence
public import Boltzmann.Molecule.CanonicalCReductionIncidenceIso
public import Boltzmann.Molecule.AllODeletionNormalForm
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Uniqueness of a normalized physical C-reduction

Both reductions represent the SAME actual trajectory with all its physical
particles. The normalization is explicit: C atoms only, free ends, one
complete physical layer, all lines terminal roots, and no links. Genuine
particle charts must agree with the physical owners read from each
reduction. The result is an exact molecule-data isomorphism preserving those
physical particles, and hence the original physical labeled isomorphism.

This does not change the wider decorated carrier or assert its (5.2) sum.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem cast_touches_iff {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {T T' : ℝ≥0} (h : T = T')
    (piece : MaximalTrajectoryLinearPiece gamma T)
    (event : CollisionOccurrenceOn epsilon gamma T) (side : Side) :
    (maximalPieceHorizonCast h piece).1.TouchesCollisionOnSide side
        (collisionOccurrenceHorizonCast h event) ↔
      piece.1.TouchesCollisionOnSide side event := by
  subst h
  rfl

private theorem singleton_layer_value {bounds : LayerBounds} {ell : ℕ}
    (lo : bounds.ellLo = ell) (hi : bounds.ellHi = ell)
    (layer : AtomLayer bounds) : layer.1 = ell := by
  have lower := layer.lower_le
  have upper := layer.le_upper
  omega

/-- Two actual reductions of the same physical path determine the same
normalized C-molecule up to exact data isomorphism. Incidence is recovered
from the real collision/linear-piece correspondence, not assumed. -/
theorem exists_normalizedC_dataIso {d N ell : ℕ} {source target : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction source epsilon gamma tau)
    (s : AssociatedTopologicalReduction target epsilon gamma tau)
    (sourceC : source.IsCMolecule) (targetC : target.IsCMolecule)
    (sourceFull : source.IsFull) (targetFull : target.IsFull)
    (sourceNoLinks : source.incidence.linkCount = 0)
    (targetNoLinks : target.incidence.linkCount = 0)
    (sourceLo : source.layers.bounds.ellLo = ell)
    (sourceHi : source.layers.bounds.ellHi = ell)
    (targetLo : target.layers.bounds.ellLo = ell)
    (targetHi : target.layers.bounds.ellHi = ell)
    (sourceRoots : ∀ line, source.layers.IsRootLine line)
    (targetRoots : ∀ line, target.layers.IsRootLine line)
    (sourceParticles : source.incidence.Line ≃ Fin N)
    (targetParticles : target.incidence.Line ≃ Fin N)
    (sourcePhysical : ∀ line, r.lineParticle line = sourceParticles line)
    (targetPhysical : ∀ line, s.lineParticle line = targetParticles line) :
    ∃ iso : MoleculeDataIso source target,
      ∀ line, targetParticles (iso.incidenceIso.lineEquiv line) = sourceParticles line := by
  have bounds : source.layers.bounds = target.layers.bounds := by
    cases hs : source.layers.bounds with
    | mk lo hi nonempty =>
      cases ht : target.layers.bounds with
      | mk lo' hi' nonempty' =>
        simp only [hs] at sourceLo sourceHi
        simp only [ht] at targetLo targetHi
        congr <;> omega
  let horizon := associatedTransportTime_eq_of_bounds bounds tau
  let atoms : source.incidence.Atom ≃ target.incidence.Atom :=
    sourceC.cAtomEquivAtom.symm.trans (r.events.collisionEquiv.trans
      ((collisionOccurrenceHorizonCast horizon).trans
        (s.events.collisionEquiv.symm.trans targetC.cAtomEquivAtom)))
  let edges : source.incidence.Edge ≃ target.incidence.Edge :=
    sourceC.cSkeletonEdgeEquivEdge.symm.trans (r.segmentPieceEquiv.trans
      ((maximalPieceHorizonCast horizon).trans
        (s.segmentPieceEquiv.symm.trans targetC.cSkeletonEdgeEquivEdge)))
  let lines : source.incidence.Line ≃ target.incidence.Line :=
    sourceParticles.trans targetParticles.symm
  have event (atom : source.incidence.Atom) :
      s.events.collisionEquiv ⟨atoms atom, targetC (atoms atom)⟩ =
        collisionOccurrenceHorizonCast horizon
          (r.events.collisionEquiv ⟨atom, sourceC atom⟩) := by
    change s.events.collisionEquiv (s.events.collisionEquiv.symm _) = _
    exact s.events.collisionEquiv.apply_symm_apply _
  have piece (edge : source.incidence.Edge) :
      s.segmentPieceEquiv (target.incidence.maximalOvSegmentOf (edges edge)) =
        maximalPieceHorizonCast horizon
          (r.segmentPieceEquiv (source.incidence.maximalOvSegmentOf edge)) := by
    change s.segmentPieceEquiv
      (targetC.cSkeletonEdgeEquivEdge.symm (targetC.cSkeletonEdgeEquivEdge _)) = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  have owners (edge : source.incidence.Edge) :
      target.incidence.lineOfEdge (edges edge) = lines (source.incidence.lineOfEdge edge) := by
    apply targetParticles.injective
    change targetParticles (target.incidence.lineOfEdge (edges edge)) =
      targetParticles (targetParticles.symm (sourceParticles (source.incidence.lineOfEdge edge)))
    rw [Equiv.apply_symm_apply, ← targetPhysical, ← sourcePhysical,
      ← s.segmentPiece_particle_eq_lineParticle, ← r.segmentPiece_particle_eq_lineParticle,
      piece, maximalPieceHorizonCast_particle]
  have incident (atom : source.incidence.Atom) (edge : source.incidence.Edge) (side : Side) :
      source.incidence.EdgeAtAtomOnSide atom side edge ↔
        target.incidence.EdgeAtAtomOnSide (atoms atom) side (edges edge) := by
    rw [r.edge_incidence_iff_touches sourceC, s.edge_incidence_iff_touches targetC,
      piece, event, cast_touches_iff]
  let raw := fullRawIncidenceIsoOfIncidence r.moleculeWellFormed s.moleculeWellFormed
    sourceFull targetFull sourceNoLinks targetNoLinks atoms edges lines
    (fun atom => (targetC (atoms atom)).trans (sourceC atom).symm) owners incident
  let iso : MoleculeDataIso source target := {
    incidenceIso := raw
    bounds_eq := bounds
    atomLayer_map := fun atom =>
      (singleton_layer_value targetLo targetHi _).trans
        (singleton_layer_value sourceLo sourceHi (source.layers.atomLayer atom)).symm
    startLayer_map := fun line =>
      (singleton_layer_value targetLo targetHi _).trans
        (singleton_layer_value sourceLo sourceHi (source.layers.startLayer line)).symm
    finishLayer_map := fun line => by
      rw [targetRoots, sourceRoots]
      rfl
    linkEnds_map := fun link => by
      have index := (Identity.equivFin link).isLt
      change (Identity.equivFin link).val < source.incidence.linkCount at index
      omega }
  refine ⟨iso, fun line => ?_⟩
  change targetParticles (targetParticles.symm (sourceParticles line)) = sourceParticles line
  exact targetParticles.apply_symm_apply _

/-- The same-path normalized uniqueness preserves the original natural
particle labels on every line, so it is also the paper's labeled
isomorphism. The common label reader only records the actual particle names. -/
theorem nonempty_normalizedC_physicalLabeledIso {d N ell : ℕ}
    {source target : LabeledMolecule} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction source.data epsilon gamma tau)
    (s : AssociatedTopologicalReduction target.data epsilon gamma tau)
    (sourceC : source.data.IsCMolecule) (targetC : target.data.IsCMolecule)
    (sourceFull : source.data.IsFull) (targetFull : target.data.IsFull)
    (sourceNoLinks : source.data.incidence.linkCount = 0)
    (targetNoLinks : target.data.incidence.linkCount = 0)
    (sourceLo : source.data.layers.bounds.ellLo = ell)
    (sourceHi : source.data.layers.bounds.ellHi = ell)
    (targetLo : target.data.layers.bounds.ellLo = ell)
    (targetHi : target.data.layers.bounds.ellHi = ell)
    (sourceRoots : ∀ line, source.data.layers.IsRootLine line)
    (targetRoots : ∀ line, target.data.layers.IsRootLine line)
    (sourceParticles : source.data.incidence.Line ≃ Fin N)
    (targetParticles : target.data.incidence.Line ≃ Fin N)
    (sourcePhysical : ∀ line, r.lineParticle line = sourceParticles line)
    (targetPhysical : ∀ line, s.lineParticle line = targetParticles line)
    (particleLabel : Fin N → ℕ)
    (sourceLabels : ∀ line, source.labels line = particleLabel (sourceParticles line))
    (targetLabels : ∀ line, target.labels line = particleLabel (targetParticles line)) :
    Nonempty (PhysicalLabeledMoleculeIso source target) := by
  obtain ⟨iso, particles⟩ := exists_normalizedC_dataIso r s sourceC targetC
    sourceFull targetFull sourceNoLinks targetNoLinks sourceLo sourceHi targetLo targetHi
    sourceRoots targetRoots sourceParticles targetParticles sourcePhysical targetPhysical
  exact ⟨{
    dataIso := iso
    label_map := fun line => (targetLabels _).trans
      ((congrArg particleLabel (particles line)).trans (sourceLabels line).symm) }⟩
end
end Boltzmann.Molecule
