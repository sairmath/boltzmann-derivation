module

public import Boltzmann.Molecule.CanonicalCReductionIncidence
public import Boltzmann.Molecule.FullIncidenceReconstructionWithLinks
public import Boltzmann.Molecule.AssociatedReductionIsoTransport
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv
public import Boltzmann.Molecule.AllODeletionNormalForm
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly

/-!
# Incidence comparison of actual C reductions with original links

Two actual full C reductions of the same physical trajectory determine
their atom and edge equivalences through the actual collision and maximal
piece equivalences. The existing reverse incidence theorem then supplies
the exact side-incidence correspondence, including repeated collision pairs.
Port and full edge-form reconstruction reuses the existing proof.

The original link equivalence is retained. No link-free, all-root or
single-layer normalization is imposed. This theorem deliberately concludes
raw incidence and physical clock/particle compatibility; original layer,
root and link-endpoint compatibility must be established separately before
claiming a molecule-data isomorphism.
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

/-- Actual common-path geometry determines full raw incidence without
discarding links or normalizing roots. Exact clock and physical-owner
readers accompany the constructed isomorphism. Layer decoration and link
endpoints are not inferred from a trajectory alone. -/
theorem exists_actualFullC_incidenceIso
    {d N : ℕ} {source target : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction source epsilon gamma tau)
    (s : AssociatedTopologicalReduction target epsilon gamma tau)
    (sourceC : source.IsCMolecule) (targetC : target.IsCMolecule)
    (sourceFull : source.IsFull) (targetFull : target.IsFull)
    (bounds : source.layers.bounds = target.layers.bounds)
    (sourceParticles : source.incidence.Line ≃ Fin N)
    (targetParticles : target.incidence.Line ≃ Fin N)
    (sourcePhysical : ∀ line, r.lineParticle line = sourceParticles line)
    (targetPhysical : ∀ line, s.lineParticle line = targetParticles line)
    (links : source.incidence.Link ≃ target.incidence.Link) :
    ∃ iso : RawIncidenceIso source.incidence target.incidence,
      (∀ line, targetParticles (iso.lineEquiv line) = sourceParticles line) ∧
      (∀ atom, s.events.eventTime (iso.atomEquiv atom) = r.events.eventTime atom) ∧
      iso.linkEquiv = links := by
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
  let iso := fullRawIncidenceIsoOfIncidenceWithLinks r.moleculeWellFormed s.moleculeWellFormed
    sourceFull targetFull atoms edges lines links
    (fun atom => (targetC (atoms atom)).trans (sourceC atom).symm) owners incident
  refine ⟨iso, ?_, ?_, rfl⟩
  · intro line
    exact targetParticles.apply_symm_apply (sourceParticles line)
  · intro atom
    have clock := congrArg (fun occurrence => occurrence.time) (event atom)
    change (s.events.collisionEquiv ⟨atoms atom, targetC (atoms atom)⟩).time =
      (r.events.collisionEquiv ⟨atom, sourceC atom⟩).time at clock
    exact (s.events.collision_time _).trans (clock.trans (r.events.collision_time _).symm)

end
end Boltzmann.Molecule
