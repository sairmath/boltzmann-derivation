module

public import Boltzmann.HardSphere.Section5ActualPossibleOverlapChronology
public import Boltzmann.Molecule.AssociatedReductionCollisionPair
public import Boltzmann.Molecule.AssociatedReductionCollisionTimeInjectivity

/-!
# Actual possible overlaps are separated from every original C clock

At an original C event the two contact lines lie in one original component.
A possible overlap joins distinct original components. Unique geometric
contact pairs therefore exclude equality of their times, including a C
event on a third component. This is a pointwise consequence of the actual
ambient reduction and contact regularity already produced from component
BODY witnesses; there is no additional exceptional-set hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- A genuine native contact of an original possible overlap is not at
ANY C-atom time of the original ambient reduction. Both orientations of
the unique contact pair preserve the original component contradiction. -/
theorem possibleOverlap_nativeContact_time_ne_CAtom
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    {epsilon : ℝ} {tau time : ℝ≥0}
    {gamma : RawTrajectory d base.1.data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
    (named : reduction.lineParticleEquiv = Identity.equivFin)
    (overlap : Definition510PossibleOverlap base)
    (contact : Precollisional epsilon
      (gamma time (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.firstEdge)))
      (gamma time (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.secondEdge))))
    (unique : HasUniqueContactPair epsilon (gamma time))
    (atom : base.1.data.incidence.Atom) : time ≠ reduction.events.eventTime atom := by
  intro sameTime
  let presentation := base.1.wellFormed.definition73AtomBranchPresentationFamily atom
  let firstEdge := base.1.data.incidence.portEdge presentation.bottomFirst
  let secondEdge := base.1.data.incidence.portEdge presentation.bottomSecond
  have firstAt : base.1.data.incidence.EdgeAtAtomOnSide atom .bottom firstEdge := by
    rw [base.1.data.incidence.edgeAtAtomOnSide_iff]
    have port := (base.1.data.incidence.mem_bottomPortsAt _ _).mp presentation.bottomFirst_mem
    exact ⟨presentation.bottomFirst, port.1, port.2, rfl⟩
  have secondAt : base.1.data.incidence.EdgeAtAtomOnSide atom .bottom secondEdge := by
    rw [base.1.data.incidence.edgeAtAtomOnSide_iff]
    have port := (base.1.data.incidence.mem_bottomPortsAt _ _).mp presentation.bottomSecond_mem
    exact ⟨presentation.bottomSecond, port.1, port.2, rfl⟩
  have sameComponent : base.1.data.incidence.moleculeComponentOfEdge firstEdge =
      base.1.data.incidence.moleculeComponentOfEdge secondEdge :=
    (base.1.data.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr
      (Relation.EqvGen.rel _ _ ⟨atom, .bottom, .bottom, firstAt, secondAt⟩)
  obtain ⟨normal, collision⟩ := reduction.exists_collisionAtPair_incomingPieceParticles
    presentation (base.1.isCMolecule atom)
  rw [reduction.segmentPiece_particle_eq_lineParticle,
    reduction.segmentPiece_particle_eq_lineParticle,
    ← reduction.lineParticleEquiv_apply, ← reduction.lineParticleEquiv_apply, named,
    ← sameTime] at collision
  obtain ⟨overlapNormal, overlapContact⟩ := contact
  have pair := unique _ _ _ _
    (Identity.equivFin.injective.ne overlap.firstLine_ne_secondLine)
    collision.precollisional.1
    (contactAtNormal_dist reduction.epsilon_pos.le overlapContact.1)
    (contactAtNormal_dist reduction.epsilon_pos.le collision.precollisional.2.1)
  apply overlap.endpoint_components_ne
  rw [definition510BaseClusterOfEdge_eq_clusterOfLine base,
    definition510BaseClusterOfEdge_eq_clusterOfLine base] at sameComponent ⊢
  rcases pair with direct | swapped
  · rw [Identity.equivFin.injective direct.1, Identity.equivFin.injective direct.2]
    exact sameComponent
  · rw [Identity.equivFin.injective swapped.1, Identity.equivFin.injective swapped.2]
    exact sameComponent.symm

/-- The same actual contact is a genuine overlap of the ambient history:
every velocity is continuous there, because any discontinuity would be a
C occurrence represented by the complete original collision equivalence. -/
theorem possibleOverlap_nativeContact_isOverlap
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    {epsilon : ℝ} {tau time : ℝ≥0}
    {gamma : RawTrajectory d base.1.data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
    (named : reduction.lineParticleEquiv = Identity.equivFin)
    (overlap : Definition510PossibleOverlap base)
    (contact : Precollisional epsilon
      (gamma time (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.firstEdge)))
      (gamma time (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.secondEdge))))
    (unique : HasUniqueContactPair epsilon (gamma time)) (bounded : time ≤ tau) :
    ∃ normal : Velocity d,
      OverlapAtPair epsilon gamma time
        (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.firstEdge))
        (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.secondEdge)) normal := by
  have separated := possibleOverlap_nativeContact_time_ne_CAtom base reduction named overlap contact unique
  have inWindow : time ∈ associatedReductionTimeWindow base.1.data tau := by
    simpa only [associatedReductionTimeWindow, base.1.associatedTransportTime_eq] using
      (show time ∈ Set.Icc 0 tau from ⟨zero_le, bounded⟩)
  have continuous (particle : Fin base.1.data.incidence.lineCount) :
      VelocityContinuousAt gamma particle time := by
    by_contra discontinuous
    have collision := reduction.trajectoryAdmissible.collisionLaw inWindow ⟨particle, discontinuous⟩
    let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime base.1.data tau) :=
      ⟨time, inWindow, collision⟩
    let atom := reduction.events.collisionEquiv.symm event
    apply separated atom.1
    rw [reduction.events.collision_time]
    exact (congrArg (fun occurrence : CollisionOccurrenceOn epsilon gamma
      (associatedTransportTime base.1.data tau) => occurrence.time)
        (reduction.events.collisionEquiv.apply_symm_apply event)).symm
  obtain ⟨normal, pre⟩ := contact
  exact ⟨normal, ⟨⟨Identity.equivFin.injective.ne overlap.firstLine_ne_secondLine, pre⟩,
    continuous _, continuous _⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
