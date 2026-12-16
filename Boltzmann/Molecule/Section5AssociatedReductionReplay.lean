module

public import Boltzmann.HardSphere.Section5PrescribedHistoryReplay
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore
public import Boltzmann.Molecule.AssociatedReductionCollisionPair
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# Actual reduction events supply the prescribed replay atoms

Source: Definitions 3.7--3.8 and 3.17, arXiv:2408.07818v3, pp.27--30.
The chronological physical collision event is pulled through the GIVEN
genuine reduction's exact collision equivalence. Its atom, event time and
physical pair are proved to match. The normalized chart is the reduction's
derived actual particle-owner chart, not an arbitrary independent labeling.
This is a semantic bridge for actual reductions, not a reduction oracle.
Terminal events remain excluded from the strict incoming history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
  {gamma : RawTrajectory d data.incidence.lineCount}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)
  (regular : RegularTrajectoryOn epsilon gamma (associatedTransportTime data tau))

/-- The ambient C-atom corresponding to the SAME actual chronologically
enumerated strict collision occurrence. -/
def section5StrictReplayAtom (index : Fin regular.strictPastCollisionCount) :
    data.incidence.CollisionAtom :=
  r.events.collisionEquiv.symm (regular.strictPastCollisionOccurrenceEquiv index).1

/-- The original reduction's clock at the replay atom is the original
sorted physical collision time, without any time alignment premise. -/
theorem section5StrictReplayAtom_time (index : Fin regular.strictPastCollisionCount) :
    r.events.eventTime (r.section5StrictReplayAtom regular index).1 =
      regular.strictPastCollisionTime index := by
  rw [r.events.collision_time]
  exact congrArg (fun event : CollisionOccurrenceOn epsilon gamma
    (associatedTransportTime data tau) => event.time)
      (r.events.collisionEquiv.apply_symm_apply
        (regular.strictPastCollisionOccurrenceEquiv index).1)

/-- Distinct actual chronological events name distinct original C-atoms. -/
theorem section5StrictReplayAtom_injective :
    Function.Injective (fun index => (r.section5StrictReplayAtom regular index).1) := by
  intro first second equal
  apply regular.strictPastCollisionTime.injective
  rw [← r.section5StrictReplayAtom_time regular first,
    ← r.section5StrictReplayAtom_time regular second]
  exact congrArg r.events.eventTime equal

/-- The event's real physical pair intersects the replay atom on its two
actual particle lines in the reduction-induced normalized chart. -/
theorem section5StrictReplayAtom_intersects (index : Fin regular.strictPastCollisionCount) :
    NormalizedParticlePairIntersectsAtAtom data r.lineParticleEquiv
      (distinctParticlePair (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2
        (regular.strictPastCollisionOrderedPair index).2)
      (r.section5StrictReplayAtom regular index).1 := by
  let atom := r.section5StrictReplayAtom regular index
  let presentation := r.moleculeWellFormed.definition73AtomBranchPresentationFamily atom.1
  obtain ⟨normal, collision⟩ :=
    r.exists_collisionAtPair_incomingPieceParticles presentation atom.2
  have timeEq : r.events.eventTime atom.1 = regular.strictPastCollisionTime index :=
    r.section5StrictReplayAtom_time regular index
  rw [timeEq] at collision
  have pairEq :=
    (regular.strictPastCollisionOccurrenceEquiv index).1.particlePair_eq_of_collisionAtPair
      collision
  rw [regular.strictPastCollisionOrderedPair_particlePair index,
    r.segmentPiece_particle_eq_lineParticle,
    r.segmentPiece_particle_eq_lineParticle] at pairEq
  refine ⟨data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst),
    data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond),
    pairEq, ?_, ?_⟩
  · exact ⟨presentation.bottomFirst,
      ((data.incidence.mem_bottomPortsAt atom.1 _).mp presentation.bottomFirst_mem).1, rfl⟩
  · exact ⟨presentation.bottomSecond,
      ((data.incidence.mem_bottomPortsAt atom.1 _).mp presentation.bottomSecond_mem).1, rfl⟩

/-- Readiness follows from actual reduction parent-time order at the real
event time. It is not a hypothesis chosen to make replay succeed. -/
theorem section5StrictReplayAtom_enabled (index : Fin regular.strictPastCollisionCount) :
    IsEnabledNextCollisionAtom data
      (r.completedBefore (regular.strictPastCollisionTime index))
      (r.section5StrictReplayAtom regular index).1 := by
  rw [← r.section5StrictReplayAtom_time regular index]
  exact r.isEnabledNextCollisionAtom_completedBefore (r.section5StrictReplayAtom regular index)

/-- Every strictly completed atom of a C-only actual reduction is the
atom of a literal earlier chronological event, and conversely. -/
theorem section5_completedBefore_iff_exists_strictReplayAtom
    (onlyC : data.IsCMolecule) (time : ℝ≥0)
    (bounded : time ≤ associatedTransportTime data tau) (atom : data.incidence.Atom) :
    atom ∈ r.completedBefore time ↔
      ∃ index : Fin regular.strictPastCollisionCount,
        (r.section5StrictReplayAtom regular index).1 = atom ∧
          regular.strictPastCollisionTime index < time := by
  classical
  simp only [completedBefore, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro before
    let event := r.events.collisionEquiv ⟨atom, onlyC atom⟩
    have eventTime : event.time = r.events.eventTime atom :=
      (r.events.collision_time ⟨atom, onlyC atom⟩).symm
    let strictEvent : {event : CollisionOccurrenceOn epsilon gamma
        (associatedTransportTime data tau) // event.time < associatedTransportTime data tau} :=
      ⟨event, by rw [eventTime]; exact before.trans_le bounded⟩
    obtain ⟨index, same⟩ := regular.strictPastCollisionOccurrenceEquiv.surjective strictEvent
    have atomEq : r.section5StrictReplayAtom regular index = ⟨atom, onlyC atom⟩ := by
      apply r.events.collisionEquiv.injective
      rw [section5StrictReplayAtom, Equiv.apply_symm_apply]
      exact congrArg Subtype.val same
    refine ⟨index, congrArg Subtype.val atomEq, ?_⟩
    rw [← r.section5StrictReplayAtom_time regular index, atomEq]
    exact before
  · rintro ⟨index, same, before⟩
    rw [← same, r.section5StrictReplayAtom_time regular index]
    exact before

end
end Boltzmann.Molecule.AssociatedTopologicalReduction

