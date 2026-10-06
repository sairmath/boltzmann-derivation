module

public import Boltzmann.Molecule.Definition317GeometricPrescription
public import Boltzmann.HardSphere.HistoryFreeContinuationCollisionGraph
public import Boltzmann.HardSphere.RegularStrictCollisionEventEnumeration

/-!
# Actual event identities of an arbitrary geometric relative prefix

Every relative candidate uses the literal incoming free continuation.
Its original retained ambient atoms therefore correspond bijectively to
ALL actual strict-past collision occurrences of the supplied admissible
history. The map keeps each candidate event time and physical pair.

This applies to every supplied full relative geometric realization, not
only to the canonical actual completed subset. It does not identify two
ambient embeddings, prove descendant closure, or equate their gates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativePrefixEvents
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)

private def retainedCollisionEquiv :
    RetainedSubmoleculeAtom ambient completed ≃ candidate.data.incidence.CollisionAtom where
  toFun atom := ⟨relative.submoleculeRealization.atomEquiv atom, candidate.isCMolecule _⟩
  invFun atom := relative.submoleculeRealization.atomEquiv.symm atom.1
  left_inv atom := relative.submoleculeRealization.atomEquiv.symm_apply_apply atom
  right_inv atom := Subtype.ext (relative.submoleculeRealization.atomEquiv.apply_symm_apply atom.1)

/-- Every retained ambient atom of an arbitrary full geometric relative
candidate is identified with its exact physical STRICT-past collision
occurrence. The equivalence is composed from the supplied incidence and
actual collision correspondences, never chosen from equal cardinalities. -/
def atomEquivStrictPast :
    RetainedSubmoleculeAtom ambient completed ≃
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} :=
  (retainedCollisionEquiv relative).trans
    (candidate.reduction.events.collisionEquiv.trans
      (historyFreeContinuationCollisionOccurrenceEquiv admissible query))

/-- The actual strict occurrence has exactly the supplied candidate atom
clock, with no time permutation or omitted endpoint convention. -/
theorem atomEquivStrictPast_time (atom : RetainedSubmoleculeAtom ambient completed) :
    (atomEquivStrictPast admissible relative atom).1.time =
      candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom) := by
  change (candidate.reduction.events.collisionEquiv (retainedCollisionEquiv relative atom)).time = _
  exact (candidate.reduction.events.collision_time (retainedCollisionEquiv relative atom)).symm

/-- The map preserves the candidate occurrence's intrinsic physical pair,
including repeated collisions of the same pair at distinct event times. -/
theorem atomEquivStrictPast_particlePair (atom : RetainedSubmoleculeAtom ambient completed) :
    (atomEquivStrictPast admissible relative atom).1.particlePair =
      (candidate.reduction.events.collisionEquiv
        ⟨relative.submoleculeRealization.atomEquiv atom, candidate.isCMolecule _⟩).particlePair :=
  historyFreeContinuationCollisionOccurrenceEquiv_particlePair admissible query _

include relative in
/-- Every arbitrary geometric relative witness contains exactly the number
of actual strict-past collision events. This necessary constraint is not
uniqueness of the ambient retained subset or its geometric embedding. -/
theorem card_eq_strictPastCollisionCount
    (regular : RegularTrajectoryOn epsilon gamma query) :
    completed.card = regular.strictPastCollisionCount := by
  have same := Fintype.card_congr ((atomEquivStrictPast regular.admissible relative).trans
    regular.strictPastCollisionOccurrenceEquiv.symm)
  simpa only [Fintype.card_coe, Fintype.card_fin] using same

end
end Boltzmann.Molecule.Definition317RelativePrefixEvents
