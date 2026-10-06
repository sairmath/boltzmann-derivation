module

public import Boltzmann.Molecule.Definition317RelativePrefixEvents
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore

/-!
# Comparing arbitrary geometric prefix events with actual original atoms

For an actual original C-reduction, its strict completed atoms are exactly
the physical strict-past collision occurrences. Composing that reader with
an ARBITRARY relative geometric candidate gives a literal event bijection
from its retained ambient atoms to the actual completed original atoms.
The corresponding event times agree, and so do the two cardinalities.

The resulting map is not asserted to fix ambient atom identities. In
particular equal event counts do not supply relative-embedding uniqueness,
descendant closure, equality of completed subsets, or a reverse gate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeActualPrefixEvents
open Classical Boltzmann.HardSphere Definition317RelativePrefixEvents
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}

private def actualCompletedEquivStrictPast
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau) :
    RetainedSubmoleculeAtom ambient (whole.completedBefore query) ≃
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} where
  toFun atom := by
    let event := whole.events.collisionEquiv ⟨atom.1, onlyC atom.1⟩
    have timeEq : event.time = whole.events.eventTime atom.1 :=
      (whole.events.collision_time ⟨atom.1, onlyC atom.1⟩).symm
    have before : event.time < query := by
      rw [timeEq]
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using atom.2
    exact ⟨⟨event.time, ⟨zero_le, before.le⟩, event.collisionAt⟩, before⟩
  invFun event := by
    let fullEvent : CollisionOccurrenceOn epsilon gamma (associatedTransportTime ambient tau) :=
      ⟨event.1.time, ⟨zero_le, event.1.time_mem_window.2.trans bounded⟩, event.1.collisionAt⟩
    let atom := whole.events.collisionEquiv.symm fullEvent
    have timeEq : whole.events.eventTime atom.1 = event.1.time :=
      (whole.events.collision_time atom).trans
        (congrArg (fun value => value.time) (whole.events.collisionEquiv.apply_symm_apply fullEvent))
    refine ⟨atom.1, ?_⟩
    simp only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
      Finset.mem_univ, true_and, timeEq]
    exact event.2
  left_inv atom := by
    apply Subtype.ext
    change (whole.events.collisionEquiv.symm (whole.events.collisionEquiv ⟨atom.1, onlyC atom.1⟩)).1 = atom.1
    rw [Equiv.symm_apply_apply]
  right_inv event := by
    apply Subtype.ext
    apply Subtype.ext
    change (whole.events.collisionEquiv
      (whole.events.collisionEquiv.symm
        (⟨event.1.time, ⟨zero_le, event.1.time_mem_window.2.trans bounded⟩,
          event.1.collisionAt⟩ : CollisionOccurrenceOn epsilon gamma (associatedTransportTime ambient tau)))).time = event.1.time
    rw [Equiv.apply_symm_apply]
    rfl

private theorem actualCompletedEquivStrictPast_time
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau)
    (atom : RetainedSubmoleculeAtom ambient (whole.completedBefore query)) :
    (actualCompletedEquivStrictPast whole onlyC bounded atom).1.time = whole.events.eventTime atom.1 :=
  (whole.events.collision_time ⟨atom.1, onlyC atom.1⟩).symm

variable {labels : NormalizedLineLabeling ambient.incidence}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
variable (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
variable (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau)

/-- Every arbitrary relative prefix maps to the actual original strict
completed atoms via the SAME physical events. This is a constructed event
bijection, not a claim that the arbitrary ambient embedding is the identity. -/
def atomEquivActualCompleted :
    RetainedSubmoleculeAtom ambient completed ≃
      RetainedSubmoleculeAtom ambient (whole.completedBefore query) :=
  (atomEquivStrictPast admissible relative).trans
    (actualCompletedEquivStrictPast whole onlyC bounded).symm

/-- The matched actual ORIGINAL atom clock is precisely the arbitrary
candidate's event clock. The original width and strict query remain fixed. -/
theorem atomEquivActualCompleted_time (atom : RetainedSubmoleculeAtom ambient completed) :
    whole.events.eventTime (atomEquivActualCompleted admissible relative whole onlyC bounded atom).1 =
      candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom) := by
  have read := actualCompletedEquivStrictPast_time whole onlyC bounded
    (atomEquivActualCompleted admissible relative whole onlyC bounded atom)
  have inverse : actualCompletedEquivStrictPast whole onlyC bounded
      (atomEquivActualCompleted admissible relative whole onlyC bounded atom) =
      atomEquivStrictPast admissible relative atom :=
    (actualCompletedEquivStrictPast whole onlyC bounded).apply_symm_apply _
  rw [inverse] at read
  exact read.symm.trans (atomEquivStrictPast_time admissible relative atom)

include admissible relative onlyC bounded in
/-- Any arbitrary relative prefix contains the SAME NUMBER of ambient
atoms as the actual strict completed set. No equality of those sets or
identity of the event bijection is inferred from this cardinality. -/
theorem card_eq_actual_completedBefore :
    completed.card = (whole.completedBefore query).card := by
  have same := Fintype.card_congr (atomEquivActualCompleted admissible relative whole onlyC bounded)
  simpa only [Fintype.card_coe] using same

end
end Boltzmann.Molecule.Definition317RelativeActualPrefixEvents
