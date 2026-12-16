module

public import Boltzmann.Molecule.Section14ErrorDeletionReduction
public import Boltzmann.Molecule.AssociatedReductionClockOrigin
public import Boltzmann.Molecule.Definition73ODeletionRetainedRegularity

/-!
# The deleted physical reduction reads the actual retained contact state

The Section 14 error deletion keeps each original virtual edge phase and
absolute retained clock. Its reduction therefore has the regular contacts
already proved for the actual upper-representative deletion. No target
physical realization or target-contact premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion
open Classical HardSphere
open scoped NNReal
noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)
  {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction source epsilon gamma tau)

private theorem virtual_cast {T T' : ℝ≥0} (h : T = T')
    (piece : MaximalTrajectoryLinearPiece gamma T) :
    ((maximalPieceHorizonCast h) piece).val.virtualPhase = piece.val.virtualPhase := by
  subst h
  rfl

/-- Every deletion image keeps its literal original absolute virtual phase. -/
theorem section14Reduction_absolutePhase (edge : source.incidence.Edge) :
    (deletion.section14Reduction r).absoluteClockEdgePhase (deletion.edgeMap edge) =
      r.absoluteClockEdgePhase edge := by
  unfold AssociatedTopologicalReduction.absoluteClockEdgePhase
    AssociatedTopologicalReduction.localClockEdgePhase AssociatedTopologicalReduction.realClockOrigin
  change Kinetic.freeTransport (-(((target.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)))
    (((maximalPieceHorizonCast (associatedTransportTime_eq_of_bounds deletion.bounds_eq tau))
      (r.segmentPieceEquiv (deletion.cSkeletonEdgeEquiv.symm
        (target.incidence.maximalOvSegmentOf (deletion.edgeMap edge))))).val.virtualPhase) = _
  rw [← deletion.cSkeletonEdgeEquiv_maximalOvSegmentOf, Equiv.symm_apply_apply,
    virtual_cast, ← deletion.bounds_eq]

/-- Absolute clocks use the unchanged original layer origin. -/
theorem section14Reduction_absoluteTime (atom : target.incidence.Atom) :
    (deletion.section14Reduction r).absoluteClockAtomTimes atom =
      r.absoluteClockAtomTimes (deletion.atomEquiv.symm atom).val := by
  change (r.events.eventTime (deletion.atomEquiv.symm atom).val : ℝ) +
      ((target.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ) = _
  rw [← deletion.bounds_eq]
  rfl

/-- Regularity of the original physical contacts gives regularity for the
same physical trajectory after the actual supplied O is removed. -/
theorem section14Reduction_regularContact
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
      (sourcePresentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, ((deletion.section14Reduction r).absoluteClockEdgePhase,
        (deletion.section14Reduction r).absoluteClockAtomTimes) ∈
      (targetPresentations atom).definition73RegularContactStateSet epsilon := by
  have phase : (deletion.section14Reduction r).absoluteClockEdgePhase =
      deletion.upperRepresentativePhaseTransport r.absoluteClockEdgePhase := by
    funext edge
    obtain ⟨old, rfl⟩ := deletion.edgeMap_surjective edge
    exact (deletion.section14Reduction_absolutePhase r old).trans
      (deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular sourcePresentations epsilon
        (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) regular old).symm
  have times : (deletion.section14Reduction r).absoluteClockAtomTimes =
      fun atom => r.absoluteClockAtomTimes (deletion.atomEquiv.symm atom).val :=
    funext (deletion.section14Reduction_absoluteTime r)
  rw [phase, times]
  exact deletion.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
    sourcePresentations targetPresentations epsilon (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) regular

end
end Boltzmann.Molecule.ODeletion
