module

public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Estimates.Prop1218ActualPrefixPhysicalState
public import Boltzmann.Molecule.Section10.PhysicalNoTwoRegular

/-!
# Actual realized original entry for the same partial deletion prefix

A genuine associated reduction with nongrazing selected O events supplies
its own absolute-clock Definition 7.3 regular state and Proposition 10.4
NoTwo property through existing physical theorems. These original facts
then propagate along the same actual prefix. No original or target NoTwo,
target regularity, phase alignment, or all-C completion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped NNReal

open Boltzmann.Molecule

/-- The actual physical O-event condition supplies both original regular
contact and original NoTwo, using the reduction's own absolute-clock data. -/
theorem q1218_original_realized_regular_noTwo
    {d particles : ℕ} {source : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d particles} {tau : ℝ≥0}
    (realization : AssociatedTopologicalReduction source epsilon gamma tau)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (nongrazing : ∀ atom : source.incidence.Atom, source.incidence.atomKind atom = .O →
      contactNormalVelocityScalar (gamma (realization.events.eventTime atom))
        (realization.segmentPieceEquiv (source.incidence.maximalOvSegmentOf
          (source.incidence.portEdge (presentations atom).bottomFirst))).1.particle
        (realization.segmentPieceEquiv (source.incidence.maximalOvSegmentOf
          (source.incidence.portEdge (presentations atom).bottomSecond))).1.particle ≠ 0) :
    (∀ atom, (realization.absoluteClockEdgePhase, realization.absoluteClockAtomTimes) ∈
      (presentations atom).definition73RegularContactStateSet epsilon) ∧
      source.incidence.NoTwoOvSegments := by
  have regular := (realization.absoluteClock_regularContact_iff_overlap_nongrazing presentations).mpr nongrazing
  exact ⟨regular, realization.noTwoOvSegments_of_regularContact presentations regular⟩

/-- Read the same actual physical realization after the certified partial
prefix, retaining every original edge and every literal surviving clock. -/
theorem q1218_actual_prefix_realized_state
    {d particles : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d particles} {tau : ℝ≥0}
    (realization : AssociatedTopologicalReduction source epsilon gamma tau)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (nongrazing : ∀ atom : source.incidence.Atom, source.incidence.atomKind atom = .O →
      contactNormalVelocityScalar (gamma (realization.events.eventTime atom))
        (realization.segmentPieceEquiv (source.incidence.maximalOvSegmentOf
          (source.incidence.portEdge (presentations atom).bottomFirst))).1.particle
        (realization.segmentPieceEquiv (source.incidence.maximalOvSegmentOf
          (source.incidence.portEdge (presentations atom).bottomSecond))).1.particle ≠ 0)
    (trace : ODeletionPrefix source target) :
    let state : Definition73AllEdgeRealAssociatedVariables d source.incidence :=
      (realization.absoluteClockEdgePhase, realization.absoluteClockAtomTimes)
    target.incidence.NoTwoOvSegments ∧
      (∀ edge, (trace.stateTransport state).1 (trace.edgeMap edge) = realization.absoluteClockEdgePhase edge) ∧
      (∀ atom, (trace.stateTransport state).2 atom = realization.absoluteClockAtomTimes (trace.retainedAtomEmbedding atom)) ∧
      (∀ targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ atom, trace.stateTransport state ∈
          (targetPresentations atom).definition73RegularContactStateSet epsilon) := by
  intro state
  obtain ⟨regular, noTwo⟩ := q1218_original_realized_regular_noTwo realization presentations nongrazing
  exact ⟨q1218_actual_prefix_noTwo trace noTwo,
    q1218_actual_prefix_phase trace presentations epsilon state regular,
    q1218_actual_prefix_clock trace state,
    q1218_actual_prefix_regularContact trace presentations epsilon state regular⟩

end Boltzmann.HardSphere
