module

public import Boltzmann.Estimates.Prop1218ActualRealizedEntry
public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData

/-!
# Identify the same original D with an actual physical realization

The original D remains the supplied record. Literal equalities identify
its epsilon, phases, clocks and layer readers with an actual associated
reduction, and its initial links with the original molecule's actual links.
Nongrazing original O events derive D's regular contact condition. The same
prefix transport then equals the actual physical state transport, with
physical target layers and links. No replacement D or target alignment is
assumed and no cut history is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

/-- Literal original physical readers suffice for the same transported D;
its complete regularity is derived from actual original O-event nongrazing. -/
theorem q1218_actual_prefix_realized_splittingData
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
    (trace : ODeletionPrefix source target) (D : source.incidence.SplittingData d)
    (diameter : D.eps = epsilon)
    (phases : ∀ edge, (D.x edge, D.v edge) = realization.absoluteClockEdgePhase edge)
    (clocks : ∀ atom, D.t atom = realization.absoluteClockAtomTimes atom)
    (layers : ∀ atom, D.layer atom = (source.layers.atomLayer atom).val)
    (links : ∀ e f : source.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ source.links.linkPairFinset) :
    let current := q1218_actual_prefix_splittingData trace D
    (∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps) ∧
      current.eps = epsilon ∧
      ((fun e => (current.x e, current.v e)), current.t) =
        trace.stateTransport (realization.absoluteClockEdgePhase, realization.absoluteClockAtomTimes) ∧
      (∀ atom, current.layer atom = (target.layers.atomLayer atom).val) ∧
      (∀ e f : target.incidence.BottomEnd,
        current.initialLink e.val f.val ↔ Sym2.mk e f ∈ target.links.linkPairFinset) ∧
      (∀ targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ atom, ((fun e => (current.x e, current.v e)), current.t) ∈
          (targetPresentations atom).definition73RegularContactStateSet epsilon) := by
  intro current
  have originalState : ((fun e => (D.x e, D.v e)), D.t) =
      (realization.absoluteClockEdgePhase, realization.absoluteClockAtomTimes) :=
    Prod.ext (funext phases) (funext clocks)
  obtain ⟨regular, _noTwo⟩ :=
    q1218_original_realized_regular_noTwo realization presentations nongrazing
  have originalRegular : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps := by
    intro atom
    rw [originalState, diameter]
    exact regular atom
  have currentState : ((fun e => (current.x e, current.v e)), current.t) =
      trace.stateTransport (realization.absoluteClockEdgePhase, realization.absoluteClockAtomTimes) := by
    change trace.stateTransport ((fun e => (D.x e, D.v e)), D.t) = _
    rw [originalState]
  refine ⟨originalRegular, diameter, currentState, ?_,
    q1218_actual_prefix_splittingData_originalLinks trace D links, ?_⟩
  · obtain ⟨bounds, reader⟩ := trace.atomLayer_retainedAtomEmbedding
    intro atom
    change D.layer (trace.retainedAtomEmbedding atom) = _
    rw [layers]
    have layer := congrArg Subtype.val (reader atom)
    simpa only [AtomLayer.val_cast] using layer.symm
  · rw [currentState]
    exact q1218_actual_prefix_regularContact trace presentations epsilon
      (realization.absoluteClockEdgePhase, realization.absoluteClockAtomTimes) regular

end Boltzmann.HardSphere
