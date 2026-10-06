module

public import Boltzmann.Molecule.ActualODeletionPrefix
public import Boltzmann.Molecule.ActualVectorJointCutReadback

/-!
# Original vector-source readback through a partial deletion prefix and cut tree


The SAME original vector joint source supplies all its O-copy equations on
one common almost-everywhere set. An actual finite partial deletion prefix
then preserves every retained O equation and reads every original edge at
its actual composite replacement edge. The prefix may be empty or leave
O atoms, and original empty edges remain in this all-edge identity.

At the prefix target, the exact transported phases are split by the existing
star/fixed chart. The actual downstream cut-tree theorem gives every terminal
free-origin phase or created fixed-anchor readback on that SAME original
source-AE set. No target source identity, independent child law or arbitrary
fixed-top conditional distribution is assumed. Radial factors, flux, physical
Q/Delta identification and realization of general operation syntax remain
outside this pointwise/readback result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVectorDeletionCutReadback

open Classical MeasureTheory
open FixedClockVectorJointSource ActualVectorJointCutReadback
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualCreatedEventOrigin ActualGlobalFreeFixedRoute ActualCutTreeRegularContact

noncomputable section

/-- One common AE set of the original vector joint source carries the whole
actual partial deletion and every subsequent terminal free-origin readback. -/
theorem ae_vectorJointSource_prefix_and_terminal_readback
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (tree : CutTree target trace.target_wellFormed) (d : ℕ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    ∀ᵐ state ∂vectorJointSource (d := d) schedule sourcePresentations epsilon,
      (∀ atom, target.incidence.atomKind atom = .O →
        (targetPresentations atom).outgoingPhasePair (trace.stateTransport state).1 =
          (targetPresentations atom).incomingPhasePair (trace.stateTransport state).1) ∧
      (∀ edge : source.incidence.Edge,
        (trace.stateTransport state).1 (trace.edgeMap edge) = state.1 edge) ∧
      (let reduced := trace.stateTransport state
       let coordinates := (definition73StarFixedPhaseMeasurableEquiv
         d target.incidence).symm reduced.1
       let originalFixed := coordinates.2
       let input : Definition73RealAssociatedVariables d target.incidence :=
         (coordinates.1, reduced.2)
       ∀ edge : TerminalNonemptyFree tree,
         (terminalState tree d originalFixed input edge.1).1 edge.2.val.val =
           match freeOriginDecode tree edge with
           | Sum.inl original => reduced.1 original.val.val
           | Sum.inr event => terminalFixedParameters tree d originalFixed
               (terminalMeasurableEquiv tree d input)
               (createdFixedLocation tree event).1 (createdFixedLocation tree event).2) := by
  filter_upwards [ae_vectorJointSource_overlapCopies schedule
    trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon]
      with state sourceCopies
  have targetCopies := trace.all_overlapCopies_stateTransport
    sourcePresentations state sourceCopies targetPresentations
  refine ⟨targetCopies, ?_, ?_⟩
  · exact fun edge => trace.stateTransport_phase_edgeMap
      sourcePresentations state sourceCopies edge
  · dsimp only
    intro edge
    let reduced := trace.stateTransport state
    let coordinates := (definition73StarFixedPhaseMeasurableEquiv
      d target.incidence).symm reduced.1
    let originalFixed := coordinates.2
    let input : Definition73RealAssociatedVariables d target.incidence :=
      (coordinates.1, reduced.2)
    have recovered : definition73GlueFixedPhase d target.incidence
        originalFixed input.1 = reduced.1 :=
      (definition73StarFixedPhaseMeasurableEquiv d target.incidence).apply_symm_apply reduced.1
    have copies : ∀ atom, target.incidence.atomKind atom = .O →
        (targetPresentations atom).outgoingPhasePair
            (definition73GlueFixedPhase d target.incidence originalFixed input.1) =
          (targetPresentations atom).incomingPhasePair
            (definition73GlueFixedPhase d target.incidence originalFixed input.1) := by
      rw [recovered]
      exact targetCopies
    have readback := ActualOverlapFreeRouteReadback.terminal_phase_eq_decoded_origin_of_overlapCopies
      tree d targetPresentations originalFixed input copies edge
    rw [recovered] at readback
    cases decoded : freeOriginDecode tree edge with
    | inl original =>
        simpa only [decoded, input, originalFixed, coordinates, reduced] using readback
    | inr event =>
        simpa only [decoded, input, originalFixed, coordinates, reduced] using readback

end

end Boltzmann.Molecule.ActualVectorDeletionCutReadback
