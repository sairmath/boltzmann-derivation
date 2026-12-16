module

public import Boltzmann.Molecule.ODeletionOverlapCopies
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.Definition73ODeletionRegularJointDomination

/-!
# Actual partial O-deletion prefixes and exact original-edge recovery


Definition 8.10 permits any finite deletion prefix before the first cut;
it does not require deleting every O atom. This data type stores the actual
certified surgeries, including literal replacement edges. Its zero case
allows every well-formed molecule. The existing one-step state maps are
composed in their real order, preserving retained signed clocks and every
edge including empty lines. No terminal all-C condition is introduced.

The phase descent and O-copy invariant are proved by structural induction,
with genuine intermediate presentations constructed from well-formedness.
No contact, radial factor, measure identity or arbitrary fixed-top law is
assumed. This is the actual prefix transport needed before a cut tree;
realization of arbitrary legacy operation syntax remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

/-- A literal finite sequence of certified O surgeries, allowed to stop
with O atoms remaining; the identity is allowed at any well-formed input. -/
inductive ODeletionPrefix : MoleculeData → MoleculeData → Type
  | done (data : MoleculeData) (wellFormed : data.WellFormed) :
      ODeletionPrefix data data
  | step {source middle target : MoleculeData}
      (first : ODeletion source middle) (rest : ODeletionPrefix middle target) :
      ODeletionPrefix source target

namespace ODeletionPrefix

variable {source target : MoleculeData} {d : ℕ}

theorem source_wellFormed (trace : ODeletionPrefix source target) : source.WellFormed := by
  cases trace with
  | done _ wellFormed => exact wellFormed
  | step first _ => exact first.sourceWellFormed

theorem target_wellFormed (trace : ODeletionPrefix source target) : target.WellFormed := by
  induction trace with
  | done _ wellFormed => exact wellFormed
  | step _ _ ih => exact ih

/-- Compose the existing literal all-edge phase and retained-clock maps. -/
def stateTransport : {source target : MoleculeData} → ODeletionPrefix source target →
    Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d target.incidence
  | _, _, .done _ _, state => state
  | _, _, .step first rest, state =>
      stateTransport rest (first.definition73RealAssociatedStateTransport state)

/-- The genuine composite quotient of original edges, not an ambient
surviving-edge restriction. Both original serial representatives remain. -/
def edgeMap : {source target : MoleculeData} → ODeletionPrefix source target →
    source.incidence.Edge → target.incidence.Edge
  | _, _, .done _ _, edge => edge
  | _, _, .step first rest, edge => edgeMap rest (first.edgeMap edge)

theorem edgeMap_surjective (trace : ODeletionPrefix source target) :
    Function.Surjective trace.edgeMap := by
  induction trace with
  | done _ _ => exact Function.surjective_id
  | step first rest ih => exact ih.comp first.edgeMap_surjective

theorem measurable_stateTransport (trace : ODeletionPrefix source target) :
    Measurable (trace.stateTransport (d := d)) := by
  induction trace with
  | done _ _ => exact measurable_id
  | step first rest ih =>
      exact ih.comp (first.measurable_definition73RealAssociatedStateTransport d)

/-- Every retained O atom still has both original ordered phase copies,
for any genuine final presentation family, even after a partial prefix. -/
theorem all_overlapCopies_stateTransport
    (trace : ODeletionPrefix source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (copies : ∀ atom, source.incidence.atomKind atom = .O →
      (sourcePresentations atom).outgoingPhasePair state.1 =
        (sourcePresentations atom).incomingPhasePair state.1) :
    ∀ targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ atom, target.incidence.atomKind atom = .O →
        (targetPresentations atom).outgoingPhasePair (trace.stateTransport state).1 =
          (targetPresentations atom).incomingPhasePair (trace.stateTransport state).1 := by
  induction trace with
  | done _ wellFormed =>
      intro targetPresentations atom kind
      exact ODeletion.overlapCopies_of_presentation wellFormed.linePathWellFormed
        (sourcePresentations atom) (targetPresentations atom) state.1 (copies atom kind)
  | step first rest ih =>
      let intermediate := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have nextCopies := first.all_overlapCopies_upperRepresentativePhaseTransport
        sourcePresentations intermediate state.1 copies
      exact ih intermediate (first.definition73RealAssociatedStateTransport state) nextCopies

/-- The composite actual replacement map reads the phase of EVERY
original edge exactly; no deleted lower representative or empty edge is lost. -/
theorem stateTransport_phase_edgeMap
    (trace : ODeletionPrefix source target)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (copies : ∀ atom, source.incidence.atomKind atom = .O →
      (sourcePresentations atom).outgoingPhasePair state.1 =
        (sourcePresentations atom).incomingPhasePair state.1)
    (edge : source.incidence.Edge) :
    (trace.stateTransport state).1 (trace.edgeMap edge) = state.1 edge := by
  induction trace with
  | done _ _ => rfl
  | step first rest ih =>
      let intermediate := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have nextCopies := first.all_overlapCopies_upperRepresentativePhaseTransport
        sourcePresentations intermediate state.1 copies
      exact (ih intermediate (first.definition73RealAssociatedStateTransport state)
        nextCopies (first.edgeMap edge)).trans
          (first.upperRepresentativePhaseTransport_apply_edgeMap_of_overlapCopies
            sourcePresentations state.1 copies edge)

end ODeletionPrefix

end

end Boltzmann.Molecule
