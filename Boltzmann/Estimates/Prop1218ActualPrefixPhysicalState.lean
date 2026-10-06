module

public import Boltzmann.Molecule.ActualODeletionPrefixReaders

/-!
# Original physical state readers on the same actual partial prefix

The existing state transport preserves literal retained clocks and every
original edge phase of a regular contact state. Complete regularity and
strict parent-time order also survive each certified surgery, including
prefixes with retained O atoms. No target state, regularity, phase alignment,
clock convention, completed all-O deletion or splitting data is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- The same actual prefix reads each target clock at its literal retained
original atom, without deleting the other coordinates from the original state. -/
theorem q1218_actual_prefix_clock
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    ∀ atom, (trace.stateTransport state).2 atom =
      state.2 (trace.retainedAtomEmbedding atom) := by
  induction trace with
  | done _ _ => intro atom; rfl
  | step first rest ih =>
      intro atom
      exact ih (first.definition73RealAssociatedStateTransport state) atom

/-- Original regular contact conditions propagate along the actual partial
prefix for every genuine final presentation family. -/
theorem q1218_actual_prefix_regularContact
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ atom, trace.stateTransport state ∈
        (targetPresentations atom).definition73RegularContactStateSet epsilon := by
  induction trace with
  | done _ wf =>
      intro targetPresentations atom
      change state ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon
      rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
        wf.linePathWellFormed (presentations atom) (targetPresentations atom) epsilon]
      exact regular atom
  | step first rest ih =>
      let middle := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have nextRegular : ∀ atom,
          first.definition73RealAssociatedStateTransport state ∈
            (middle atom).definition73RegularContactStateSet epsilon :=
        first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
          presentations middle epsilon state regular
      exact ih middle (first.definition73RealAssociatedStateTransport state) nextRegular

/-- Regularity supplies the O-copy equations; every original edge, including
excluded lower representatives and empty ends, reads its original phase. -/
theorem q1218_actual_prefix_phase
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (edge : source.incidence.Edge) :
    (trace.stateTransport state).1 (trace.edgeMap edge) = state.1 edge := by
  apply trace.stateTransport_phase_edgeMap presentations state
  intro atom kind
  simpa only [kind, definition73SerialOutput] using (regular atom).2.2

/-- The original strict parent clock order propagates through the genuine
reflected parent paths; no target ordering or global time injectivity is assumed. -/
theorem q1218_actual_prefix_strictParentOrder
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (order : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent) :
    ∀ parent child, target.incidence.Parent parent child →
      (trace.stateTransport state).2 child < (trace.stateTransport state).2 parent := by
  induction trace with
  | done _ _ => exact order
  | step first rest ih =>
      exact ih (first.definition73RealAssociatedStateTransport state)
        (first.strictParentOrder_atomEquiv_symm state.2 order)

end Boltzmann.HardSphere
