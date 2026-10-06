module

public import Boltzmann.Molecule.Section14BackwardStateFixedPoint
public import Boltzmann.Molecule.Definition73ODeletionRegularJointDomination

/-!
# Actual backward-fiber domination for the Section 14 error deletion

For each complete original top tuple, delete the supplied O on the
actual contact state. If the original backward fiber has a contact
extension, both actual recursions give the corresponding Dirac states;
otherwise the original fiber is zero. This yields domination in EVERY
top fiber, ready to retain the paper's fixed root before integration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion
open Classical MeasureTheory ProbabilityTheory
open Section14BackwardFixedPoint RegularJointBackwardAssembly BackwardRawTopReadback
open scoped ENNReal
noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

/-- The actual top-end map is the top reader on the corresponding line. -/
theorem section14_topEndOf_map (line : source.incidence.Line) :
    deletion.topEndEquiv (deletion.sourceWellFormed.lineEndWellFormed.topEndOf line) =
      deletion.targetWellFormed.lineEndWellFormed.topEndOf (deletion.lineEquiv line) := by
  have top := deletion.targetWellFormed.lineEndWellFormed.topEndOf_lineOfEdge
    (deletion.topEndEquiv (deletion.sourceWellFormed.lineEndWellFormed.topEndOf line))
  rw [deletion.topEndEquiv_edge, deletion.lineOfEdge_map,
    deletion.sourceWellFormed.lineEndWellFormed.lineOfEdge_topEndOf] at top
  exact top.symm

/-- The complete top tuple commutes with the actual retained-state reader. -/
theorem section14_originalTop_stateTransport {d : ℕ}
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    originalTopReader deletion.targetWellFormed.linePathWellFormed
        (deletion.definition73RealAssociatedStateTransport state) =
      fun line => originalTopReader deletion.sourceWellFormed.linePathWellFormed state
        (deletion.lineEquiv.symm line) := by
  funext line
  obtain ⟨old, rfl⟩ := deletion.lineEquiv.surjective line
  simp only [Equiv.symm_apply_apply, originalTopReader]
  rw [← deletion.section14_topEndOf_map, deletion.topEndEquiv_edge]
  exact deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular presentations epsilon state regular _

/-- Every original top input has actual deletion domination; no exceptional
set of fixed-root values and no assumed source-measure comparison are used. -/
theorem section14_backward_stateTransport_le {d : ℕ}
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (top : Definition73LinePhaseConfiguration d source.incidence) :
    (backwardRegularStateKernel sourceSchedule deletion.sourceWellFormed.linePathWellFormed
      sourcePresentations epsilon top).map deletion.definition73RealAssociatedStateTransport ≤
    backwardRegularStateKernel targetSchedule deletion.targetWellFormed.linePathWellFormed
      targetPresentations epsilon (fun line => top (deletion.lineEquiv.symm line)) := by
  by_cases existsState : ∃ state : Definition73AllEdgeRealAssociatedVariables d source.incidence,
      originalTopReader deletion.sourceWellFormed.linePathWellFormed state = top ∧
        ∀ atom, state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, boundary, regular⟩ := existsState
    have oldLaw := backwardRegularStateKernel_at_contact_state sourceSchedule
      deletion.sourceWellFormed.linePathWellFormed sourcePresentations positive state regular
    rw [boundary] at oldLaw
    have targetBoundary := deletion.section14_originalTop_stateTransport sourcePresentations epsilon state regular
    rw [boundary] at targetBoundary
    have newLaw := backwardRegularStateKernel_at_contact_state targetSchedule
      deletion.targetWellFormed.linePathWellFormed targetPresentations positive
      (deletion.definition73RealAssociatedStateTransport state)
      (deletion.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
        sourcePresentations targetPresentations epsilon state regular)
    rw [targetBoundary] at newLaw
    rw [oldLaw, newLaw, Measure.map_dirac' (deletion.measurable_definition73RealAssociatedStateTransport d)]
  · rw [backwardRegularStateKernel_eq_zero_of_no_contact sourceSchedule
      deletion.sourceWellFormed.linePathWellFormed sourcePresentations positive top existsState, Measure.map_zero]
    exact bot_le

end
end Boltzmann.Molecule.ODeletion
