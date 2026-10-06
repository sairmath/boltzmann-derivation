module

public import Boltzmann.Molecule.FixedEndMarkMoleculeData
public import Boltzmann.Molecule.FixedEndMarkRegularSource
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The original strict clock domain after fixing free endpoints

Locked arXiv:2408.07818v3, (7.5), printed64, and the endpoint-fixing
step of Proposition9.3(3), printed83. Actual admissible marking does
not change the atom layers or the parent relation. Thus the strict
original real clock domain, including every layer window and every
parent-child inequality, is unchanged. No reflected or enlarged time
domain is substituted.

The final equality combines this domain identity with the proved actual
regular JOINT source equality. Both sides integrate ALL bottom phases;
this is not a conditional-fiber or differently normalized operator claim.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedEndMarkOriginalTimeDomain

open Classical MeasureTheory
open FixedEndMarkMoleculeData FixedEndMarkRegularSource
open scoped ENNReal

noncomputable section

private theorem parent_iff {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (parent child : M.Atom) :
    (M.withFixedEndMarks marks).Parent parent child ↔ M.Parent parent child := by
  have bond (edge : M.Edge) :
      (M.withFixedEndMarks marks).edgeForm edge = .bond ↔ M.edgeForm edge = .bond := by
    by_cases member : edge ∈ marks
    · simp only [RawIncidence.withFixedEndMarks, ite_eq_left member, free edge member,
        reduceCtorEq]
    · simp only [RawIncidence.withFixedEndMarks, ite_eq_right member]
  change (∃ edge, (M.withFixedEndMarks marks).edgeForm edge = .bond ∧
      M.EdgeAtAtomOnSide parent .bottom edge ∧ M.EdgeAtAtomOnSide child .top edge) ↔
    ∃ edge, M.edgeForm edge = .bond ∧
      M.EdgeAtAtomOnSide parent .bottom edge ∧ M.EdgeAtAtomOnSide child .top edge
  simp only [bond]
  rfl

/-- Exact original real-domain equality for the actual marked molecule. -/
theorem realTimeDomain_eq (data : MoleculeData) (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    (tau : PositiveLayerWidth) :
    definition73RealAssociatedTimeDomain (markedData data marks free).layers tau =
      definition73RealAssociatedTimeDomain data.layers tau := by
  ext times
  change ((∀ atom : data.incidence.Atom,
      (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) < times atom ∧
        times atom < ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
      ∀ parent child : data.incidence.Atom,
        (data.incidence.withFixedEndMarks marks).Parent parent child →
          times child < times parent) ↔
    ((∀ atom : data.incidence.Atom,
      (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) < times atom ∧
        times atom < ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
      ∀ parent child : data.incidence.Atom,
        data.incidence.Parent parent child → times child < times parent)
  apply and_congr Iff.rfl
  apply forall_congr' fun parent => forall_congr' fun child => ?_
  exact imp_congr (parent_iff marks free parent child) Iff.rfl

/-- The SAME strict-domain selected nonnegative test has the SAME actual
joint lower integral after marking. No test regularity or L1 is assumed. -/
theorem lintegral_strictDomain_joint_eq
    {d : ℕ} (data : MoleculeData) (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ state, (definition73RealAssociatedTimeDomain
        (markedData data marks free).layers tau).indicator
        (fun _ => Q state) state.2
      ∂(markedSchedule marks free schedule).definition73ScheduledRegularJointMeasure
        (fun atom => markedPresentation marks (presentations atom)) epsilon) =
    ∫⁻ state, (definition73RealAssociatedTimeDomain data.layers tau).indicator
        (fun _ => Q state) state.2
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  rw [realTimeDomain_eq data marks free tau,
    scheduledRegularJointMeasure_eq marks free schedule presentations epsilon]
  rfl

end

end Boltzmann.Molecule.FixedEndMarkOriginalTimeDomain
