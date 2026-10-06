module

public import Boltzmann.Molecule.NonfullJointBoundedBorelIntegration
public import Boltzmann.Molecule.OriginalPaperSupportCompactness

/-!
# Actual source L1 from the printed phase boxes, without continuity


Locked Definition7.3/(7.6), printed64--65, and the phase boxes used in
Propositions9.1--9.3 and (9.76), printed75--79 and89. The original layer
windows and all-edge position/velocity boxes imply compact support for
the SAME arbitrary measurable test. Actual source compact finiteness then
derives its L1 property. No continuity, separately supplied compactness,
global finite-source premise or ambient essential-norm transfer is used.

This applies in particular to unit indicators once their actual support
is established. It does not establish the support of a supplied physical
splitting cell, convergence of profiles on arbitrary Borel tests, or a
native mixed-fixed cutting identity. Every original fixed end, empty edge
and signed clock is retained on the actual all-edge/time carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalPaperBoxBorelIntegration

open MeasureTheory HardSphere

noncomputable section

/-- The literal original support bounds supply actual source L1 for
bounded Borel tests. No positivity of the box radius or test bound is
required; impossible support is handled by the same theorem. -/
theorem integrable_scheduledRegularJointMeasure_of_original_phase_box
    (d : ℕ) (M : RawIncidence)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (centers : M.Edge → Position d) (R B : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (measurableQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R) ∧
      (∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ R)) :
    Integrable Q (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) :=
  NonfullJointBoundedBorelIntegration.integrable_scheduledRegularJointMeasure_bounded_compact
    schedule hpath presentations epsilon Q measurableQ
    (OriginalPaperSupportCompactness.hasCompactSupport_of_original_phase_box
      d M layers tau centers R Q support) B bound

end

end Boltzmann.Molecule.OriginalPaperBoxBorelIntegration
