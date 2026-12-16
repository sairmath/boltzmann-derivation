module

public import Boltzmann.Molecule.NonfullJointRadonCharacterization

/-!
# Bounded Borel compact tests for the existing nonfull joint source


Locked Definition7.3/Remark7.4, printed64--65. The existing positive
regular joint measure, identified by its continuous compact tests, also
integrates every bounded measurable compactly supported test. This is
integration against that SAME measure, not a claim that profile
approximants converge on arbitrary discontinuous tests.

Actual compact finiteness is derived, including all fixed-end labels,
real clocks, natural dimensions and real epsilon. The exact original
all-edge/time reader transports the conclusion back without fullness.
Continuity of the test is removed from these L1 conclusions only.
The bound is pointwise and is not substituted for an ambient essential
norm. No physical indicator identity or fixed-fiber law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullJointBoundedBorelIntegration

open MeasureTheory Set
open NonfullFixedCoordinateTransfer NonfullJointRadonCharacterization

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Bounded measurable compact joint tests are L1 for the actual source;
no continuity, finite-source or separately supplied local-finiteness
premise is retained. -/
theorem integrable_nonfullFixedRegularJointMeasure_bounded_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (measurableQ : Measurable Q) (compactQ : HasCompactSupport Q)
    (B : ℝ) (bound : ∀ input, |Q input| ≤ B) :
    Integrable Q (nonfullFixedRegularJointMeasure schedule presentations epsilon) := by
  letI := isFiniteMeasureOnCompacts_nonfullFixedRegularJointMeasure
    (d := d) schedule hpath presentations epsilon
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport Q)).mp
  exact Measure.integrableOn_of_bounded compactQ.measure_lt_top.ne
    measurableQ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun input => by
      simpa only [Real.norm_eq_abs] using bound input)

/-- The same bounded Borel L1 result on the ORIGINAL all-edge and real-time
carrier, obtained through the already proved exact nonfull coordinate
equivalence. The singular scheduled measure is unchanged. -/
theorem integrable_scheduledRegularJointMeasure_bounded_compact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (measurableQ : Measurable Q) (compactQ : HasCompactSupport Q)
    (B : ℝ) (bound : ∀ state, |Q state| ≤ B) :
    Integrable Q (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) := by
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let test := fun input => Q (chart.symm input)
  have testMeasurable : Measurable test := measurableQ.comp chart.symm.measurable
  have testCompact : HasCompactSupport test :=
    compactQ.comp_homeomorph (nonfullFixedCoordinateHomeomorph (d := d) (M := M)).symm
  have testL1 := integrable_nonfullFixedRegularJointMeasure_bounded_compact
    schedule hpath presentations epsilon test testMeasurable testCompact B
    (fun input => bound (chart.symm input))
  change Integrable test
    ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).map chart) at testL1
  have pullback := (integrable_map_equiv chart test).mp testL1
  simpa only [Function.comp_def, test, MeasurableEquiv.symm_apply_apply] using pullback

end

end Boltzmann.Molecule.NonfullJointBoundedBorelIntegration
