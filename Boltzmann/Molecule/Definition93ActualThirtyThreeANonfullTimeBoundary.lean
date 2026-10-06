module

public import Boltzmann.Molecule.Definition93ActualThirtyThreeATimeDomainBoundary
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Original time-boundary nullity in the actual nonfull joint coordinates



Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed 64--65,
and Proposition 9.3(1), printed 78--79. The established unwindowed boundary
nullity is transported through the actual original star/time--fixed chart.
That chart retains the original time tuple literally and retains every
original fixed label. Its measure is the existing scheduled joint source
pushforward, not independent fixed-parameter volume or an ambient trace.

No fullness, fixed-side orientation, domain membership, conditional source
law or profile-convergence premise is added. This result concerns the
original regular joint source and does not identify physical Delta or an
arbitrary prescribed fixed-parameter fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeANonfullTimeBoundary

open MeasureTheory Set NonfullFixedCoordinateTransfer

/-- The literal original time-domain boundary remains null after the
actual nonfull coordinate transfer, without discarding fixed labels. -/
theorem nonfull_time_frontier_preimage_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
      {input | input.1.2 ∈ frontier (definition73RealAssociatedTimeDomain data.layers tau)} =
        0 := by
  have measurableBoundary : MeasurableSet
      {input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence |
        input.1.2 ∈ frontier (definition73RealAssociatedTimeDomain data.layers tau)} :=
    isClosed_frontier.measurableSet.preimage (measurable_snd.comp measurable_fst)
  rw [nonfullFixedRegularJointMeasure, Measure.map_apply
    (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).measurable
    measurableBoundary]
  -- The chart's star/time block has precisely the original time tuple.
  change schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
    (Prod.snd ⁻¹' frontier (definition73RealAssociatedTimeDomain data.layers tau)) = 0
  exact ActualThirtyThreeATimeDomainBoundary.original_time_frontier_preimage_eq_zero
    data wellFormed regular shape seven presentations schedule tau hd he

end Boltzmann.Molecule.ActualThirtyThreeANonfullTimeBoundary
