module

public import Boltzmann.Molecule.Definition93ActualThirtyThreeATimeInjectivity
public import Boltzmann.Molecule.Definition73UnwindowedTimeDomainBoundary
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# The original nonserial two-atom source avoids the strict time boundary


This file reuses the EXISTING `ActualThirtyThreeATimeInjectivity.diagonal_any_slots`,
now exported by an independently checked visibility-only change. Its statement
and proof are unchanged; no new time-diagonal law is assumed.

Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed 64--65,
and Proposition 9.3(2), Case 3, printed 81--82. The original bond joins
F.bottom1 to G.top0. Applying the actual unwindowed diagonal theorem to
G,F at slots 0,1 gives injectivity of the literal original signed clocks.
Original layer-endpoint avoidance and parent acyclicity then remove the
frontier of the strict domain, before any restriction to that domain.

The nonfull coordinate transport keeps all original fixed labels and the
same time tuple. No whole33A shape, regularity, seven-edge count, C-kind,
fixed-end shape, source law or supplied nullity is a premise. Only positive
dimension and radius are used. No physical Delta limit, arbitrary fixed
fiber assertion or sharp-domain profile convergence is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCTimeDomainBoundary

open Classical MeasureTheory Set NonfullFixedCoordinateTransfer

noncomputable section

/-- The original unwindowed source has injective clocks for the nonserial
bond geometry, without a collision-kind or fixed-end-shape assumption. -/
theorem ae_original_time_injective
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon, Function.Injective state.2 := by
  have diagonal := ActualThirtyThreeATimeInjectivity.diagonal_any_slots
    data wellFormed G F different.symm (fun atom => (exhaustive atom).symm)
    presentations 0 1 bond bondForm uniqueBond secondBond firstBond noEmpty schedule hd he
  have unequal : ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon, state.2 G ≠ state.2 F :=
    measure_eq_zero_iff_ae_notMem.mp diagonal
  filter_upwards [unequal] with state hne
  intro first second equal
  rcases exhaustive first with rfl | rfl <;>
    rcases exhaustive second with rfl | rfl
  · rfl
  · exact False.elim (hne equal.symm)
  · exact False.elim (hne equal)
  · rfl

/-- The entire preimage of the original strict time-domain frontier is
null for the actual unwindowed scheduled joint source. -/
theorem original_time_frontier_preimage_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      (Prod.snd ⁻¹' frontier (definition73RealAssociatedTimeDomain data.layers tau)) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards
    [UnwindowedTimeDomainBoundary.ae_scheduledRegularJointMeasure_avoids_atomTimes
      schedule wellFormed.linePathWellFormed presentations epsilon
      (definition75AtomLayerLowerTime data.layers tau),
    UnwindowedTimeDomainBoundary.ae_scheduledRegularJointMeasure_avoids_atomTimes
      schedule wellFormed.linePathWellFormed presentations epsilon
      (definition75AtomLayerUpperTime data.layers tau),
    ae_original_time_injective data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond firstBond secondBond noEmpty schedule hd he]
    with state lower upper injective
  intro boundary
  have alternatives := UnwindowedTimeDomainBoundary.frontier_realAssociatedTimeDomain_subset
    data.layers tau boundary
  rcases alternatives with ⟨atom, endpoint | endpoint⟩ | ⟨parent, child, relation, equal⟩
  · exact lower atom endpoint
  · exact upper atom endpoint
  · exact wellFormed.parentAcyclic.parent_ne relation (injective equal).symm

/-- Frontier nullity survives the exact nonfull star/time--ALL-fixed
coordinate transport, whose original real-clock tuple is unchanged. -/
theorem nonfull_time_frontier_preimage_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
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
  change schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
    (Prod.snd ⁻¹' frontier (definition73RealAssociatedTimeDomain data.layers tau)) = 0
  exact original_time_frontier_preimage_eq_zero data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond noEmpty schedule tau hd he

end

end Boltzmann.Molecule.OriginalNonserialCCTimeDomainBoundary
