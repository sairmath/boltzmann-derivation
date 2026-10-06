module

public import Boltzmann.Molecule.Definition93ActualThirtyThreeATimeInjectivity
public import Boltzmann.Molecule.Definition73UnwindowedTimeDomainBoundary
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# All original two-atom bond slots avoid the strict time boundary


Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.3(2),
printed79--82. The existing actual unwindowed diagonal theorem works at
every genuine pair of bond slots. Its exact original-source conclusion,
not an ambient-AE or D-restricted statement, gives clock injectivity.
Original layer-endpoint avoidance and parent acyclicity then remove the
whole sharp-time frontier before restricting to D. The native nonfull
chart preserves all fixed labels and the literal signed clock tuple.

Both slots are arbitrary Fin2 values. No serial-case, fixed shape,
C-kind, seven-edge, regularity, supplied nullity or source law is added.
This prepares the SAME common-profile limit in all four configurations,
without asserting a physical conditional-fiber law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoAtomTimeDomainBoundary

open Classical MeasureTheory Set NonfullFixedCoordinateTransfer

noncomputable section

/-- The original unwindowed source has injective clocks at arbitrary original
bond slots, without a collision-kind or fixed-end-shape assumption. -/
theorem ae_original_time_injective
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSlot secondSlot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon, Function.Injective state.2 := by
  have diagonal := ActualThirtyThreeATimeInjectivity.diagonal_any_slots
    data wellFormed G F different.symm (fun atom => (exhaustive atom).symm)
    presentations secondSlot firstSlot bond bondForm uniqueBond secondBond firstBond noEmpty schedule hd he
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
    (firstSlot secondSlot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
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
      firstSlot secondSlot bond bondForm uniqueBond firstBond secondBond noEmpty schedule hd he]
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
    (firstSlot secondSlot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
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
    presentations firstSlot secondSlot bond bondForm uniqueBond firstBond secondBond noEmpty schedule tau hd he

end

end Boltzmann.Molecule.OriginalTwoAtomTimeDomainBoundary
