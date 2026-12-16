module

public import Boltzmann.Molecule.Definition93OriginalOrientedFixedPresentation
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAEdgeCount
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAOrientation
public import Boltzmann.Molecule.Definition93OriginalRegularOBondSlots
public import Boltzmann.Molecule.Definition93OutgoingOriginalBoundaryDensity
public import Boltzmann.Molecule.Definition93OriginalTwoTopBoundaryDensity
public import Boltzmann.Molecule.Definition93OrientedActualFixedBoundaryMarginal
public import Boltzmann.Molecule.Definition93IncomingOMixedBoundaryDensity
public import Boltzmann.Molecule.Definition93OutgoingOMixedBoundaryDensity
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# The entire weighted original whole33A boundary marginal is absolutely continuous



Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed
64--65; Proposition 8.14 and Remark 8.15, printed 72--73; and the complete
Proposition 9.3(1) proof, printed 78--79. The actual whole33A geometry
derives the original fixed-side cases and the literal unique bond.

The existing actual weighted-marginal measure identities, not bounds on
their RN derivatives, show that the ENTIRE marginal has a native-volume
density. The opposed case uses actual O regularity and exact simultaneous
serial-branch presentation changes. Every original state, clock, fixed
flag and the SAME weight P remain unchanged. Choice independence returns
the supplied original presentation family.

P is an arbitrary measurable ENNReal weight and may be infinite. No finite
mass, analytic support, small-epsilon threshold, supplied source law or
absolute-continuity premise is added. This is not an every-physical-fiber
law, an ambient-input trace, or an unrestricted physical Delta assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeAWeightedMarginalAC

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomSecond
  bottomSecond := presentation.bottomFirst
  topFirst := presentation.topSecond
  topSecond := presentation.topFirst
  bottomFirst_mem := presentation.bottomSecond_mem
  bottomSecond_mem := presentation.bottomFirst_mem
  topFirst_mem := presentation.topSecond_mem
  topSecond_mem := presentation.topFirst_mem
  bottomFirst_ne_second := Ne.symm presentation.bottomFirst_ne_second
  topFirst_ne_second := Ne.symm presentation.topFirst_ne_second
  first_serial := presentation.second_serial
  second_serial := presentation.first_serial
  bottom_exhaustive port member := (presentation.bottom_exhaustive port member).symm
  top_exhaustive port member := (presentation.top_exhaustive port member).symm

private theorem top_bond_slot_eq_zero_of_bottom_one_fixed
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (atom : M.Atom) (kind : M.atomKind atom = .O)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixedForm : M.edgeForm (presentation.bottomEdgeAtSlot 1) = .nonemptyEnd .fixed)
    (slot : Fin 2) (bondForm : M.edgeForm (presentation.topEdgeAtSlot slot) = .bond) :
    slot = 0 := by
  let swapped := swapPresentation presentation
  let other : Fin 2 := if slot = 0 then 1 else 0
  have fixedSwapped : M.edgeForm (swapped.bottomEdgeAtSlot 0) = .nonemptyEnd .fixed :=
    fixedForm
  have bondSwapped : M.edgeForm (swapped.topEdgeAtSlot other) = .bond := by
    fin_cases slot <;> exact bondForm
  have otherOne := OriginalRegularOBondSlots.top_bond_slot_eq_one_of_bottom_zero_fixed
    M hpath hacyclic regular atom kind swapped fixedSwapped other bondSwapped
  fin_cases slot
  · rfl
  · change (0 : Fin 2) = 1 at otherOne
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) otherOne)

set_option maxHeartbeats 1600000 in
/-- For an actual whole regular seven-edge 33A molecule, every measurable
nonnegative weighting of the original scheduled source has an absolutely
continuous ALL-fixed marginal. Infinite weights are retained, and all
geometry and source identities used in the proof are derived. -/
theorem weighted_fixed_marginal_absolutelyContinuous
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (originalPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hP : Measurable P) :
    ((schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon).withDensity P).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1) ≪
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  obtain ⟨F, G, different, exhaustive, bond, firstSide, secondSide, _firstPort,
      _secondPort, presentations, firstSlot, secondSlot, parent, bondShape,
      _firstAtom, _secondAtom, _firstSide, _secondSide, _firstFixed, _secondFixed,
      _firstRead, _secondRead, _fixedDifferent, fixedShape, firstBond, secondBond⟩ :=
    OriginalOrientedFixedPresentation.exists_oriented_anchored_original_fixed_ports
      data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic
      wellFormed.atomsHaveTwoTopPorts wellFormed.atomsHaveTwoBottomPorts regular shape
  have noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd :=
    (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty
      data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
      wellFormed.atomsHaveTwoTopPorts wellFormed.atomsHaveTwoBottomPorts shape).mp seven
  have bondForm : data.incidence.edgeForm bond = .bond := parent.1
  have uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond :=
    fun edge form => (bondShape edge).mp form
  have sameSource :
      schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon =
        schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon :=
    schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      wellFormed.linePathWellFormed presentations originalPresentations epsilon
  rw [← sameSource]
  cases firstSide with
  | bottom =>
      cases secondSide with
      | bottom =>
          have fixedVolume :
              (letI : Fintype (Definition73FixedEdge data.incidence) := Fintype.ofFinite _
               (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))) =
                (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
            have same : Fintype.ofFinite (Definition73FixedEdge data.incidence) =
                (inferInstance : Fintype (Definition73FixedEdge data.incidence)) :=
              Subsingleton.elim _ _
            exact congrArg (fun enumeration : Fintype (Definition73FixedEdge data.incidence) =>
              (show Measure (Definition73FixedPhaseConfiguration d data.incidence) from
                @volume (Definition73FixedPhaseConfiguration d data.incidence)
                  (@MeasureSpace.pi (Definition73FixedEdge data.incidence) enumeration
                    (fun _ => PhasePoint d) (fun _ => inferInstance)))) same
          have law :=
            (OutgoingOriginalBoundaryDensity.measurable_map_withDensity_and_rnDeriv_eq_retainedBottom_density
              data F G presentations fixedShape schedule wellFormed.linePathWellFormed
              epsilon (Q := P) hP).2.1
          rw [fixedVolume] at law
          rw [law]
          exact withDensity_absolutelyContinuous _ _
      | top =>
          have firstFixed : data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inl rfl))
          have secondFixed : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inr rfl))
          have firstSlotOne : firstSlot = 1 := by
            fin_cases firstSlot
            · have form : data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) =
                  .bond := (congrArg data.incidence.edgeForm firstBond).trans bondForm
              exact False.elim (EdgeForm.noConfusion (firstFixed.symm.trans form))
            · rfl
          have secondSlotZero : secondSlot = 0 := by
            fin_cases secondSlot
            · rfl
            · have form : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
                  .bond := (congrArg data.incidence.edgeForm secondBond).trans bondForm
              exact False.elim (EdgeForm.noConfusion (secondFixed.symm.trans form))
          have firstBondOne : (presentations F).bottomEdgeAtSlot 1 = bond := by
            simpa only [firstSlotOne] using firstBond
          have secondBondZero : (presentations G).topEdgeAtSlot 0 = bond := by
            simpa only [secondSlotZero] using secondBond
          have law := OrientedActualFixedBoundaryMarginal.map_weighted_joint_fixed_eq_actual_nested_density
            data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
            firstBondOne secondBondZero fixedShape noEmpty schedule hd he (Q := P) hP
          rw [law]
          exact withDensity_absolutelyContinuous _ _
  | top =>
      cases secondSide with
      | top =>
          have law :=
            (OriginalTwoTopBoundaryDensity.measurable_map_withDensity_and_rnDeriv_eq_retainedTop_density
              data F G presentations fixedShape schedule wellFormed.linePathWellFormed
              hd he (P := P) hP).2.1
          rw [law]
          exact withDensity_absolutelyContinuous _ _
      | bottom =>
          have firstFixed : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inl rfl))
          have secondFixed : data.incidence.edgeForm ((presentations G).bottomEdgeAtSlot 1) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inr rfl))
          have firstPort := (data.incidence.mem_topPortsAt F (presentations F).topFirst).mp
            (presentations F).topFirst_mem
          have secondPort := (data.incidence.mem_bottomPortsAt G (presentations G).bottomSecond).mp
            (presentations G).bottomSecond_mem
          have opposed := OriginalThirtyThreeAOrientation.one_atom_is_O_of_opposed_fixed_ports
            data.incidence wellFormed.linePathWellFormed regular shape F G different
            (presentations F).topFirst (presentations G).bottomSecond firstPort.1 secondPort.1
            firstFixed secondFixed firstPort.2 secondPort.2 bond
            (by rw [← firstBond]; exact (presentations F).bottomEdgeAtSlot_incidence firstSlot)
            (by rw [← secondBond]; exact (presentations G).topEdgeAtSlot_incidence secondSlot)
          rcases opposed with firstKind | secondKind
          · have firstSlotOne := OriginalRegularOBondSlots.bottom_bond_slot_eq_one_of_top_zero_fixed
              data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
              F firstKind (presentations F) firstFixed firstSlot
              (by rw [firstBond]; exact bondForm)
            let swapped : data.incidence.Definition73AtomBranchPresentationFamily :=
              fun atom => swapPresentation (presentations atom)
            let outgoingSlot : Fin 2 := if secondSlot = 0 then 1 else 0
            have outgoingFirst : (swapped G).topEdgeAtSlot outgoingSlot = bond := by
              fin_cases secondSlot
              · change (presentations G).topEdgeAtSlot 0 = bond
                exact secondBond
              · change (presentations G).topEdgeAtSlot 1 = bond
                exact secondBond
            have outgoingSecond : (swapped F).bottomEdgeAtSlot 0 = bond := by
              change (presentations F).bottomEdgeAtSlot 1 = bond
              simpa only [firstSlotOne] using firstBond
            have outgoingFixed : ∀ edge : data.incidence.Edge,
                edge ∈ data.incidence.fixedEndEdges ↔
                  edge = (swapped G).bottomEdgeAtSlot 0 ∨
                  edge = (swapped F).topEdgeAtSlot 1 := by
              intro edge
              change edge ∈ data.incidence.fixedEndEdges ↔
                edge = (presentations G).bottomEdgeAtSlot 1 ∨
                edge = (presentations F).topEdgeAtSlot 0
              exact (fixedShape edge).trans or_comm
            have law :=
              (OutgoingOMixedBoundaryDensity.measurable_map_withDensity_and_rnDeriv_eq_actualFree_density
                data wellFormed G F different.symm (fun atom => (exhaustive atom).symm)
                swapped outgoingSlot bond bondForm uniqueBond outgoingFirst outgoingSecond
                outgoingFixed noEmpty schedule firstKind epsilon (Q := P) hP).2.1
            have swappedSource :
                schedule.definition73ScheduledRegularJointMeasure (d := d) swapped epsilon =
                  schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
              schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
                wellFormed.linePathWellFormed swapped presentations epsilon
            rw [swappedSource] at law
            rw [law]
            exact withDensity_absolutelyContinuous _ _
          · have secondSlotZero := top_bond_slot_eq_zero_of_bottom_one_fixed
              data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
              G secondKind (presentations G) secondFixed secondSlot
              (by rw [secondBond]; exact bondForm)
            have secondBondZero : (presentations G).topEdgeAtSlot 0 = bond := by
              simpa only [secondSlotZero] using secondBond
            have law :=
              (IncomingOMixedBoundaryDensity.measurable_map_withDensity_and_rnDeriv_eq_backward_density
                data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
                secondBondZero fixedShape noEmpty schedule secondKind hd he (Q := P) hP).2.1
            rw [law]
            exact withDensity_absolutelyContinuous _ _

end

end Boltzmann.Molecule.ActualThirtyThreeAWeightedMarginalAC
