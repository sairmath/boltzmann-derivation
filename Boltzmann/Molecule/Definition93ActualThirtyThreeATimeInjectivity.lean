module

public import Boltzmann.Molecule.Definition73TwoAtomUnwindowedTimeDiagonal
public import Boltzmann.Molecule.Definition93OriginalOrientedFixedPresentation
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAEdgeCount
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Unwindowed original time injectivity from actual whole33A geometry



Locked arXiv:2408.07818v3, Definition7.3 and Remark7.4, printed64--65,
Definition8.11/Figure15 printed71 and Proposition9.3(1) printed78--79.
The actual two atoms, original unique bond and absence of empty spectators
are derived from actual whole33A, wellformedness, regularity and seven edges.
Only the serial presentations are swapped to put the shared incoming edge
at slot0. The original source is restored by exact choice independence.

The resulting time injectivity is for the UNWINDOWED original regular
joint measure, not just its restriction to strict D. Thus it can be used
at a strict parent-time boundary. No independent contact kernels, ambient
null-set restriction, fixed-side retagging, physical Delta identity or
sharp-domain convergence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeATimeInjectivity

open Classical MeasureTheory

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

theorem diagonal_any_slots
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSlot secondSlot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot secondSlot = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      {state | state.2 F = state.2 G} = 0 := by
  fin_cases secondSlot
  · exact TwoAtomUnwindowedTimeDiagonal.scheduledRegularJointMeasure_time_diagonal_eq_zero
      data wellFormed F G different exhaustive presentations firstSlot bond
      bondForm uniqueBond firstBond secondBond noEmpty schedule hd he
  · let swapped : data.incidence.Definition73AtomBranchPresentationFamily :=
      fun atom => swapPresentation (presentations atom)
    have bottom : (swapped G).bottomEdgeAtSlot 0 = bond :=
      (show (swapped G).bottomEdgeAtSlot 0 = (presentations G).bottomEdgeAtSlot 1
        from rfl).trans secondBond
    have sameSource := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
      (d := d) schedule wellFormed.linePathWellFormed swapped presentations epsilon
    rw [← sameSource]
    fin_cases firstSlot
    · have top : (swapped F).topEdgeAtSlot 1 = bond :=
        (show (swapped F).topEdgeAtSlot 1 = (presentations F).topEdgeAtSlot 0
          from rfl).trans firstBond
      exact TwoAtomUnwindowedTimeDiagonal.scheduledRegularJointMeasure_time_diagonal_eq_zero
        data wellFormed F G different exhaustive swapped 1 bond
        bondForm uniqueBond top bottom noEmpty schedule hd he
    · have top : (swapped F).topEdgeAtSlot 0 = bond :=
        (show (swapped F).topEdgeAtSlot 0 = (presentations F).topEdgeAtSlot 1
          from rfl).trans firstBond
      exact TwoAtomUnwindowedTimeDiagonal.scheduledRegularJointMeasure_time_diagonal_eq_zero
        data wellFormed F G different exhaustive swapped 0 bond
        bondForm uniqueBond top bottom noEmpty schedule hd he

/-- Actual whole33A geometry supplies every input to unwindowed original
time injectivity, for arbitrary original presentation and schedule choices. -/
theorem ae_original_time_injective
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (originalPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
      (d := d) originalPresentations epsilon, Function.Injective state.2 := by
  obtain ⟨F, G, different, exhaustive, bond, _firstSide, _secondSide,
      _firstPort, _secondPort, presentations, firstSlot, secondSlot, parent,
      bondShape, _firstAtom, _secondAtom, _firstPortSide, _secondPortSide,
      _firstFixed, _secondFixed, _firstRead, _secondRead, _fixedDifferent,
      _fixedShape, firstBond, secondBond⟩ :=
    OriginalOrientedFixedPresentation.exists_oriented_anchored_original_fixed_ports
      data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic
      wellFormed.atomsHaveTwoTopPorts wellFormed.atomsHaveTwoBottomPorts regular shape
  have noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd :=
    (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty
      data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
      wellFormed.atomsHaveTwoTopPorts wellFormed.atomsHaveTwoBottomPorts shape).mp seven
  have diagonal := diagonal_any_slots data wellFormed G F different.symm
    (fun atom => (exhaustive atom).symm) presentations secondSlot firstSlot bond
    parent.1 (fun edge form => (bondShape edge).mp form) secondBond firstBond
    noEmpty schedule hd he
  have sameSource := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (d := d) schedule wellFormed.linePathWellFormed presentations originalPresentations epsilon
  rw [sameSource] at diagonal
  have unequal : ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
      (d := d) originalPresentations epsilon, state.2 G ≠ state.2 F :=
    measure_eq_zero_iff_ae_notMem.mp diagonal
  filter_upwards [unequal] with state hne
  intro first second equal
  rcases exhaustive first with rfl | rfl <;>
    rcases exhaustive second with rfl | rfl
  · rfl
  · exact False.elim (hne equal.symm)
  · exact False.elim (hne equal)
  · rfl

end

end Boltzmann.Molecule.ActualThirtyThreeATimeInjectivity
