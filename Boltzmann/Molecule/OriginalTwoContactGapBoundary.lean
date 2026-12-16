module

public import Boltzmann.Molecule.ActualContactRelativeVelocityBoundary
public import Boltzmann.Molecule.ActualContactClockBoundary
public import Boltzmann.Molecule.Definition93OpposedCCJointSurface
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Positive gap boundaries of the actual original two-contact joint source


Locked Remark 7.4 and Proposition 9.3(2), printed 64--65 and 78--82.
Every original distinct incident-edge pair and both signed atom clocks
are retained. Genuine auxiliary presentations put the bond at slots 0/0;
proved construction-choice independence preserves the supplied original
source. Its exact two-surface law and complete terminal readbacks reduce
the boundary to the proved single-contact positive-radius null events.

The nested AE argument does not multiply a null first-surface set by an
infinite remaining mass. No finite source, fixed shape, time domain,
support, profile, splitting-selection or every-fixed-fiber premise or
conclusion is introduced. Original fixed labels remain joint variables.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoContactGapBoundary

open Classical MeasureTheory
open FixedTopContactSurface FixedTopSlotSurface OpposedCCJointPairSource
open IncomingOMixedRawReadback ActualContactRelativeVelocityBoundary
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

private theorem incident_velocity_cases
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M) (joint : ContactJoint d)
    (incoming : presentation.incomingPhasePair phases = joint.2.1)
    (outgoing : presentation.outgoingPhasePair phases = joint.2.2)
    (edge : M.Edge) (incident : edge ∈ M.edgesAtAtom atom) :
    (phases edge).2 = joint.2.2.1.2 ∨ (phases edge).2 = joint.2.2.2.2 ∨
      (phases edge).2 = joint.2.1.1.2 ∨ (phases edge).2 = joint.2.1.2.2 := by
  have atSide : ∃ side, M.EdgeAtAtomOnSide atom side edge := by
    obtain ⟨port, atAtom, atEdge⟩ := (M.mem_edgesAtAtom atom edge).mp incident
    exact ⟨M.portSide port, (M.edgeAtAtomOnSide_iff atom (M.portSide port) edge).mpr
      ⟨port, atAtom, rfl, atEdge⟩⟩
  obtain ⟨side, incident⟩ := atSide
  obtain ⟨port, atAtom, onSide, atEdge⟩ :=
    (M.edgeAtAtomOnSide_iff atom side edge).mp incident
  rw [← atEdge]
  cases side with
  | bottom =>
      rcases presentation.bottom_exhaustive port
        ((M.mem_bottomPortsAt atom port).mpr ⟨atAtom, onSide⟩) with first | second
      · rw [first]
        exact Or.inr (Or.inr (Or.inl
          (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) incoming)))
      · rw [second]
        exact Or.inr (Or.inr (Or.inr
          (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) incoming)))
  | top =>
      rcases presentation.top_exhaustive port
        ((M.mem_topPortsAt atom port).mpr ⟨atAtom, onSide⟩) with first | second
      · rw [first]
        exact Or.inl
          (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) outgoing)
      · rw [second]
        exact Or.inr (Or.inl
          (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) outgoing))

private theorem velocityBoundary_of_incident_level
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M) (joint : ContactJoint d)
    (incoming : presentation.incomingPhasePair phases = joint.2.1)
    (outgoing : presentation.outgoingPhasePair phases = joint.2.2)
    (edge edge' : M.Edge)
    (incident : edge ∈ M.edgesAtAtom atom)
    (incident' : edge' ∈ M.edgesAtAtom atom)
    {r : ℝ} (hr : 0 < r) (level : ‖(phases edge).2 - (phases edge').2‖ = r) :
    joint ∈ velocityBoundary r := by
  have first := incident_velocity_cases presentation phases joint incoming outgoing edge incident
  have second := incident_velocity_cases presentation phases joint incoming outgoing edge' incident'
  have reverseLevel : ‖(phases edge').2 - (phases edge).2‖ = r :=
    (norm_sub_rev _ _).trans level
  have notZero : (0 : ℝ) ≠ r := ne_of_lt hr
  change
    ‖joint.2.2.1.2 - joint.2.2.2.2‖ = r ∨
    ‖joint.2.2.1.2 - joint.2.1.1.2‖ = r ∨
    ‖joint.2.2.1.2 - joint.2.1.2.2‖ = r ∨
    ‖joint.2.2.2.2 - joint.2.1.1.2‖ = r ∨
    ‖joint.2.2.2.2 - joint.2.1.2.2‖ = r ∨
    ‖joint.2.1.1.2 - joint.2.1.2.2‖ = r
  rcases first with first | first | first | first <;>
    rcases second with second | second | second | second <;>
    rw [first, second] at level reverseLevel
  all_goals first
    | exact False.elim (notZero (by simpa only [sub_self, norm_zero] using level))
    | tauto

/-- The actual whole original scheduled joint measure gives zero mass to
each positive clock-gap level or ANY positive distinct incident-edge
velocity-gap level, independently of the supplied genuine presentations.
This is a joint nullity statement, not a statement on every fixed fiber. -/
theorem joint_gap_boundary_eq_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (parent : data.incidence.ParentVia bond F G)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) {r : ℝ} (hr : 0 < r) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      {state | |state.2 F - state.2 G| = r ∨
        ∃ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
          edge ≠ edge' ∧
          edge ∈ data.incidence.edgesAtAtom atom ∧
          edge' ∈ data.incidence.edgesAtAtom atom ∧
          ‖(state.1 edge).2 - (state.1 edge').2‖ = r} = 0 := by
  obtain ⟨portF, atF, sideF, edgeF⟩ :=
    (data.incidence.edgeAtAtomOnSide_iff F .bottom bond).mp parent.2.1
  obtain ⟨portG, atG, sideG, edgeG⟩ :=
    (data.incidence.edgeAtAtomOnSide_iff G .top bond).mp parent.2.2
  obtain ⟨presentationF, anchorF⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port data.incidence
      wellFormed.linePathWellFormed wellFormed.atomsHaveTwoBottomPorts
      F portF .bottom atF sideF 0
  obtain ⟨presentationG, anchorG⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port data.incidence
      wellFormed.linePathWellFormed wellFormed.atomsHaveTwoBottomPorts
      G portG .top atG sideG 0
  change presentationF.bottomPortAtSlot 0 = portF at anchorF
  change presentationG.topPortAtSlot 0 = portG at anchorG
  let auxiliary : data.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update (Function.update presentations F presentationF) G presentationG
  have auxiliaryF : auxiliary F = presentationF := by
    dsimp only [auxiliary]
    rw [Function.update_of_ne different, Function.update_self]
  have auxiliaryG : auxiliary G = presentationG := by
    exact Function.update_self G presentationG (Function.update presentations F presentationF)
  have firstBond : (auxiliary F).bottomEdgeAtSlot 0 = bond := by
    rw [auxiliaryF]
    exact (congrArg data.incidence.portEdge anchorF).trans edgeF
  have secondBond : (auxiliary G).topEdgeAtSlot 0 = bond := by
    rw [auxiliaryG]
    exact (congrArg data.incidence.portEdge anchorG).trans edgeG
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
    wellFormed.linePathWellFormed presentations auxiliary epsilon]
  let bad : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {state | |state.2 F - state.2 G| = r ∨
      ∃ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' ∧
        edge ∈ data.incidence.edgesAtAtom atom ∧
        edge' ∈ data.incidence.edgesAtAtom atom ∧
        ‖(state.1 edge).2 - (state.1 edge').2‖ = r}
  have measurableBad : MeasurableSet bad := by
    dsimp only [bad]
    apply Measurable.setOf
    fun_prop
  let T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    bad.indicator (fun _ => 1)
  have hT : Measurable T := measurable_const.indicator measurableBad
  change schedule.definition73ScheduledRegularJointMeasure auxiliary epsilon bad = 0
  rw [← lintegral_indicator_one measurableBad]
  change (∫⁻ state, T state
    ∂schedule.definition73ScheduledRegularJointMeasure auxiliary epsilon) = 0
  rw [OpposedCCJointSurface.lintegral_joint_eq_two_surfaces data wellFormed F G different
    exhaustive auxiliary bond parent.1 uniqueBond firstBond secondBond noEmpty schedule
    hCF hCG hd he hT]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro anchor
  have avoidF := measure_eq_zero_iff_ae_notMem.mp
    (surface_velocityBoundary_eq_zero he anchor hr)
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [avoidF] with parametersF goodF
  let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
  have avoidG := measure_eq_zero_iff_ae_notMem.mp
    (surface_velocityBoundary_eq_zero he jointF.2.1.1 hr)
  have avoidClock := measure_eq_zero_iff_ae_notMem.mp
    (ActualContactClockBoundary.surfaceParameterMeasure_clock_level_eq_zero
      he jointF.2.1.1 jointF.1 hr)
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [avoidG, avoidClock] with parametersG goodG goodClock
  let jointG := slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG
  let state := terminalPairDecoder data wellFormed F G different exhaustive auxiliary
    bond parent.1 uniqueBond secondBond noEmpty schedule (jointF, jointG)
  change T state = 0
  change jointF ∉ velocityBoundary r at goodF
  change jointG ∉ velocityBoundary r at goodG
  change ¬ |jointF.1 - jointG.1| = r at goodClock
  have sharing : jointG.2.2.1 = jointF.2.1.1 :=
    slotSurfaceDecoder_top_read epsilon 0 jointF.2.1.1 parametersG
  have topPairG :
      (definition73PhasePairAtSlot jointF.2.1 0, jointG.2.2.2) = jointG.2.2 :=
    Prod.ext sharing.symm rfl
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive auxiliary 0 bond parent.1 uniqueBond firstBond secondBond noEmpty schedule
    (jointF.2.2.1, (jointF.2.2.2, jointG.2.2.2)) jointF.2.1 jointG.2.1
    jointF.1 jointG.1
  dsimp only at reads
  rw [topPairG] at reads
  change (auxiliary F).incomingPhasePair state.1 = jointF.2.1 ∧
    (auxiliary F).outgoingPhasePair state.1 = jointF.2.2 ∧
    state.2 F = jointF.1 ∧
    (auxiliary G).incomingPhasePair state.1 = jointG.2.1 ∧
    (auxiliary G).outgoingPhasePair state.1 = jointG.2.2 ∧
    state.2 G = jointG.1 at reads
  have outside : state ∉ bad := by
    rintro (clock | ⟨atom, edge, edge', _distinct, incident, incident', level⟩)
    · exact goodClock (by simpa only [reads.2.2.1, reads.2.2.2.2.2] using clock)
    · rcases exhaustive atom with atF | atG
      · subst atom
        exact goodF (velocityBoundary_of_incident_level (auxiliary F) state.1 jointF
          reads.1 reads.2.1 edge edge' incident incident' hr level)
      · subst atom
        exact goodG (velocityBoundary_of_incident_level (auxiliary G) state.1 jointG
          reads.2.2.2.1 reads.2.2.2.2.1 edge edge' incident incident' hr level)
  exact Set.indicator_of_notMem outside _

end

end Boltzmann.Molecule.OriginalTwoContactGapBoundary
