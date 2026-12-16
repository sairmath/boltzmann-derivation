module

public import Boltzmann.Molecule.ActualOneFixedTopSource
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.ActualContactRelativeVelocityBoundary
public import Boltzmann.Molecule.OriginalWeakVelocityEvent

/-!
# The original weak-velocity frontier is null at every retained fixed top


Locked Definition 7.3/Remark 7.4 and Proposition 9.2(1), printed 64--65
and 75--78. The event uses DISTINCT original incident edges, not a slot
union that could identify aliased original labels. Its frontier is covered
by positive relative-velocity levels. Exact outgoing and incoming reads
of the actual singleton backward source put these levels among the six
levels of the existing contact surface.

The first endpoint is at EVERY supplied original fixed-top tuple. The
second reconstructs the same scheduled regular joint source. Neither
endpoint assumes finite source mass, a boundary law, ambient-AE transfer,
profile convergence, or a physical fixed-fiber prescription. Only a C atom
is treated, and the native zero-dimensional perpendicular case is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopWeakVelocityFrontier

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
open LiveLineJointReversal
open FixedTopContactSurface FixedTopSlotSurface ActualContactRelativeVelocityBoundary
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

private theorem frontier_event_subset_levels {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (r : ℝ) :
    frontier (OriginalWeakVelocityEvent.event (d := d) atom r) ⊆
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
          ‖(state.1 edge).2 - (state.1 edge').2‖ = r} := by
  classical
  let Pairs := {pair : M.Edge × M.Edge // pair.1 ∈ M.edgesAtAtom atom ∧
    pair.2 ∈ M.edgesAtAtom atom ∧ pair.1 ≠ pair.2}
  have same : OriginalWeakVelocityEvent.event (d := d) atom r =
      ⋃ pair : Pairs, {state : Definition73AllEdgeRealAssociatedVariables d M |
        ‖(state.1 pair.1.1).2 - (state.1 pair.1.2).2‖ ≤ r} := by
    ext state
    constructor
    · rintro ⟨edge, edge', first, second, different, near⟩
      exact Set.mem_iUnion.mpr ⟨⟨(edge, edge'), first, second, different⟩, near⟩
    · intro member
      obtain ⟨pair, near⟩ := Set.mem_iUnion.mp member
      exact ⟨pair.1.1, pair.1.2, pair.2.1, pair.2.2.1, pair.2.2.2, near⟩
  have closed : IsClosed (OriginalWeakVelocityEvent.event (d := d) atom r) := by
    rw [same]
    exact isClosed_iUnion_of_finite fun pair => isClosed_le (by fun_prop) continuous_const
  intro state atFrontier
  have member : state ∈ OriginalWeakVelocityEvent.event atom r := by
    simpa only [closed.closure_eq] using atFrontier.1
  obtain ⟨edge, edge', first, second, different, near⟩ := member
  refine ⟨edge, edge', first, second, different, ?_⟩
  by_contra notLevel
  have strict : ‖(state.1 edge).2 - (state.1 edge').2‖ < r :=
    lt_of_le_of_ne near notLevel
  let tube := {x : Definition73AllEdgeRealAssociatedVariables d M |
    ‖(x.1 edge).2 - (x.1 edge').2‖ < r}
  have openTube : IsOpen tube := isOpen_lt (by fun_prop) continuous_const
  have subset : tube ⊆ OriginalWeakVelocityEvent.event atom r :=
    fun _ inside => ⟨edge, edge', first, second, different, inside.le⟩
  have atInterior : state ∈ interior tube := by
    rw [openTube.interior_eq]
    exact strict
  exact atFrontier.2 (interior_mono subset atInterior)

private theorem velocityBoundary_of_original_level
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M) (joint : ContactJoint d)
    (incoming : presentation.incomingPhasePair phases = joint.2.1)
    (outgoing : presentation.outgoingPhasePair phases = joint.2.2)
    (edge edge' : M.Edge) (incident : edge ∈ M.edgesAtAtom atom)
    (incident' : edge' ∈ M.edgesAtAtom atom)
    {r : ℝ} (hr : 0 < r) (level : ‖(phases edge).2 - (phases edge').2‖ = r) :
    joint ∈ velocityBoundary r := by
  have b0 : (phases (presentation.bottomEdgeAtSlot 0)).2 = joint.2.1.1.2 :=
    congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) incoming
  have b1 : (phases (presentation.bottomEdgeAtSlot 1)).2 = joint.2.1.2.2 :=
    congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) incoming
  have t0 : (phases (presentation.topEdgeAtSlot 0)).2 = joint.2.2.1.2 :=
    congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) outgoing
  have t1 : (phases (presentation.topEdgeAtSlot 1)).2 = joint.2.2.2.2 :=
    congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) outgoing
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
  rcases OriginalWeakVelocityEvent.incident_eq_one_of_four presentation edge incident with
    rfl | rfl | rfl | rfl <;>
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four presentation edge' incident' with
      rfl | rfl | rfl | rfl
  all_goals simp only [b0, b1, t0, t1] at level reverseLevel
  all_goals first
    | exact False.elim (notZero (by simpa only [sub_self, norm_zero] using level))
    | tauto

/-- Positive-radius weak-velocity frontier nullity for the genuine
retained fixed-top source at each fixed tuple, with all original edges. -/
theorem retainedFixedTopKernel_frontier_event_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) {r : ℝ} (hr : 0 < r)
    (fixed : FixedTopPhase d M) :
    retainedFixedTopKernel (d := d) schedule hpath presentations epsilon fixed
      (frontier (OriginalWeakVelocityEvent.event
        (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) r)) = 0 := by
  classical
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let first : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let owners := actualBottomOwnerPair schedule presentations index
  let top := fun second : PhasePoint d =>
    (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => second)
  let decode := fun (second : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2),
          ((fixed first, second), output.1)))
  have outgoing (second : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d)) :
      presentation.outgoingPhasePair (decode second output).1 = (fixed first, second) :=
    congrArg Prod.fst (terminalRawChart_append_output schedule hpath presentations index
      one.symm (backwardZeroHistory hpath
        (Function.update (Function.update (top second)
          owners.1 output.2.1) owners.2 output.2.2)) ((fixed first, second), output.1))
  have incoming (second : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d)) :
      presentation.incomingPhasePair (decode second output).1 = output.2 := by
    have read := terminalRawChart_append_incoming schedule hpath presentations index
      one.symm (backwardZeroHistory hpath
        (Function.update (Function.update (top second)
          owners.1 output.2.1) owners.2 output.2.2)) ((fixed first, second), output.1)
    change presentation.incomingPhasePair (decode second output).1 =
      (schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2)) owners.1,
       schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2)) owners.2) at read
    rw [actualZeroLive_backwardZeroHistory] at read
    exact read.trans (update_pair owners.1 owners.2
      (actualBottomOwnerPair_distinct schedule hpath presentations index) (top second) output.2)
  let bad := frontier (OriginalWeakVelocityEvent.event (d := d) atom r)
  let T : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ :=
    bad.indicator (fun _ => 1)
  let J : ContactJoint d → ℝ≥0∞ := (velocityBoundary r).indicator (fun _ => 1)
  have measurableBad : MeasurableSet bad := isClosed_frontier.measurableSet
  have hT : Measurable T := measurable_const.indicator measurableBad
  have measurableBoundary : MeasurableSet (velocityBoundary (d := d) r) := by
    unfold velocityBoundary
    simp only [Set.ofPred_or]
    repeat' apply MeasurableSet.union
    all_goals exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hJ : Measurable J := measurable_const.indicator measurableBoundary
  have localLaw :
      (∫⁻ state, T state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
        ∫⁻ second : PhasePoint d, ∫⁻ output,
          T (decode second output) ∂reverseContactKernel d epsilon (fixed first, second) := by
    simpa only [hC] using
      (ActualOneFixedTopSource.lintegral_retainedFixedTopKernel_eq_local
        schedule hpath presentations one top_shape fixed_shape epsilon fixed hT)
  have majorant (second : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d)) :
      T (decode second output) ≤ J (output.1, (output.2, (fixed first, second))) := by
    by_cases member : decode second output ∈ bad
    · obtain ⟨edge, edge', incident, incident', _different, level⟩ :=
        frontier_event_subset_levels atom r member
      have atBoundary := velocityBoundary_of_original_level presentation
        (decode second output).1 (output.1, (output.2, (fixed first, second)))
        (incoming second output) (outgoing second output) edge edge' incident incident' hr level
      simp only [T, J, Set.indicator_of_mem member, Set.indicator_of_mem atBoundary, le_refl]
    · simp only [T, Set.indicator_of_notMem member, zero_le]
  change retainedFixedTopKernel schedule hpath presentations epsilon fixed bad = 0
  rw [← lintegral_indicator_one measurableBad]
  change (∫⁻ state, T state
    ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) = 0
  apply le_antisymm _ bot_le
  calc
    _ = ∫⁻ second : PhasePoint d, ∫⁻ output,
        T (decode second output) ∂reverseContactKernel d epsilon (fixed first, second) := localLaw
    _ ≤ ∫⁻ second : PhasePoint d, ∫⁻ output,
        J (output.1, (output.2, (fixed first, second)))
          ∂reverseContactKernel d epsilon (fixed first, second) :=
      lintegral_mono fun second => lintegral_mono (majorant second)
    _ = ∫⁻ parameters, J (slotSurfaceDecoder epsilon 0 (fixed first) parameters)
        ∂surfaceParameterMeasure epsilon (fixed first) := by
      simpa [topAtSlot] using
        (lintegral_reverseContact_atSlot_surface hd he 0 (fixed first) hJ)
    _ = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (surface_velocityBoundary_eq_zero he (fixed first) hr)] with parameters outside
      have notMember : slotSurfaceDecoder epsilon 0 (fixed first) parameters ∉
          velocityBoundary r := outside
      exact Set.indicator_of_notMem notMember (fun _ => (1 : ℝ≥0∞))

/-- The same frontier is null for the original scheduled regular joint
measure, by the proved native fixed-top disintegration, without finite mass. -/
theorem scheduledRegularJoint_frontier_event_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) {r : ℝ} (hr : 0 < r) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      (frontier (OriginalWeakVelocityEvent.event
        (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) r)) = 0 := by
  let bad := frontier (OriginalWeakVelocityEvent.event (d := d)
    (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) r)
  have measurableBad : MeasurableSet bad := isClosed_frontier.measurableSet
  change schedule.definition73ScheduledRegularJointMeasure presentations epsilon bad = 0
  rw [← lintegral_indicator_one measurableBad]
  change (∫⁻ state, bad.indicator (fun _ => (1 : ℝ≥0∞)) state
    ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) = 0
  rw [lintegral_joint_eq_retainedFixedTop schedule hpath presentations hd he
      (F := bad.indicator (fun _ => (1 : ℝ≥0∞)))
      (measurable_const.indicator measurableBad)]
  have each (fixed : FixedTopPhase d M) :
      (∫⁻ state, bad.indicator (fun _ => (1 : ℝ≥0∞)) state
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) = 0 := by
    change (∫⁻ state, bad.indicator 1 state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) = 0
    rw [lintegral_indicator_one measurableBad]
    exact retainedFixedTopKernel_frontier_event_eq_zero hd schedule hpath presentations
      one top_shape fixed_shape hC he hr fixed
  simp only [each, lintegral_zero]

end

end Boltzmann.Molecule.ActualFixedTopWeakVelocityFrontier
