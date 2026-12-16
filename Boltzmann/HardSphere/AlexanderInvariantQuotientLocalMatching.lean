module

public import Boltzmann.HardSphere.AlexanderInvariantQuotientFlow
public import Boltzmann.HardSphere.AlexanderMatchingTopologicalCharts
public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalCenteredComparison

/-!
# Actual local matching coordinates for the invariant quotient action

The action is the already constructed `alexanderInvariantQuotientRealTimeEquiv`
on the unchanged image of the actual past-complete physical carrier. Each
of its core representatives has the proved complete real-time original
trajectory. Incoming normal-form uniqueness identifies a matching chart's
center with that actual incoming phase, and genuine local two-sided
uniqueness compares the paths throughout the closed centered window.

The comparison is uniform for every point of the same chart source that
belongs to the unchanged invariant quotient image. The actual chart value
is its matching anchor. Joint matching quotient continuity, composed with
this genuine local anchor and the physical translated clock, gives joint
continuity on an open time interval times that relative chart source.

Every invariant quotient point is covered by the previously constructed
matching atlas, so in particular the existing action is jointly continuous
at time zero. This module does not assert global joint continuity, a new
action, smoothness of the action, or original existence for arbitrary
points outside the actual invariant carrier. Simultaneous disjoint
contacts and the incoming phase at every collision remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set Topology

/-- A genuine matching center representing an actual invariant core
point agrees with its literal all-real original trajectory on the full
closed centered window. No contact-free center or supplied trajectory
comparison is assumed. -/
theorem alexanderOriginalRealTimeTrajectory_eq_matchingRealCandidate_centered
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (Z : alexanderOriginalInvariantCarrier d N ε)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      alexanderInvariantCoreQuotientProjection hε Z)
    (t : ℝ) (time : t ∈ Icc (-δ) δ) :
    alexanderOriginalRealTimeTrajectory hε Z t = matchingRealCandidate ε M W (δ + t) := by
  have ordinary : matchingOrdinaryConfigurationAt M W ⟨δ, hδ.le, by linarith⟩ =
      (alexanderInvariantCoreIncomingConfiguration hε Z).1 := by
    apply alexanderCollisionQuotientMk_injOn_strictIncoming hε
    · exact matchingChronologyDomain_allActiveContactsStrictIncoming W.property
        ⟨hδ.le, by linarith⟩
    · exact (alexanderInvariantCoreIncomingConfiguration hε Z).2
    · exact same
  have phase : alexanderOriginalRealTimeTrajectory hε Z 0 = matchingRealCandidate ε M W δ := by
    rw [alexanderOriginalRealTimeTrajectory_zero]
    exact (congrArg (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) ordinary).symm
  obtain ⟨a, b, _left, _right, window, candidateOriginal⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon W.property
  have center := window (show δ ∈ Icc (0 : ℝ) (2 * δ) from ⟨hδ.le, by linarith⟩)
  have observation := window (show δ + t ∈ Icc (0 : ℝ) (2 * δ) by
    constructor <;> linarith only [time.1, time.2])
  have zeroInside : (0 : ℝ) ∈ Ioo (a - δ) (b - δ) := by
    constructor <;> linarith only [center.1, center.2]
  have timeInside : t ∈ Ioo (a - δ) (b - δ) := by
    constructor <;> linarith only [observation.1, observation.2]
  have physical := (alexanderOriginalRealTimeTrajectory_spec hε Z).on_openInterval
    (sub_lt_sub_right candidateOriginal.intervalNonempty δ)
  exact physical.eq_at_of_eq_at (candidateOriginal.translateTime δ) hε
    zeroInside zeroInside timeInside timeInside (by simpa only [add_zero] using phase)

/-- Uniform physical orbit comparison for every invariant quotient
point represented by the center of a genuine matching window. The
existing real-time action, actual quotient projection and literal clock
are used on both sides, throughout the full closed centered horizon. -/
theorem coe_alexanderInvariantQuotientRealTimeEquiv_eq_matching_centered
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (q : alexanderOriginalInvariantQuotientCarrier d N hε)
    (centered : matchingCenteredQuotientEvaluation hε hδ M W =
      (q : AlexanderCollisionQuotient d N ε hε))
    (t : ℝ) (time : t ∈ Icc (-δ) δ) :
    (alexanderInvariantQuotientRealTimeEquiv hε t q : AlexanderCollisionQuotient d N ε hε) =
      matchingCollisionQuotientAt hε M W
        ⟨δ + t, by constructor <;> linarith only [time.1, time.2]⟩ := by
  let Z := (alexanderInvariantCoreEquivQuotientImage hε).symm q
  have represented : alexanderInvariantCoreEquivQuotientImage hε Z = q :=
    (alexanderInvariantCoreEquivQuotientImage hε).apply_symm_apply q
  have coreValue : alexanderInvariantCoreQuotientProjection hε Z =
      (q : AlexanderCollisionQuotient d N ε hε) :=
    (coe_alexanderInvariantCoreEquivQuotientImage_apply hε Z).symm.trans
      (congrArg (fun r : alexanderOriginalInvariantQuotientCarrier d N hε => r.1) represented)
  have actual := alexanderOriginalRealTimeTrajectory_eq_matchingRealCandidate_centered
    hε hδ M W Z (centered.trans coreValue.symm) t time
  calc
    (alexanderInvariantQuotientRealTimeEquiv hε t q : AlexanderCollisionQuotient d N ε hε) =
        (alexanderInvariantQuotientRealTimeEquiv hε t
          (alexanderInvariantCoreEquivQuotientImage hε Z) :
            AlexanderCollisionQuotient d N ε hε) := by rw [represented]
    _ = (alexanderOriginalRealTimeTrajectory_spec hε Z).alexanderCollisionQuotientTrajectory hε t :=
      coe_alexanderInvariantQuotientRealTimeEquiv_physicalValue hε t Z
    _ = _ := by
      apply congrArg (alexanderCollisionQuotientMk hε)
      apply Subtype.ext
      apply Subtype.ext
      exact actual

/-- On one actual matching chart source intersected with the unchanged
invariant quotient image, the existing action is jointly continuous for
all times in the open centered window. Every nearby state uses its own
actual chart anchor, with original realization supplied by its genuine
invariant-carrier membership, not by the open matching domain alone. -/
theorem continuousOn_alexanderInvariantQuotientRealTimeEquiv_matchingChart
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    ContinuousOn (fun p : ℝ × alexanderOriginalInvariantQuotientCarrier d N hε =>
      alexanderInvariantQuotientRealTimeEquiv hε p.1 p.2)
      (Ioo (-δ) δ ×ˢ {q : alexanderOriginalInvariantQuotientCarrier d N hε |
        (q : AlexanderCollisionQuotient d N ε hε) ∈
          (matchingTopologicalChart hε hδ M witness).source}) := by
  let chart := matchingTopologicalChart hε hδ M witness
  let U : Set (alexanderOriginalInvariantQuotientCarrier d N hε) :=
    {q | (q : AlexanderCollisionQuotient d N ε hε) ∈ chart.source}
  let B := Ioo (-δ) δ ×ˢ U
  let anchor : B → matchingChronologyDomain (d := d) ε (2 * δ) M := fun p =>
    ⟨chart (p.1.2 : AlexanderCollisionQuotient d N ε hε), by
      have member := chart.map_source p.2.2
      simpa only [chart, matchingTopologicalChart_target] using member⟩
  let clock : B → Icc (0 : ℝ) (2 * δ) := fun p =>
    ⟨δ + p.1.1, by
      have time := p.2.1
      constructor <;> linarith only [time.1, time.2]⟩
  let input : B → MatchingChronologyWindow (d := d) ε (2 * δ) M :=
    fun p => (anchor p, clock p)
  have anchorContinuous : Continuous anchor := by
    apply Continuous.subtype_mk
    change Continuous (fun p : B => chart (p.1.2 : AlexanderCollisionQuotient d N ε hε))
    exact chart.continuousOn.comp_continuous (by fun_prop) (fun p => p.2.2)
  have clockContinuous : Continuous clock := by
    apply Continuous.subtype_mk
    change Continuous (fun p : B => δ + p.1.1)
    fun_prop
  have inputContinuous : Continuous input := anchorContinuous.prodMk clockContinuous
  have equality : (fun p : B =>
      (alexanderInvariantQuotientRealTimeEquiv hε p.1.1 p.1.2 :
        AlexanderCollisionQuotient d N ε hε)) =
      (fun p => matchingCollisionQuotientAt hε M (input p).1 (input p).2) := by
    funext p
    have centered : matchingCenteredQuotientEvaluation hε hδ M (anchor p) =
        (p.1.2 : AlexanderCollisionQuotient d N ε hε) :=
      (matchingTopologicalChart_symm_apply hε hδ M witness (anchor p)).symm.trans
        (chart.left_inv p.2.2)
    exact coe_alexanderInvariantQuotientRealTimeEquiv_eq_matching_centered
      hε hδ M (anchor p) p.1.2 centered p.1.1 ⟨p.2.1.1.le, p.2.1.2.le⟩
  have ambient : Continuous (fun p : B =>
      (alexanderInvariantQuotientRealTimeEquiv hε p.1.1 p.1.2 :
        AlexanderCollisionQuotient d N ε hε)) := by
    rw [equality]
    exact (continuous_matchingCollisionQuotientAt hε M).comp inputContinuous
  have restricted : Continuous (fun p : B =>
      alexanderInvariantQuotientRealTimeEquiv hε p.1.1 p.1.2) :=
    ambient.subtype_mk (fun p => (alexanderInvariantQuotientRealTimeEquiv hε p.1.1 p.1.2).property)
  exact continuousOn_iff_continuous_domRestrict.mpr restricted

/-- Every point of the actual invariant quotient image has a genuine
open matching neighborhood and a positive time interval on which the
existing action is jointly continuous. This is local initial-data and
time continuity, not a new action or a global continuity assertion. -/
theorem exists_local_jointContinuity_alexanderInvariantQuotientRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : alexanderOriginalInvariantQuotientCarrier d N hε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set (alexanderOriginalInvariantQuotientCarrier d N hε),
      IsOpen U ∧ q ∈ U ∧
      ContinuousOn (fun p : ℝ × alexanderOriginalInvariantQuotientCarrier d N hε =>
        alexanderInvariantQuotientRealTimeEquiv hε p.1 p.2) (Ioo (-δ) δ ×ˢ U) := by
  obtain ⟨e, ⟨m, M, δ, hδ, witness, rfl⟩, member⟩ :=
    exists_alexanderMatchingAtlas_chart hε (q : AlexanderCollisionQuotient d N ε hε)
  let U : Set (alexanderOriginalInvariantQuotientCarrier d N hε) :=
    {r | (r : AlexanderCollisionQuotient d N ε hε) ∈
      (matchingTopologicalChart hε hδ M witness).source}
  have openU : IsOpen U :=
    (matchingTopologicalChart hε hδ M witness).open_source.preimage continuous_subtype_val
  exact ⟨δ, hδ, U, openU, member,
    continuousOn_alexanderInvariantQuotientRealTimeEquiv_matchingChart hε hδ M witness⟩

/-- In particular, the already defined invariant quotient action is
jointly continuous at `(0,q)` for every actual invariant quotient point.
No fixed-nonzero-time map continuity is assumed in this local conclusion. -/
theorem continuousAt_alexanderInvariantQuotientRealTimeEquiv_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : alexanderOriginalInvariantQuotientCarrier d N hε) :
    ContinuousAt (fun p : ℝ × alexanderOriginalInvariantQuotientCarrier d N hε =>
      alexanderInvariantQuotientRealTimeEquiv hε p.1 p.2) (0, q) := by
  obtain ⟨δ, hδ, U, openU, member, localContinuous⟩ :=
    exists_local_jointContinuity_alexanderInvariantQuotientRealTimeEquiv hε q
  exact localContinuous.continuousAt ((isOpen_Ioo.prod openU).mem_nhds
    ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, member⟩)

end Boltzmann.HardSphere
