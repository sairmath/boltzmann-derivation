module

public import Boltzmann.HardSphere.Section15AssociatedCollisionGeometry

/-!
# Actual associated-source active-subsystem intervals

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24, and Proposition 15.2 through equation (15.6), printed
pages 27--28, 32--33 and 179. The partition, active particles and real
intervals below are the existing chronological constructions applied to
the SAME associated source. Its original bottom-boundary cardinality
defines q. The physical particle embedding is the inclusion of its
actual active-label set, not an arbitrary set with the same cardinality.

Local admissibility suffices both for event correspondence and for the
admissibility of the actual isolated restriction on its real gap. The
time-image identity below is exact in both directions and retains the
original closed observation horizon. No collision event is silently
discarded or replaced by a different particle pair.

This proves interval/event geometry only: neither E dynamics, absence of
ignored contacts, a fixed billiard table, nor a numerical BFK estimate
is inferred. Those physical qualifications are separate from collision
isolation and local admissibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

/-- Local admissibility restricts to an arbitrary smaller time set,
retaining the original path-level collision and discontinuity germs. -/
theorem admissibleTrajectoryOn_mono
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {times smaller : Set ℝ≥0}
    (admissible : AdmissibleTrajectoryOn epsilon gamma times)
    (contained : smaller ⊆ times) :
    AdmissibleTrajectoryOn epsilon gamma smaller where
  piecewiseAffine particle := by
    obtain ⟨breaks, discrete, flight⟩ := admissible.piecewiseAffine particle
    exact ⟨breaks, discrete.mono (Set.inter_subset_inter_right _ contained),
      fun a b aIn bIn ordered disjoint =>
        flight a b (contained aIn) (contained bIn) ordered disjoint⟩
  positionContinuous particle := (admissible.positionContinuous particle).mono contained
  velocityLeftContinuous particle time timeIn :=
    (admissible.velocityLeftContinuous particle time (contained timeIn)).mono
      (Set.inter_subset_inter_left _ contained)
  discontinuityTimesDiscrete :=
    admissible.discontinuityTimesDiscrete.mono (Set.inter_subset_inter_right _ contained)
  collisionLaw timeIn jump := admissible.collisionLaw (contained timeIn) jump

/-- A genuinely isolated particle restriction inherits local admissibility
on the SAME time set. Its collision law follows from the ambient actual
pair and the proved range membership of the other participant. -/
theorem localSubsystemAdmissibleOn_isolated
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {times : Set ℝ≥0}
    (admissible : AdmissibleTrajectoryOn epsilon gamma times)
    (embedding : Fin K ↪ Fin N)
    (isolated : IsolatedSubsystemOn epsilon gamma embedding times) :
    AdmissibleTrajectoryOn epsilon (subsystemTrajectory gamma embedding) times where
  piecewiseAffine particle := admissible.piecewiseAffine (embedding particle)
  positionContinuous particle := admissible.positionContinuous (embedding particle)
  velocityLeftContinuous particle := admissible.velocityLeftContinuous (embedding particle)
  discontinuityTimesDiscrete := admissible.discontinuityTimesDiscrete.mono (by
    rintro time ⟨⟨particle, jump⟩, timeIn⟩
    exact ⟨⟨embedding particle, jump⟩, timeIn⟩)
  collisionLaw := by
    rintro time timeIn ⟨particle, jump⟩
    have ambientJump : VelocityDiscontinuousAt gamma (embedding particle) time := jump
    obtain ⟨first, second, normal, collision⟩ :=
      admissible.collisionLaw timeIn ⟨embedding particle, ambientJump⟩
    rcases (collision.discontinuities.only (embedding particle)).mp ambientJump
      with firstEq | secondEq
    · rw [← firstEq] at collision
      obtain ⟨other, otherEq⟩ := isolated time timeIn particle second normal collision
      rw [← otherEq] at collision
      exact ⟨particle, other, normal, collisionAtPair_restrict_subsystem embedding collision⟩
    · have swapped := collision.swap
      rw [← secondEq] at swapped
      obtain ⟨other, otherEq⟩ := isolated time timeIn particle first (-normal) swapped
      rw [← otherEq] at swapped
      exact ⟨particle, other, -normal, collisionAtPair_restrict_subsystem embedding swapped⟩

/-- The exact selected-gap time image equals the actual subsystem
collision set, requiring admissibility only on the original closed horizon. -/
theorem selectedGap_time_image_eq_subsystem_collisions_on
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    [Fintype (CollisionOccurrenceOn epsilon gamma horizon)]
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    (selected : Finset (CollisionOccurrenceOn epsilon gamma horizon))
    (convex : LineConvex actualTouches selected) {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma horizon}
    (anchorMem : anchor ∈ selectedGap selected (boundaryEvents actualTouches selected) index) :
    ((selectedGap selected (boundaryEvents actualTouches selected) index).image
        CollisionOccurrenceOn.time : Set ℝ≥0) =
      collisionTimes epsilon
        (subsystemTrajectory gamma
          (particleSetEmbedding (activeParticles actualTouches selected index))) ∩
        collisionGapWindow (boundaryEvents actualTouches selected) anchor := by
  let active := activeParticles actualTouches selected index
  let embedding := particleSetEmbedding active
  obtain ⟨anchorSelected, anchorIndex⟩ := Finset.mem_filter.mp anchorMem
  have anchorOutside := selected_not_mem_boundaryEvents actualTouches selected anchorSelected
  ext time
  constructor
  · intro timeMem
    obtain ⟨event, eventMem, timeEq⟩ := Finset.mem_image.mp timeMem
    obtain ⟨eventSelected, eventIndex⟩ := Finset.mem_filter.mp eventMem
    obtain ⟨first, second, normal, collision⟩ := event.collisionAt
    have firstActive : first ∈ active := by
      have member := selected_touch_active actualTouches selected eventSelected
        (show actualTouches event first from ⟨second, normal, collision⟩)
      rw [eventIndex] at member
      exact member
    have secondActive : second ∈ active := by
      have member := selected_touch_active actualTouches selected eventSelected
        (show actualTouches event second from ⟨first, -normal, collision.swap⟩)
      rw [eventIndex] at member
      exact member
    obtain ⟨localFirst, firstEq⟩ := (mem_range_particleSetEmbedding active first).mpr firstActive
    obtain ⟨localSecond, secondEq⟩ := (mem_range_particleSetEmbedding active second).mpr secondActive
    have ambientCollision : CollisionAtPair epsilon gamma event.time
        (embedding localFirst) (embedding localSecond) normal := by
      simpa only [embedding, firstEq, secondEq] using collision
    refine ⟨?_, ?_⟩
    · rw [← timeEq]
      exact ⟨localFirst, localSecond, normal,
        collisionAtPair_restrict_subsystem embedding ambientCollision⟩
    · rw [← timeEq]
      exact (occurrence_mem_collisionGapWindow_iff _ anchor anchorOutside event).mpr
        ⟨selected_not_mem_boundaryEvents actualTouches selected eventSelected,
          eventIndex.trans anchorIndex.symm⟩
  · rintro ⟨localCollision, inWindow⟩
    obtain ⟨first, second, normal, localPair⟩ := localCollision
    obtain ⟨ambientNormal, ambientCollision⟩ :=
      (subsystem_exists_collisionAtPair_iff_on admissible embedding time
        ⟨zero_le, inWindow.1⟩ first second).mp ⟨normal, localPair⟩
    let event : CollisionOccurrenceOn epsilon gamma horizon :=
      ⟨time, ⟨zero_le, inWindow.1⟩, _, _, ambientNormal, ambientCollision⟩
    obtain ⟨outside, sameGap⟩ :=
      (occurrence_mem_collisionGapWindow_iff _ anchor anchorOutside event).mp inWindow
    have inGap : event ∈ gapEvents (boundaryEvents actualTouches selected) index :=
      by
        simp only [gapEvents, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨outside, sameGap.trans anchorIndex⟩
    have selectedMem : event ∈ selected :=
      active_touch_selected actualTouches selected convex inGap
        (particleSetEmbedding_mem active first) ⟨_, ambientNormal, ambientCollision⟩
    exact Finset.mem_image.mpr ⟨event,
      Finset.mem_filter.mpr ⟨selectedMem, sameGap.trans anchorIndex⟩, rfl⟩

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
  (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
  (allC : data.IsCMolecule)

/-- Actual predecessor/successor events of the original selected atoms. -/
def associatedBoundaryEvents (selected : Finset data.incidence.Atom) :
    Finset (CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)) :=
  letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
  boundaryEvents actualTouches (associatedSelectedEvents reduction allC selected)

/-- The actual selected event fiber at an original chronological gap. -/
def associatedSelectedGap (selected : Finset data.incidence.Atom) (index : ℕ) :
    Finset (CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)) :=
  selectedGap (associatedSelectedEvents reduction allC selected)
    (associatedBoundaryEvents reduction allC selected) index

/-- The original physical particles active in the gap, with (15.6)'s
predecessor/successor inequalities and no arbitrary cardinality replacement. -/
def associatedActiveParticles (selected : Finset data.incidence.Atom) (index : ℕ) :
    Finset (Fin data.incidence.lineCount) :=
  letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
  activeParticles actualTouches (associatedSelectedEvents reduction allC selected) index

/-- The genuine real interval surrounding an actual selected occurrence. -/
def associatedGapWindow (selected : Finset data.incidence.Atom)
    (anchor : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)) : Set ℝ≥0 :=
  collisionGapWindow (associatedBoundaryEvents reduction allC selected) anchor

/-- Each selected event belongs to its unique actual bounded gap index. -/
theorem associatedSelectedGap_partition
    (selected : Finset data.incidence.Atom)
    (event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)) :
    event ∈ associatedSelectedEvents reduction allC selected ↔
      ∃ index ∈ Finset.range ((associatedBoundaryEvents reduction allC selected).card + 1),
        event ∈ associatedSelectedGap reduction allC selected index := by
  constructor
  · intro member
    exact ⟨gapIndex (associatedBoundaryEvents reduction allC selected) event,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (gapIndex_le _ _)),
      Finset.mem_filter.mpr ⟨member, rfl⟩⟩
  · rintro ⟨index, _, member⟩
    exact (Finset.mem_filter.mp member).1

/-- Distinct actual gap indices give disjoint event fibers. -/
theorem associatedSelectedGap_disjoint
    (selected : Finset data.incidence.Atom) {first last : ℕ} (different : first ≠ last) :
    Disjoint (associatedSelectedGap reduction allC selected first)
      (associatedSelectedGap reduction allC selected last) :=
  selectedGap_disjoint _ _ different

/-- The actual partition exhausts the original atom count exactly. -/
theorem associatedSelectedGap_card_sum (selected : Finset data.incidence.Atom) :
    selected.card =
      ∑ index ∈ Finset.range ((associatedBoundaryEvents reduction allC selected).card + 1),
        (associatedSelectedGap reduction allC selected index).card := by
  rw [← associatedSelectedEvents_card reduction allC selected]
  exact selected_card_eq_sum_gap_card _ _

/-- The actual finite partition has at most the original 2q+1 parts. -/
theorem associatedBoundaryEvents_gap_count_le (selected : Finset data.incidence.Atom) :
    (associatedBoundaryEvents reduction allC selected).card + 1 ≤
      2 * (data.incidence.section15BottomBoundary selected).card + 1 :=
  associatedSelectedEvents_gap_count_le reduction allC selected

/-- Active particles belong to the image of ORIGINAL participating lines. -/
theorem associatedActiveParticles_subset_original
    (selected : Finset data.incidence.Atom) (index : ℕ) :
    associatedActiveParticles reduction allC selected index ⊆
      (data.incidence.section15ParticipatingLines selected).image reduction.lineParticleEquiv := by
  letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
  rw [← associatedSelectedEvents_participating_eq_image reduction allC selected]
  intro particle member
  simp only [associatedActiveParticles, activeParticles, Finset.mem_filter] at member
  exact member.1

/-- Every active subsystem has at most q actual particles, with q the
unchanged original bottom-boundary edge count. -/
theorem associatedActiveParticles_card_le (selected : Finset data.incidence.Atom) (index : ℕ) :
    (associatedActiveParticles reduction allC selected index).card ≤
      (data.incidence.section15BottomBoundary selected).card := by
  letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
  exact (activeParticles_card_le actualTouches
    (associatedSelectedEvents reduction allC selected) index).trans
      (associatedSelectedEvents_participating_card_le reduction allC selected)

/-- Every original participant of a selected event is active in its gap. -/
theorem associatedSelectedGap_touch_active
    (selected : Finset data.incidence.Atom) {index : ℕ}
    {event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)}
    (member : event ∈ associatedSelectedGap reduction allC selected index)
    {particle : Fin data.incidence.lineCount} (touch : actualTouches event particle) :
    particle ∈ associatedActiveParticles reduction allC selected index := by
  letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
  obtain ⟨selectedMem, indexEq⟩ := Finset.mem_filter.mp member
  have active := selected_touch_active actualTouches
    (associatedSelectedEvents reduction allC selected) selectedMem touch
  change particle ∈ associatedActiveParticles reduction allC selected
    (gapIndex (associatedBoundaryEvents reduction allC selected) event) at active
  exact indexEq ▸ active

/-- Each nonempty part is represented by a genuine order-connected
time interval, not by a list with a matching number of events. -/
theorem associatedGapWindow_ordConnected
    (selected : Finset data.incidence.Atom)
    (anchor : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)) :
    (associatedGapWindow reduction allC selected anchor).OrdConnected :=
  collisionGapWindow_ordConnected _ _

/-- On the whole actual gap interval, no active particle collides with
the complement. This is proved from original atom-line convexity. -/
theorem associatedGapWindow_isolated
    (selected : Finset data.incidence.Atom) (convex : AtomLineConvex data.incidence selected)
    {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)}
    (member : anchor ∈ associatedSelectedGap reduction allC selected index) :
    IsolatedSubsystemOn epsilon gamma
      (particleSetEmbedding (associatedActiveParticles reduction allC selected index))
      (associatedGapWindow reduction allC selected anchor) := by
  letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
  exact collisionGap_isolated (associatedSelectedEvents reduction allC selected)
    (associatedSelectedEvents_lineConvex reduction allC selected convex) member

/-- The ORIGINAL associated trajectory is locally admissible on each
actual gap interval, with no global dynamics certificate supplied. -/
theorem associatedGapWindow_admissible
    (selected : Finset data.incidence.Atom)
    (anchor : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)) :
    AdmissibleTrajectoryOn epsilon gamma
      (associatedGapWindow reduction allC selected anchor) :=
  admissibleTrajectoryOn_mono reduction.trajectoryAdmissible
    (fun _ member => ⟨zero_le, member.1⟩)

/-- The actual active-particle projection is locally admissible on its
whole real interval. Isolation, including spectators, is proved above. -/
theorem associatedActiveSubsystem_admissible
    (selected : Finset data.incidence.Atom) (convex : AtomLineConvex data.incidence selected)
    {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)}
    (member : anchor ∈ associatedSelectedGap reduction allC selected index) :
    AdmissibleTrajectoryOn epsilon
      (subsystemTrajectory gamma
        (particleSetEmbedding (associatedActiveParticles reduction allC selected index)))
      (associatedGapWindow reduction allC selected anchor) :=
  localSubsystemAdmissibleOn_isolated
    (associatedGapWindow_admissible reduction allC selected anchor) _
    (associatedGapWindow_isolated reduction allC selected convex member)

/-- Exact equality between original selected-gap event times and the
actual active-subsystem collisions on the same physical interval. -/
theorem associatedSelectedGap_time_image_eq_subsystem_collisions
    (selected : Finset data.incidence.Atom) (convex : AtomLineConvex data.incidence selected)
    {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)}
    (member : anchor ∈ associatedSelectedGap reduction allC selected index) :
    ((associatedSelectedGap reduction allC selected index).image
        CollisionOccurrenceOn.time : Set ℝ≥0) =
      collisionTimes epsilon
        (subsystemTrajectory gamma
          (particleSetEmbedding (associatedActiveParticles reduction allC selected index))) ∩
        associatedGapWindow reduction allC selected anchor := by
  letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
  exact selectedGap_time_image_eq_subsystem_collisions_on reduction.trajectoryAdmissible
    (associatedSelectedEvents reduction allC selected)
    (associatedSelectedEvents_lineConvex reduction allC selected convex) member

/-- The exact time-image identity counts actual occurrences without
identifying distinct events that happen to have the same particle pair. -/
theorem associatedSelectedGap_card_eq_subsystem_ncard
    (selected : Finset data.incidence.Atom) (convex : AtomLineConvex data.incidence selected)
    {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)}
    (member : anchor ∈ associatedSelectedGap reduction allC selected index) :
    (associatedSelectedGap reduction allC selected index).card =
      (collisionTimes epsilon
        (subsystemTrajectory gamma
          (particleSetEmbedding (associatedActiveParticles reduction allC selected index))) ∩
        associatedGapWindow reduction allC selected anchor).ncard := by
  rw [← associatedSelectedGap_time_image_eq_subsystem_collisions reduction allC selected convex member,
    Set.ncard_coe_finset]
  symm
  exact Finset.card_image_of_injective _ (fun _ _ equal => Subtype.ext equal)

/-- Every closed-horizon projected occurrence embeds at its SAME time
in the original associated carrier, without any E premise. -/
def associatedActiveSubsystemOccurrenceEmbedding
    (selected : Finset data.incidence.Atom) (index : ℕ) :
    CollisionOccurrenceOn epsilon
      (subsystemTrajectory gamma
        (particleSetEmbedding (associatedActiveParticles reduction allC selected index)))
      (associatedTransportTime data tau) ↪
        CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau) :=
  localSubsystemOccurrenceEmbedding reduction.trajectoryAdmissible _

/-- The active-subsystem occurrence injection preserves original time. -/
theorem associatedActiveSubsystemOccurrenceEmbedding_time
    (selected : Finset data.incidence.Atom) (index : ℕ)
    (event : CollisionOccurrenceOn epsilon
      (subsystemTrajectory gamma
        (particleSetEmbedding (associatedActiveParticles reduction allC selected index)))
      (associatedTransportTime data tau)) :
    (associatedActiveSubsystemOccurrenceEmbedding reduction allC selected index event).time =
      event.time := rfl

/-- At the mapped event, both ordered original particle labels are
the actual active-set inclusion of the SAME local participants. -/
theorem associatedActiveSubsystemOccurrenceEmbedding_pair
    (selected : Finset data.incidence.Atom) (index : ℕ)
    (event : CollisionOccurrenceOn epsilon
      (subsystemTrajectory gamma
        (particleSetEmbedding (associatedActiveParticles reduction allC selected index)))
      (associatedTransportTime data tau))
    {first second : Fin (associatedActiveParticles reduction allC selected index).card}
    {normal : Velocity d}
    (collision : CollisionAtPair epsilon
      (subsystemTrajectory gamma
        (particleSetEmbedding (associatedActiveParticles reduction allC selected index)))
      event.time first second normal) :
    ∃ ambientNormal : Velocity d,
      CollisionAtPair epsilon gamma
        (associatedActiveSubsystemOccurrenceEmbedding reduction allC selected index event).time
        (particleSetEmbedding (associatedActiveParticles reduction allC selected index) first)
        (particleSetEmbedding (associatedActiveParticles reduction allC selected index) second)
        ambientNormal :=
  localSubsystemOccurrenceEmbedding_pair reduction.trajectoryAdmissible _ event collision

/-- Eventwise, the actual projected occurrence maps into this original
selected fiber exactly when its SAME time belongs to the actual interval.
This upgrades the time-image identity to membership of the real event
embedding, without selecting a replacement occurrence or particle pair. -/
theorem associatedActiveSubsystemOccurrenceEmbedding_mem_gap_iff
    (selected : Finset data.incidence.Atom) (convex : AtomLineConvex data.incidence selected)
    {index : ℕ}
    {anchor : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)}
    (member : anchor ∈ associatedSelectedGap reduction allC selected index)
    (event : CollisionOccurrenceOn epsilon
      (subsystemTrajectory gamma
        (particleSetEmbedding (associatedActiveParticles reduction allC selected index)))
      (associatedTransportTime data tau)) :
    associatedActiveSubsystemOccurrenceEmbedding reduction allC selected index event ∈
        associatedSelectedGap reduction allC selected index ↔
      event.time ∈ associatedGapWindow reduction allC selected anchor := by
  have exactTimes := associatedSelectedGap_time_image_eq_subsystem_collisions
    reduction allC selected convex member
  constructor
  · intro mappedIn
    have imageIn : event.time ∈
        ((associatedSelectedGap reduction allC selected index).image
          CollisionOccurrenceOn.time : Set ℝ≥0) :=
      Finset.mem_image.mpr
        ⟨associatedActiveSubsystemOccurrenceEmbedding reduction allC selected index event,
          mappedIn, rfl⟩
    rw [exactTimes] at imageIn
    exact imageIn.2
  · intro timeIn
    have imageIn : event.time ∈
        ((associatedSelectedGap reduction allC selected index).image
          CollisionOccurrenceOn.time : Set ℝ≥0) := by
      rw [exactTimes]
      exact ⟨event.collisionAt, timeIn⟩
    obtain ⟨original, originalIn, sameTime⟩ := Finset.mem_image.mp imageIn
    have sameEvent : original =
        associatedActiveSubsystemOccurrenceEmbedding reduction allC selected index event :=
      Subtype.ext sameTime
    exact sameEvent ▸ originalIn

end

end Boltzmann.HardSphere.Section15
