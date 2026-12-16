module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.Molecule.Cutting.CutSingle
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Proposition 10.4(2): the Euclidean no-repeat kernel

This module isolates the actual Euclidean geometry behind paper Proposition
10.4(2).  Two particles following one common pair of affine free flights can
meet the contact sphere twice with the later contact pre-collisional only when
their relative velocity vanishes.  The Definition-3.8 pullback below maps two
explicitly side-oriented maximal ov-segments through the genuine segment-piece
equivalence and proves the resulting persistent-contact obstruction for all
four collision/overlap kind combinations.

At the Definition-3.7 trajectory/free-flight layer, an O/O branch is not
excluded: two particles with equal velocities can remain at distance
`epsilon`, and the non-strict overlap predicate accepts every time on that
persistent contact.  The concrete witness below records exactly that physical
dependency obstruction; it is not a `TopologicalReduction` countermodel.
Accordingly, no theorem from `TopologicalReduction` to
`RawIncidence.NoTwoOvSegments` is asserted here: the current API does not yet
turn the raw `segmentAtoms` formulation into the required common orientation,
and the physical laws permit the residual persistent O/O case.

Locked source: arXiv:2408.07818v3, Definition 3.8 (printed page 28),
Proposition 10.4(2) and footnote 11 (printed pages 96--97), and Remark 10.5
(printed page 98).  The affine argument is specific to `R^d`; footnote 11
warns that the torus statement requires modification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped InnerProductSpace NNReal

noncomputable section

/-! ## The strongest unconditional Euclidean two-contact lemma -/

/-- If two affine particle paths meet the same positive-diameter contact
sphere at two strictly ordered times and the later meeting is pre-collisional,
then their relative velocity is zero.

This is the exact non-strict geometric residue of the sentence used in the
proof of Proposition 10.4(2).  No hard-core invariant, collision-count input,
or anti-grazing hypothesis is used. -/
theorem relativeVelocity_eq_zero_of_two_affine_contacts
    {d : ℕ} {epsilon firstTime secondTime : ℝ}
    (_hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)
    (htime : firstTime < secondTime)
    {firstPosition secondPosition : Boltzmann.Position d}
    {firstVelocity secondVelocity : Boltzmann.Velocity d}
    {firstNormal secondNormal : Boltzmann.Velocity d}
    (hfirst : ContactAtNormal epsilon
      (firstPosition + firstTime • firstVelocity)
      (secondPosition + firstTime • secondVelocity) firstNormal)
    (hsecond : PrecollisionalAtNormal epsilon
      (firstPosition + secondTime • firstVelocity, firstVelocity)
      (secondPosition + secondTime • secondVelocity, secondVelocity)
      secondNormal) :
    firstVelocity = secondVelocity := by
  let relativePosition : Boltzmann.Position d :=
    (firstPosition + firstTime • firstVelocity) -
      (secondPosition + firstTime • secondVelocity)
  let relativeVelocity : Boltzmann.Velocity d :=
    firstVelocity - secondVelocity
  let duration : ℝ := secondTime - firstTime
  have hduration : 0 < duration := sub_pos.mpr htime
  have hrelative :
      (firstPosition + secondTime • firstVelocity) -
          (secondPosition + secondTime • secondVelocity) =
        relativePosition + duration • relativeVelocity := by
    dsimp only [relativePosition, relativeVelocity, duration]
    module
  have hfirstContact :
      (firstPosition + firstTime • firstVelocity) -
          (secondPosition + firstTime • secondVelocity) =
        epsilon • firstNormal := by
    simpa only [Boltzmann.position] using hfirst.1
  have hsecondContact :
      (firstPosition + secondTime • firstVelocity) -
          (secondPosition + secondTime • secondVelocity) =
        epsilon • secondNormal := by
    simpa only [Boltzmann.position] using hsecond.1.1
  have hnorm :
      ‖relativePosition + duration • relativeVelocity‖ =
        ‖relativePosition‖ := by
    rw [← hrelative, hsecondContact]
    change ‖epsilon • secondNormal‖ =
      ‖(firstPosition + firstTime • firstVelocity) -
        (secondPosition + firstTime • secondVelocity)‖
    rw [hfirstContact]
    simp [norm_smul, hsecond.1.2, hfirst.2, abs_of_pos hepsilon]
  have hlater :
      ⟪relativeVelocity,
        relativePosition + duration • relativeVelocity⟫_ℝ ≤ 0 := by
    rw [← hrelative, hsecondContact, real_inner_smul_right]
    have hcoefficient : ⟪relativeVelocity, secondNormal⟫_ℝ ≤ 0 := by
      dsimp only [relativeVelocity]
      simpa only [collisionCoefficient, Boltzmann.velocity] using hsecond.2
    exact mul_nonpos_of_nonneg_of_nonpos hepsilon.le hcoefficient
  have hsq := congrArg (fun value : ℝ => value ^ 2) hnorm
  rw [norm_add_sq_real] at hsq
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hduration] at hsq
  rw [inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at hlater
  rw [← real_inner_comm relativeVelocity relativePosition] at hlater
  have hproduct :
      duration * (2 * ⟪relativePosition, relativeVelocity⟫_ℝ +
        duration * ‖relativeVelocity‖ ^ 2) = 0 := by
    calc
      duration * (2 * ⟪relativePosition, relativeVelocity⟫_ℝ +
          duration * ‖relativeVelocity‖ ^ 2) =
          (‖relativePosition‖ ^ 2 +
            2 * (duration * ⟪relativePosition, relativeVelocity⟫_ℝ) +
            (duration * ‖relativeVelocity‖) ^ 2) -
            ‖relativePosition‖ ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hsum :
      2 * ⟪relativePosition, relativeVelocity⟫_ℝ +
        duration * ‖relativeVelocity‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hproduct).resolve_left hduration.ne'
  have hrelativeNorm : ‖relativeVelocity‖ = 0 := by
    by_contra hnonzero
    have hnormPositive : 0 < ‖relativeVelocity‖ :=
      lt_of_le_of_ne (norm_nonneg relativeVelocity) (Ne.symm hnonzero)
    have hstrictProduct :
        0 < duration * ‖relativeVelocity‖ ^ 2 :=
      mul_pos hduration (sq_pos_of_pos hnormPositive)
    nlinarith
  have hrelativeZero : relativeVelocity = 0 := norm_eq_zero.mp hrelativeNorm
  exact sub_eq_zero.mp hrelativeZero

/-! ## The maximal-piece trajectory form -/

/-- A maximal free-flight piece which leaves `s` through its top side and
reaches `t` through its bottom side contains every strict intermediate time.
The endpoint approach hypotheses, rather than membership of either endpoint,
are the carrier data needed by the Euclidean two-contact argument. -/
theorem maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon s t : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece gamma horizon)
    (hstart : piece.1.ApproachesTimeFromSide .top s)
    (hend : piece.1.ApproachesTimeFromSide .bottom t)
    (hst : s < t) :
    Set.Ioo s t ⊆ piece.1.times := by
  intro u hu
  obtain ⟨a, hau, hamem, hsa⟩ :=
    mem_closure_iff.mp hstart (Set.Iio u) isOpen_Iio hu.1
  rcases hend with hend | ⟨htzero, -⟩
  · obtain ⟨b, hub, hbmem, hbt⟩ :=
      mem_closure_iff.mp hend (Set.Ioi u) isOpen_Ioi hu.2
    exact piece.1.ordConnected.out hamem hbmem
      ⟨le_of_lt hau, le_of_lt hub⟩
  · subst t
    exact (not_lt_of_ge zero_le hst).elim

/-- Two distinct labeled particles whose maximal free-flight pieces both
leave the first event through the top side and reach the second event through
the bottom side cannot have two ordered contacts unless their free-flight
velocities agree.  In that residual case the later radial coefficient is zero
and their actual positions remain in the same oriented contact relation
throughout the closed interval.

The local admissibility input is used exactly twice: position continuity
extends the two affine laws to both endpoints, and left velocity continuity
identifies each incoming value at `t` with its piece velocity.  The distinct
particle condition is retained inside the path-level `PrecollisionalAt`
witness. -/
theorem maximalTrajectoryLinearPieces_persistent_contact_of_two_contacts
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {horizon s t : ℝ≥0}
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)
    (admissible :
      AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hstartFirst : first.1.ApproachesTimeFromSide .top s)
    (hstartSecond : second.1.ApproachesTimeFromSide .top s)
    (hendFirst : first.1.ApproachesTimeFromSide .bottom t)
    (hendSecond : second.1.ApproachesTimeFromSide .bottom t)
    (hst : s < t) (htHorizon : t ≤ horizon)
    {firstNormal secondNormal : Boltzmann.Velocity d}
    (hfirstContact : ContactAtNormal epsilon
      (trajectoryPosition gamma first.1.particle s)
      (trajectoryPosition gamma second.1.particle s) firstNormal)
    (hsecondPrecollisional : PrecollisionalAt epsilon gamma t
      first.1.particle second.1.particle secondNormal) :
    ∃ (firstOrigin : Boltzmann.Position d)
        (firstVelocity : Boltzmann.Velocity d)
        (secondOrigin : Boltzmann.Position d)
        (secondVelocity : Boltzmann.Velocity d),
      Set.EqOn (trajectoryPosition gamma first.1.particle)
          (fun u => firstOrigin + (u : ℝ) • firstVelocity) first.1.times ∧
      Set.EqOn (trajectoryVelocity gamma first.1.particle)
          (fun _ => firstVelocity) first.1.times ∧
      Set.EqOn (trajectoryPosition gamma second.1.particle)
          (fun u => secondOrigin + (u : ℝ) • secondVelocity) second.1.times ∧
      Set.EqOn (trajectoryVelocity gamma second.1.particle)
          (fun _ => secondVelocity) second.1.times ∧
      firstVelocity = secondVelocity ∧
      collisionCoefficient firstVelocity secondVelocity secondNormal = 0 ∧
      ∀ u ∈ Set.Icc s t,
        ContactAtNormal epsilon
          (trajectoryPosition gamma first.1.particle u)
          (trajectoryPosition gamma second.1.particle u) firstNormal := by
  have hcarrierFirst : Set.Ioo s t ⊆ first.1.times :=
    maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
      first hstartFirst hendFirst hst
  have hcarrierSecond : Set.Ioo s t ⊆ second.1.times :=
    maximalTrajectoryLinearPiece_Ioo_subset_times_of_approaches
      second hstartSecond hendSecond hst
  obtain ⟨firstOrigin, firstVelocity, hfirstPosition, hfirstVelocity⟩ :=
    first.1.freeFlight
  obtain ⟨secondOrigin, secondVelocity, hsecondPosition, hsecondVelocity⟩ :=
    second.1.freeFlight
  have hIccWindow : Set.Icc s t ⊆ Set.Icc (0 : ℝ≥0) horizon := by
    intro u hu
    exact ⟨zero_le, hu.2.trans htHorizon⟩
  have hIccClosure : Set.Icc s t ⊆ closure (Set.Ioo s t) := by
    rw [closure_Ioo hst.ne]
  have hfirstPositionIcc :
      Set.EqOn (trajectoryPosition gamma first.1.particle)
        (fun u => firstOrigin + (u : ℝ) • firstVelocity) (Set.Icc s t) :=
    (hfirstPosition.mono hcarrierFirst).of_subset_closure
      ((admissible.positionContinuous first.1.particle).mono hIccWindow)
      (by fun_prop) Set.Ioo_subset_Icc_self hIccClosure
  have hsecondPositionIcc :
      Set.EqOn (trajectoryPosition gamma second.1.particle)
        (fun u => secondOrigin + (u : ℝ) • secondVelocity) (Set.Icc s t) :=
    (hsecondPosition.mono hcarrierSecond).of_subset_closure
      ((admissible.positionContinuous second.1.particle).mono hIccWindow)
      (by fun_prop) Set.Ioo_subset_Icc_self hIccClosure
  have htWindow : t ∈ Set.Icc (0 : ℝ≥0) horizon :=
    ⟨zero_le, htHorizon⟩
  have htClosure : t ∈ closure (Set.Ioo s t) :=
    hIccClosure ⟨hst.le, le_rfl⟩
  have hIooLeft :
      Set.Ioo s t ⊆ Set.Icc (0 : ℝ≥0) horizon ∩ Set.Iic t := by
    intro u hu
    exact ⟨⟨zero_le, (le_of_lt hu.2).trans htHorizon⟩, le_of_lt hu.2⟩
  have hfirstVelocityAtEnd :
      trajectoryVelocity gamma first.1.particle t = firstVelocity :=
    ((admissible.velocityLeftContinuous first.1.particle t htWindow).mono
      hIooLeft).eq_const_of_mem_closure htClosure
        (hfirstVelocity.mono hcarrierFirst)
  have hsecondVelocityAtEnd :
      trajectoryVelocity gamma second.1.particle t = secondVelocity :=
    ((admissible.velocityLeftContinuous second.1.particle t htWindow).mono
      hIooLeft).eq_const_of_mem_closure htClosure
        (hsecondVelocity.mono hcarrierSecond)
  have hsMem : s ∈ Set.Icc s t := ⟨le_rfl, hst.le⟩
  have htMem : t ∈ Set.Icc s t := ⟨hst.le, le_rfl⟩
  have hfirstAffine : ContactAtNormal epsilon
      (firstOrigin + (s : ℝ) • firstVelocity)
      (secondOrigin + (s : ℝ) • secondVelocity) firstNormal := by
    simpa only [hfirstPositionIcc hsMem, hsecondPositionIcc hsMem] using
      hfirstContact
  have hsecondAffine : PrecollisionalAtNormal epsilon
      (firstOrigin + (t : ℝ) • firstVelocity, firstVelocity)
      (secondOrigin + (t : ℝ) • secondVelocity, secondVelocity)
      secondNormal := by
    have hactual := hsecondPrecollisional.2
    change PrecollisionalAtNormal epsilon
      (trajectoryPosition gamma first.1.particle t,
        trajectoryVelocity gamma first.1.particle t)
      (trajectoryPosition gamma second.1.particle t,
        trajectoryVelocity gamma second.1.particle t) secondNormal at hactual
    simpa only [hfirstPositionIcc htMem, hsecondPositionIcc htMem,
      hfirstVelocityAtEnd, hsecondVelocityAtEnd] using hactual
  have hvelocity : firstVelocity = secondVelocity :=
    relativeVelocity_eq_zero_of_two_affine_contacts
      hdimension hepsilon (by exact_mod_cast hst) hfirstAffine hsecondAffine
  have hcoefficient :
      collisionCoefficient firstVelocity secondVelocity secondNormal = 0 := by
    simp [hvelocity, collisionCoefficient]
  have hrelativeOrigin :
      firstOrigin - secondOrigin = epsilon • firstNormal := by
    calc
      firstOrigin - secondOrigin =
          (firstOrigin + (s : ℝ) • firstVelocity) -
            (secondOrigin + (s : ℝ) • secondVelocity) := by
              rw [hvelocity]
              module
      _ = epsilon • firstNormal := hfirstAffine.1
  refine ⟨firstOrigin, firstVelocity, secondOrigin, secondVelocity,
    hfirstPosition, hfirstVelocity, hsecondPosition, hsecondVelocity,
    hvelocity, hcoefficient, ?_⟩
  intro u hu
  constructor
  · rw [hfirstPositionIcc hu, hsecondPositionIcc hu, hvelocity]
    calc
      (firstOrigin + (u : ℝ) • secondVelocity) -
          (secondOrigin + (u : ℝ) • secondVelocity) =
          firstOrigin - secondOrigin := by module
      _ = epsilon • firstNormal := hrelativeOrigin
  · exact hfirstAffine.2

/-! ## Pullback to a genuine Definition-3.8 reduction -/

/-- A segment incident to an atom on a specified side maps to a piece
approaching the atom's actual event time from that side.  This is uniform in
the collision/overlap kind of the atom. -/
private theorem TopologicalReduction.incidentPiece_approaches_eventTime
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.Atom)
    (segment : data.incidence.MaximalOvSegment) (side : Side)
    (hincident : segment.IncidentAtOnSide atom side) :
    (reduction.segmentPieceEquiv segment).1.ApproachesTimeFromSide side
      (reduction.events.eventTime atom) := by
  cases hkind : data.incidence.atomKind atom with
  | C =>
      let collisionAtom : data.incidence.CollisionAtom := ⟨atom, hkind⟩
      have htouch := reduction.collision_incidence
        collisionAtom segment side hincident
      rw [reduction.events.collision_time collisionAtom]
      exact htouch.1
  | O =>
      let overlapAtom : data.incidence.OverlapAtom := ⟨atom, hkind⟩
      have htouch := reduction.overlap_incidence
        overlapAtom segment side hincident
      rw [reduction.events.overlap_time overlapAtom]
      exact htouch.1

/-- At either kind of represented event, two distinct participating particle
labels supplied by two incident pieces yield the same ordered path-level
pre-collisional witness.  In the O-case the unordered pair stored by the
occurrence is oriented using the two labels; in the C-case uniqueness of the
exactly discontinuous pair supplies the orientation. -/
private theorem TopologicalReduction.exists_precollisionalAt_of_incident_pieces
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (atom : data.incidence.Atom)
    (first second : data.incidence.MaximalOvSegment) (side : Side)
    (hfirst : first.IncidentAtOnSide atom side)
    (hsecond : second.IncidentAtOnSide atom side)
    (hparticles :
      (reduction.segmentPieceEquiv first).1.particle ≠
        (reduction.segmentPieceEquiv second).1.particle) :
    ∃ normal : Boltzmann.Velocity d,
      PrecollisionalAt epsilon gamma (reduction.events.eventTime atom)
        (reduction.segmentPieceEquiv first).1.particle
        (reduction.segmentPieceEquiv second).1.particle normal := by
  cases hkind : data.incidence.atomKind atom with
  | C =>
      let collisionAtom : data.incidence.CollisionAtom := ⟨atom, hkind⟩
      have htouchFirst := reduction.collision_incidence
        collisionAtom first side hfirst
      have htouchSecond := reduction.collision_incidence
        collisionAtom second side hsecond
      have hpartFirst := htouchFirst.2
      have hpartSecond := htouchSecond.2
      rw [← reduction.events.collision_time collisionAtom] at hpartFirst hpartSecond
      obtain ⟨firstOther, normal, hcollisionFirst⟩ := hpartFirst
      obtain ⟨secondOther, _secondNormal, hcollisionSecond⟩ := hpartSecond
      rcases hcollisionFirst.eq_or_swap hcollisionSecond with
        hsame | hswapped
      · exact (hparticles hsame.1).elim
      · refine ⟨normal, ?_⟩
        simpa only [hswapped.2] using hcollisionFirst.precollisional
  | O =>
      let overlapAtom : data.incidence.OverlapAtom := ⟨atom, hkind⟩
      have htouchFirst := reduction.overlap_incidence
        overlapAtom first side hfirst
      have htouchSecond := reduction.overlap_incidence
        overlapAtom second side hsecond
      obtain ⟨i, j, normal, hpair, hoverlap⟩ :=
        (reduction.events.overlapEmbedding overlapAtom).overlapAtUnorderedPair
      have hmemFirst := htouchFirst.2
      have hmemSecond := htouchSecond.2
      rw [hpair, Sym2.mem_iff] at hmemFirst hmemSecond
      rcases hmemFirst with hfirstI | hfirstJ <;>
        rcases hmemSecond with hsecondI | hsecondJ
      · exact (hparticles (hfirstI.trans hsecondI.symm)).elim
      · refine ⟨normal, ?_⟩
        rw [← reduction.events.overlap_time overlapAtom] at hoverlap
        simpa only [hfirstI, hsecondJ] using hoverlap.precollisional
      · refine ⟨-normal, ?_⟩
        rw [← reduction.events.overlap_time overlapAtom] at hoverlap
        simpa only [hfirstJ, hsecondI] using hoverlap.swap.precollisional
      · exact (hparticles (hfirstJ.trans hsecondJ.symm)).elim

/-- The strongest premise-free Definition-3.8 pullback presently available.

Suppose two distinct represented maximal ov-segments leave one atom on their
top sides and reach a later atom on their bottom sides.  The genuine
segment-piece equivalence, the C/O event correspondences, and the incidence
laws orient the two physical particle labels at both events.  Euclidean
free-flight geometry then forces equal velocities, zero incoming radial
coefficient at the later event, and persistent contact throughout the closed
event interval.

This theorem covers all four collision/overlap kind combinations for the two
atoms.  It deliberately concludes the exact persistent-contact obstruction,
not equality of the two segment carriers. -/
theorem TopologicalReduction.persistent_contact_of_two_distinct_segments
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (first second : data.incidence.MaximalOvSegment)
    (hsegments : first ≠ second)
    (earlier later : data.incidence.Atom)
    (hfirstEarlier : first.IncidentAtOnSide earlier .top)
    (hsecondEarlier : second.IncidentAtOnSide earlier .top)
    (hfirstLater : first.IncidentAtOnSide later .bottom)
    (hsecondLater : second.IncidentAtOnSide later .bottom)
    (htime : reduction.events.eventTime earlier <
      reduction.events.eventTime later) :
    ∃ (firstNormal secondNormal : Boltzmann.Velocity d),
      PrecollisionalAt epsilon gamma (reduction.events.eventTime earlier)
          (reduction.segmentPieceEquiv first).1.particle
          (reduction.segmentPieceEquiv second).1.particle firstNormal ∧
      PrecollisionalAt epsilon gamma (reduction.events.eventTime later)
          (reduction.segmentPieceEquiv first).1.particle
          (reduction.segmentPieceEquiv second).1.particle secondNormal ∧
      ∃ (firstOrigin : Boltzmann.Position d)
          (firstVelocity : Boltzmann.Velocity d)
          (secondOrigin : Boltzmann.Position d)
          (secondVelocity : Boltzmann.Velocity d),
        Set.EqOn
            (trajectoryPosition gamma
              (reduction.segmentPieceEquiv first).1.particle)
            (fun u => firstOrigin + (u : ℝ) • firstVelocity)
            (reduction.segmentPieceEquiv first).1.times ∧
        Set.EqOn
            (trajectoryVelocity gamma
              (reduction.segmentPieceEquiv first).1.particle)
            (fun _ => firstVelocity)
            (reduction.segmentPieceEquiv first).1.times ∧
        Set.EqOn
            (trajectoryPosition gamma
              (reduction.segmentPieceEquiv second).1.particle)
            (fun u => secondOrigin + (u : ℝ) • secondVelocity)
            (reduction.segmentPieceEquiv second).1.times ∧
        Set.EqOn
            (trajectoryVelocity gamma
              (reduction.segmentPieceEquiv second).1.particle)
            (fun _ => secondVelocity)
            (reduction.segmentPieceEquiv second).1.times ∧
        firstVelocity = secondVelocity ∧
        collisionCoefficient firstVelocity secondVelocity secondNormal = 0 ∧
        ∀ u ∈ Set.Icc (reduction.events.eventTime earlier)
            (reduction.events.eventTime later),
          ContactAtNormal epsilon
            (trajectoryPosition gamma
              (reduction.segmentPieceEquiv first).1.particle u)
            (trajectoryPosition gamma
              (reduction.segmentPieceEquiv second).1.particle u)
            firstNormal := by
  have hstartFirst := reduction.incidentPiece_approaches_eventTime
    earlier first .top hfirstEarlier
  have hstartSecond := reduction.incidentPiece_approaches_eventTime
    earlier second .top hsecondEarlier
  have hendFirst := reduction.incidentPiece_approaches_eventTime
    later first .bottom hfirstLater
  have hendSecond := reduction.incidentPiece_approaches_eventTime
    later second .bottom hsecondLater
  have hpieces : reduction.segmentPieceEquiv first ≠
      reduction.segmentPieceEquiv second := by
    intro hequal
    exact hsegments (reduction.segmentPieceEquiv.injective hequal)
  have hparticles :
      (reduction.segmentPieceEquiv first).1.particle ≠
        (reduction.segmentPieceEquiv second).1.particle := by
    intro hequal
    apply hpieces
    exact maximalTrajectoryLinearPiece_eq_of_approaches_top
      _ _ hequal hstartFirst hstartSecond
  obtain ⟨firstNormal, hfirstPrecollisional⟩ :=
    reduction.exists_precollisionalAt_of_incident_pieces
      earlier first second .top hfirstEarlier hsecondEarlier hparticles
  obtain ⟨secondNormal, hsecondPrecollisional⟩ :=
    reduction.exists_precollisionalAt_of_incident_pieces
      later first second .bottom hfirstLater hsecondLater hparticles
  have hlaterHorizon : reduction.events.eventTime later ≤
      reductionHorizon data tau :=
    (reduction.eventTime_mem_reductionTimeWindow later).2
  have hadmissible : AdmissibleTrajectoryOn epsilon gamma
      (Set.Icc 0 (reductionHorizon data tau)) := by
    simpa only [reductionTimeWindow] using reduction.trajectoryAdmissible
  obtain ⟨firstOrigin, firstVelocity, secondOrigin, secondVelocity,
      hfirstPosition, hfirstVelocity, hsecondPosition, hsecondVelocity,
      hvelocity, hcoefficient, hpersistent⟩ :=
    maximalTrajectoryLinearPieces_persistent_contact_of_two_contacts
      reduction.dimension_at_least_two reduction.epsilon_pos hadmissible
      (reduction.segmentPieceEquiv first)
      (reduction.segmentPieceEquiv second)
      hstartFirst hstartSecond hendFirst hendSecond htime hlaterHorizon
      hfirstPrecollisional.2.1 hsecondPrecollisional
  exact ⟨firstNormal, secondNormal, hfirstPrecollisional,
    hsecondPrecollisional, firstOrigin, firstVelocity, secondOrigin,
    secondVelocity, hfirstPosition, hfirstVelocity, hsecondPosition,
    hsecondVelocity, hvelocity, hcoefficient, hpersistent⟩

/-- Source-facing oriented-path form of
`persistent_contact_of_two_distinct_segments`.  The actual maximal oriented
ov-segments are transported through Definition 3.8's genuine
`orientedSegmentPieceEquiv`; no representative is chosen or discarded. -/
theorem TopologicalReduction.persistent_contact_of_two_distinct_oriented_segments
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (first second :
      RawIncidence.OvSegment.MaximalOrientedOvSegment data.incidence)
    (hsegments : first ≠ second)
    (earlier later : data.incidence.Atom)
    (hfirstEarlier :
      ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv
        reduction.moleculeWellFormed.linePathWellFormed) first).IncidentAtOnSide
          earlier .top)
    (hsecondEarlier :
      ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv
        reduction.moleculeWellFormed.linePathWellFormed) second).IncidentAtOnSide
          earlier .top)
    (hfirstLater :
      ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv
        reduction.moleculeWellFormed.linePathWellFormed) first).IncidentAtOnSide
          later .bottom)
    (hsecondLater :
      ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv
        reduction.moleculeWellFormed.linePathWellFormed) second).IncidentAtOnSide
          later .bottom)
    (htime : reduction.events.eventTime earlier <
      reduction.events.eventTime later) :
    ∃ (firstNormal secondNormal : Boltzmann.Velocity d),
      PrecollisionalAt epsilon gamma (reduction.events.eventTime earlier)
          (reduction.orientedSegmentPieceEquiv first).1.particle
          (reduction.orientedSegmentPieceEquiv second).1.particle firstNormal ∧
      PrecollisionalAt epsilon gamma (reduction.events.eventTime later)
          (reduction.orientedSegmentPieceEquiv first).1.particle
          (reduction.orientedSegmentPieceEquiv second).1.particle secondNormal ∧
      ∃ (firstOrigin : Boltzmann.Position d)
          (firstVelocity : Boltzmann.Velocity d)
          (secondOrigin : Boltzmann.Position d)
          (secondVelocity : Boltzmann.Velocity d),
        Set.EqOn
            (trajectoryPosition gamma
              (reduction.orientedSegmentPieceEquiv first).1.particle)
            (fun u => firstOrigin + (u : ℝ) • firstVelocity)
            (reduction.orientedSegmentPieceEquiv first).1.times ∧
        Set.EqOn
            (trajectoryVelocity gamma
              (reduction.orientedSegmentPieceEquiv first).1.particle)
            (fun _ => firstVelocity)
            (reduction.orientedSegmentPieceEquiv first).1.times ∧
        Set.EqOn
            (trajectoryPosition gamma
              (reduction.orientedSegmentPieceEquiv second).1.particle)
            (fun u => secondOrigin + (u : ℝ) • secondVelocity)
            (reduction.orientedSegmentPieceEquiv second).1.times ∧
        Set.EqOn
            (trajectoryVelocity gamma
              (reduction.orientedSegmentPieceEquiv second).1.particle)
            (fun _ => secondVelocity)
            (reduction.orientedSegmentPieceEquiv second).1.times ∧
        firstVelocity = secondVelocity ∧
        collisionCoefficient firstVelocity secondVelocity secondNormal = 0 ∧
        ∀ u ∈ Set.Icc (reduction.events.eventTime earlier)
            (reduction.events.eventTime later),
          ContactAtNormal epsilon
            (trajectoryPosition gamma
              (reduction.orientedSegmentPieceEquiv first).1.particle u)
            (trajectoryPosition gamma
              (reduction.orientedSegmentPieceEquiv second).1.particle u)
            firstNormal := by
  let classEquiv :=
    RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv
      reduction.moleculeWellFormed.linePathWellFormed
  have hclasses : classEquiv first ≠ classEquiv second := by
    intro hequal
    exact hsegments (classEquiv.injective hequal)
  have hpersistent := reduction.persistent_contact_of_two_distinct_segments
    (classEquiv first) (classEquiv second) hclasses earlier later
    (by simpa only [classEquiv] using hfirstEarlier)
    (by simpa only [classEquiv] using hsecondEarlier)
    (by simpa only [classEquiv] using hfirstLater)
    (by simpa only [classEquiv] using hsecondLater) htime
  simpa only [TopologicalReduction.orientedSegmentPieceEquiv,
    Equiv.trans_apply, classEquiv] using hpersistent

/-! ## A compiled dependency countermodel for the missing O/O law -/

private def stationaryContactNormal : Boltzmann.Velocity 2 :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private def stationaryContactConfiguration : Boltzmann.Configuration 2 2 :=
  fun particle =>
    (if particle = (0 : Fin 2) then stationaryContactNormal else 0, 0)

private def stationaryContactTrajectory : RawTrajectory 2 2 :=
  fun _ => stationaryContactConfiguration

private theorem stationaryContactNormal_norm :
    ‖stationaryContactNormal‖ = 1 := by
  simp [stationaryContactNormal, PiLp.norm_single]

private theorem stationaryContact_particleFreeFlightOn
    (particle : Fin 2) (times : Set ℝ≥0) :
    ParticleFreeFlightOn stationaryContactTrajectory particle times := by
  refine ⟨Boltzmann.position (stationaryContactConfiguration particle), 0,
    ?_, ?_⟩
  · intro time _htime
    simp [trajectoryPosition, stationaryContactTrajectory, Boltzmann.position]
  · intro time _htime
    simp [trajectoryVelocity, stationaryContactTrajectory,
      stationaryContactConfiguration, Boltzmann.velocity]

private theorem stationaryContact_overlapAtPair (time : ℝ≥0) :
    OverlapAtPair 1 stationaryContactTrajectory time (0 : Fin 2) (1 : Fin 2)
      stationaryContactNormal := by
  refine
    { precollisional := ?_
      firstContinuous := ?_
      secondContinuous := ?_ }
  · refine ⟨by decide, ?_, ?_⟩
    · constructor
      · simp [stationaryContactTrajectory, stationaryContactConfiguration,
          stationaryContactNormal, Boltzmann.position]
      · exact stationaryContactNormal_norm
    · simp [collisionCoefficient, stationaryContactTrajectory,
        stationaryContactConfiguration, Boltzmann.velocity]
  · change ContinuousAt (fun _ : ℝ≥0 => (0 : Boltzmann.Velocity 2)) time
    exact continuousAt_const
  · change ContinuousAt (fun _ : ℝ≥0 => (0 : Boltzmann.Velocity 2)) time
    exact continuousAt_const

private theorem stationaryContact_admissible :
    AdmissibleTrajectory 1 stationaryContactTrajectory := by
  refine
    { piecewiseAffine := ?_
      positionContinuous := ?_
      velocityLeftContinuous := ?_
      discontinuityTimesDiscrete := ?_
      collisionLaw := ?_ }
  · intro particle
    refine ⟨∅, Set.Finite.isDiscrete Set.finite_empty, ?_⟩
    intro firstTime secondTime htime hdisjoint
    exact stationaryContact_particleFreeFlightOn particle
      (Set.Ioo firstTime secondTime)
  · intro particle
    change Continuous
      (fun _ : ℝ≥0 => Boltzmann.position
        (stationaryContactConfiguration particle))
    exact continuous_const
  · intro particle time
    change ContinuousWithinAt (fun _ : ℝ≥0 => (0 : Boltzmann.Velocity 2))
      (Set.Iic time) time
    exact continuousAt_const.continuousWithinAt
  · have hempty :
        velocityDiscontinuityTimes stationaryContactTrajectory = ∅ := by
      ext time
      simp only [velocityDiscontinuityTimes, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨particle, hdiscontinuous⟩
      apply hdiscontinuous
      change ContinuousAt (fun _ : ℝ≥0 => (0 : Boltzmann.Velocity 2)) time
      exact continuousAt_const
    rw [hempty]
    exact Set.Finite.isDiscrete Set.finite_empty
  · intro time hdiscontinuous
    rcases hdiscontinuous with ⟨particle, hparticle⟩
    exfalso
    apply hparticle
    change ContinuousAt (fun _ : ℝ≥0 => (0 : Boltzmann.Velocity 2)) time
    exact continuousAt_const

private theorem stationaryContact_freeFlightTrajectory :
    FreeFlightTrajectory 1 stationaryContactTrajectory := by
  intro particle firstTime secondTime _hfree
  exact stationaryContact_particleFreeFlightOn particle
    (Set.Ioo firstTime secondTime)

/-- Definition 3.7 admissibility and the exact free-flight law do not exclude
two distinct overlap occurrences of one unordered particle pair.  The witness
uses two stationary particles in `R^2` at permanent unit separation.  It is a
physical dependency countermodel, not a constructed `TopologicalReduction`
countermodel. -/
theorem exists_admissible_freeFlight_with_persistent_overlap :
    ∃ gamma : RawTrajectory 2 2,
      AdmissibleTrajectory 1 gamma ∧
      FreeFlightTrajectory 1 gamma ∧
      (∀ time : ℝ≥0,
        OverlapAtUnorderedPair 1 gamma time
          (Sym2.mk (0 : Fin 2) (1 : Fin 2))) ∧
      ∃ first second : OverlapOccurrenceOn 1 gamma 1,
        first ≠ second ∧ first.pair = second.pair := by
  refine ⟨stationaryContactTrajectory, stationaryContact_admissible,
    stationaryContact_freeFlightTrajectory, ?_, ?_⟩
  · intro time
    exact ⟨0, 1, stationaryContactNormal, rfl,
      stationaryContact_overlapAtPair time⟩
  · let pair : Sym2 (Fin 2) := Sym2.mk 0 1
    have hoverlap (time : ℝ≥0) :
        OverlapAtUnorderedPair 1 stationaryContactTrajectory time pair :=
      ⟨0, 1, stationaryContactNormal, rfl,
        stationaryContact_overlapAtPair time⟩
    let first : OverlapOccurrenceOn 1 stationaryContactTrajectory 1 :=
      ⟨(0, pair), by exact ⟨by simp, hoverlap 0⟩⟩
    let second : OverlapOccurrenceOn 1 stationaryContactTrajectory 1 :=
      ⟨(1, pair), by exact ⟨by simp, hoverlap 1⟩⟩
    refine ⟨first, second, ?_, rfl⟩
    intro hequal
    have htime : (0 : ℝ≥0) = 1 :=
      congrArg (fun event : OverlapOccurrenceOn 1
        stationaryContactTrajectory 1 => event.1.1) hequal
    norm_num at htime

end

end Boltzmann.Molecule
