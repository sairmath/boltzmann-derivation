module

public import Boltzmann.HardSphere.PhysicalCollisionWordActualEvents
public import Boltzmann.HardSphere.CanonicalCollisionLinePhasePersistence
public import Boltzmann.Molecule.FiniteTouchRank

/-!
# Genuine phases on the actual collision word's gap edges

Locked source: arXiv:2408.07818v3, Definitions 3.1 and 3.7--3.9,
Definition 7.3 and Remark 7.4(1), printed pages 25--28 and 64.
Each original gap edge is assigned its actual inverse-clock phase:
the initial configuration on gap zero, and the outgoing phase of its
previous OWN participating event on a positive gap. Intervening events
on other particles are handled by proved coordinate persistence.

The event list is the actual strict past of the supplied finite horizon.
Zero-time events are retained; query-time events are not executed. Thus
the intended completed trajectory is the incoming history's free
continuation, not the unrestricted future of the original trajectory.
This module constructs phases and proves port readers only. It does not
claim an assembled global trajectory equality, layer data, a maximal-piece
bijection, a prescribed reduction or measurable event-code selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- The SAME physical particle's actual phase on a semantic gap edge.
The previous event is decoded from its literal participating-event rank. -/
def strictPastCollisionWordGapPhase
    (gap : PhysicalCollisionWordEdge regular.strictPastCollisionOrderedPairs) : PhasePoint d :=
  if zeroGap : gap.2.val = 0 then initial gap.1
  else
    certificate.strictPastOutgoingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling regular
      (Fin.cast regular.strictPastCollisionOrderedPairs_length
        ((physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs gap.1).orderEmbOfFin rfl
          ⟨gap.2.val - 1, by
            change gap.2.val - 1 <
              physicalCollisionWordTouchCount regular.strictPastCollisionOrderedPairs gap.1
            have bound := gap.2.isLt
            omega⟩))
      (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs gap.1)

/-- The phase assignment on the actual RawIncidence edge carrier, pulled
back through its exact dependent gap-edge naming equivalence. -/
def strictPastCollisionWordEdgePhases : Definition73AllEdgePhaseConfiguration d
    (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) :=
  fun edge => certificate.strictPastCollisionWordGapPhase regular
    ((physicalCollisionWordEdgeEquivIdentity regular.strictPastCollisionOrderedPairs).symm edge)

/-- Actual edge naming retains the complete semantic gap-phase assignment. -/
theorem strictPastCollisionWordEdgePhases_naming
    (gap : PhysicalCollisionWordEdge regular.strictPastCollisionOrderedPairs) :
    certificate.strictPastCollisionWordEdgePhases regular
        (physicalCollisionWordEdgeEquivIdentity regular.strictPastCollisionOrderedPairs gap) =
      certificate.strictPastCollisionWordGapPhase regular gap := by
  simp only [strictPastCollisionWordEdgePhases, Equiv.symm_apply_apply]

/-- Gap zero has the original physical initial phase, also on isolated lines. -/
theorem strictPastCollisionWordGapPhase_zero (particle : Fin N) :
    certificate.strictPastCollisionWordGapPhase regular
      ⟨particle, ⟨0, Nat.zero_lt_succ _⟩⟩ = initial particle := by
  simp only [strictPastCollisionWordGapPhase, dite_true]

private theorem participant_mem_touches
    (event : Fin regular.strictPastCollisionOrderedPairs.length) (slot : Bool) :
    event ∈ physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs
      (physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event slot) := by
  cases slot <;> simp [physicalCollisionWordTouches]

/-- The outgoing gap at an event decodes back to that SAME event, not to
an arbitrary collision with the same physical pair. -/
theorem strictPastCollisionWordGapPhase_top
    (event : Fin regular.strictPastCollisionOrderedPairs.length) (slot : Bool) :
    certificate.strictPastCollisionWordGapPhase regular
        (physicalCollisionWordPortEdge regular.strictPastCollisionOrderedPairs (event, slot, .top)) =
      certificate.strictPastOutgoingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling regular
        (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
        (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs
          (physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event slot)) := by
  have positive : physicalCollisionWordRank regular.strictPastCollisionOrderedPairs event slot + 1 ≠ 0 :=
    Nat.succ_ne_zero _
  have decoded := orderEmbOfFin_finiteTouchRank
    (physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs
      (physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event slot))
    event (participant_mem_touches certificate regular event slot)
  unfold strictPastCollisionWordGapPhase
  simp only [physicalCollisionWordPortEdge, dite_eq_right positive, Nat.add_sub_cancel]
  unfold physicalCollisionWordRank
  erw [decoded]

/-- Literal top-port phase reader on the original raw incidence. -/
theorem strictPastCollisionWordEdgePhases_top_port
    (event : Fin regular.strictPastCollisionOrderedPairs.length) (slot : Bool) :
    certificate.strictPastCollisionWordEdgePhases regular
        ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).portEdge
          (physicalCollisionWordPortEquivIdentity regular.strictPastCollisionOrderedPairs
            (event, slot, .top))) =
      certificate.strictPastOutgoingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling regular
        (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
        (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs
          (physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event slot)) := by
  rw [physicalCollisionWordRawIncidence_portEdge_naming,
    certificate.strictPastCollisionWordEdgePhases_naming regular]
  exact certificate.strictPastCollisionWordGapPhase_top regular event slot

private theorem touches_iff_participating_line
    (event : Fin regular.strictPastCollisionOrderedPairs.length) (particle : Fin N) :
    event ∈ physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle ↔
      physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle =
        (regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling
          (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).1.1 ∨
      physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle =
        (regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling
          (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).1.2 := by
  let index := Fin.cast regular.strictPastCollisionOrderedPairs_length event
  have first :
      physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle =
          (regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling index).1.1 ↔
        (regular.strictPastCollisionOrderedPair index).1.1 = particle := by
    calc
      _ ↔ regular.strictPastCollisionWordLineLabeling
          (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle) =
          regular.strictPastCollisionWordLineLabeling
            (regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling index).1.1 :=
        regular.strictPastCollisionWordLineLabeling.injective.eq_iff.symm
      _ ↔ particle = (regular.strictPastCollisionOrderedPair index).1.1 := by
        erw [regular.strictPastCollisionWordLineLabeling_naming,
          regular.strictPastCollisionLinePair_first_label]
        rfl
      _ ↔ _ := eq_comm
  have second :
      physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle =
          (regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling index).1.2 ↔
        (regular.strictPastCollisionOrderedPair index).1.2 = particle := by
    calc
      _ ↔ regular.strictPastCollisionWordLineLabeling
          (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle) =
          regular.strictPastCollisionWordLineLabeling
            (regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling index).1.2 :=
        regular.strictPastCollisionWordLineLabeling.injective.eq_iff.symm
      _ ↔ particle = (regular.strictPastCollisionOrderedPair index).1.2 := by
        erw [regular.strictPastCollisionWordLineLabeling_naming,
          regular.strictPastCollisionLinePair_second_label]
        rfl
      _ ↔ _ := eq_comm
  erw [first, second]
  simp only [physicalCollisionWordTouches, Finset.mem_filter, Finset.mem_univ, true_and,
    physicalCollisionWordParticipant, regular.strictPastCollisionOrderedPairs_get]
  rfl

private theorem not_mem_touches_not_participating
    (event : Fin regular.strictPastCollisionOrderedPairs.length) (particle : Fin N)
    (absent : event ∉ physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle) :
    physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle ≠
        (regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling
          (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).1.1 ∧
      physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle ≠
        (regular.strictPastCollisionLinePair (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling
          (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).1.2 := by
  exact not_or.mp (fun involved => absent
    ((touches_iff_participating_line certificate regular event particle).mpr involved))

/-- Between consecutive OWN events the outgoing phase persists on this
particle, even though other particles can collide arbitrarily often there. -/
theorem strictPastCollisionWord_incoming_eq_outgoing_of_no_touch_between
    (first last : Fin regular.strictPastCollisionOrderedPairs.length) (particle : Fin N)
    (ordered : first < last)
    (noTouch : ∀ middle ∈ physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle,
      ¬ (first < middle ∧ middle < last)) :
    certificate.strictPastIncomingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling regular
        (Fin.cast regular.strictPastCollisionOrderedPairs_length last)
        (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle) =
      certificate.strictPastOutgoingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling regular
        (Fin.cast regular.strictPastCollisionOrderedPairs_length first)
        (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle) := by
  let firstIndex := Fin.cast regular.strictPastCollisionOrderedPairs_length first
  let lastIndex := Fin.cast regular.strictPastCollisionOrderedPairs_length last
  have nextBound : firstIndex.val + 1 < regular.strictPastCollisionCount := by
    have lastBound := lastIndex.isLt
    have order : firstIndex.val < lastIndex.val := ordered
    omega
  let next : Fin regular.strictPastCollisionCount := ⟨firstIndex.val + 1, nextBound⟩
  have nextLe : next.val ≤ lastIndex.val := by
    have order : firstIndex.val < lastIndex.val := ordered
    exact Nat.succ_le_of_lt order
  have persistence := certificate.strictPastIncomingLinePhases_eq_of_no_participation_between (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
    regular.strictPastCollisionWordLineLabeling regular next lastIndex nextLe
    (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle)
    (by
      intro index lower upper
      let original := Fin.cast regular.strictPastCollisionOrderedPairs_length.symm index
      have absent : original ∉
          physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle := by
        intro member
        apply noTouch original member
        constructor
        · change first.val < index.val
          change first.val + 1 ≤ index.val at lower
          omega
        · exact upper
      have notParticipating :=
        not_mem_touches_not_participating certificate regular original particle absent
      exact notParticipating)
  have adjacent := congrFun
    (certificate.strictPastOutgoingLinePhases_eq_nextIncoming (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
      regular.strictPastCollisionWordLineLabeling regular firstIndex next rfl)
    (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle)
  exact persistence.trans adjacent.symm

/-- The incoming gap uses the actual current incoming phase. Its previous
own event, when present, is derived from the exact rank decoder. -/
theorem strictPastCollisionWordGapPhase_bottom
    (event : Fin regular.strictPastCollisionOrderedPairs.length) (slot : Bool) :
    certificate.strictPastCollisionWordGapPhase regular
        (physicalCollisionWordPortEdge regular.strictPastCollisionOrderedPairs (event, slot, .bottom)) =
      certificate.strictPastIncomingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling regular
        (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
        (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs
          (physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event slot)) := by
  let particle := physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event slot
  let touches := physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle
  let rank := physicalCollisionWordRank regular.strictPastCollisionOrderedPairs event slot
  have member : event ∈ touches := participant_mem_touches certificate regular event slot
  by_cases zeroRank : rank = 0
  · have actualInitial := certificate.strictPastIncomingLinePhases_eq_initial_of_no_prior_participation (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
      regular.strictPastCollisionWordLineLabeling regular
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
      (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle)
      (by
        intro index before
        let original := Fin.cast regular.strictPastCollisionOrderedPairs_length.symm index
        have absent : original ∉ touches := by
          intro earlierMember
          have smaller := (finiteTouchRank_lt_iff touches original event earlierMember member).mpr
            (show original < event from before)
          change (touches.filter (fun earlier => earlier < original)).card < rank at smaller
          omega
        have notParticipating :=
          not_mem_touches_not_participating certificate regular original particle absent
        exact notParticipating)
    rw [regular.strictPastCollisionWordLineLabeling_naming] at actualInitial
    have zeroOriginal : physicalCollisionWordRank regular.strictPastCollisionOrderedPairs event slot = 0 :=
      zeroRank
    simpa only [strictPastCollisionWordGapPhase, physicalCollisionWordPortEdge,
      Nat.add_zero, dite_eq_left zeroOriginal] using actualInitial.symm
  · have rankPositive : 0 < rank := Nat.pos_of_ne_zero zeroRank
    have rankBound : rank < touches.card :=
      physicalCollisionWordRank_lt_touchCount regular.strictPastCollisionOrderedPairs event slot
    let previousRank : Fin touches.card := ⟨rank - 1, by omega⟩
    let previous := touches.orderEmbOfFin rfl previousRank
    have previousMember : previous ∈ touches := touches.orderEmbOfFin_mem rfl previousRank
    have previousRankEq : (touches.filter (fun earlier => earlier < previous)).card = rank - 1 :=
      finiteTouchRank_orderEmbOfFin touches previousRank
    have consecutive : (touches.filter (fun earlier => earlier < previous)).card + 1 =
        (touches.filter (fun earlier => earlier < event)).card := by
      change (touches.filter (fun earlier => earlier < previous)).card + 1 = rank
      omega
    have orderAndGap := (finiteTouchRank_succ_iff touches previous event previousMember member).mp consecutive
    have persistence := certificate.strictPastCollisionWord_incoming_eq_outgoing_of_no_touch_between
      regular previous event particle orderAndGap.1 orderAndGap.2
    have nonzeroOriginal : physicalCollisionWordRank regular.strictPastCollisionOrderedPairs event slot ≠ 0 :=
      zeroRank
    unfold strictPastCollisionWordGapPhase
    simp only [physicalCollisionWordPortEdge, Nat.add_zero, dite_eq_right nonzeroOriginal]
    exact persistence.symm

/-- Literal bottom-port phase reader, without any supplied phase alignment. -/
theorem strictPastCollisionWordEdgePhases_bottom_port
    (event : Fin regular.strictPastCollisionOrderedPairs.length) (slot : Bool) :
    certificate.strictPastCollisionWordEdgePhases regular
        ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).portEdge
          (physicalCollisionWordPortEquivIdentity regular.strictPastCollisionOrderedPairs
            (event, slot, .bottom))) =
      certificate.strictPastIncomingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling regular
        (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
        (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs
          (physicalCollisionWordParticipant regular.strictPastCollisionOrderedPairs event slot)) := by
  rw [physicalCollisionWordRawIncidence_portEdge_naming,
    certificate.strictPastCollisionWordEdgePhases_naming regular]
  exact certificate.strictPastCollisionWordGapPhase_bottom regular event slot

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
