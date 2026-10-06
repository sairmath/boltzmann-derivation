module

public import Boltzmann.HardSphere.Section5ChronologicalMixedWord
public import Boltzmann.Molecule.FiniteTouchRank
public import Boltzmann.Molecule.PhysicalCollisionWordAtomPresentation
public import Boltzmann.Molecule.Definition73RegularContactSupport
public import Boltzmann.Molecule.PhysicalCollisionWordGapTimeCells
public import Boltzmann.Molecule.ScheduledFrontierIndexCut

/-!
# Mixed-word gap phases from the actual chronological prefix states

The existing physical word keeps its literal particle, event, port and gap
identities. A gap reads the incoming prefix state of its next OWN event,
or the terminal state when there is none. The existing finite touch ranks
identify both port readers. Only updates on the two participating particles
are used; C and O events share this same construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
noncomputable section

variable {d N : ℕ}
  (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  (states : ℕ → Configuration d N)

/-- Literal gap phase: the next touching event's incoming state, with the
last state on the terminal gap (also covering untouched particle lines). -/
def gapPhase (gap : PhysicalCollisionWordEdge word) : PhasePoint d :=
  if beforeEnd : gap.2.val < physicalCollisionWordTouchCount word gap.1 then
    states (((physicalCollisionWordTouches word gap.1).orderEmbOfFin rfl
      ⟨gap.2.val, beforeEnd⟩).val) gap.1
  else states word.length gap.1

private theorem participant_mem_touches (event : Fin word.length) (slot : Bool) :
    event ∈ physicalCollisionWordTouches word (physicalCollisionWordParticipant word event slot) := by
  cases slot <;> simp [physicalCollisionWordTouches]

private theorem states_eq_of_noTouch
    (locality : ∀ (event : Fin word.length) particle,
      event ∉ physicalCollisionWordTouches word particle →
        states (event.val + 1) particle = states event.val particle)
    (particle : Fin N) (start stop : ℕ) (ordered : start ≤ stop) (bounded : stop ≤ word.length)
    (none : ∀ event : Fin word.length, start ≤ event.val → event.val < stop →
      event ∉ physicalCollisionWordTouches word particle) :
    states stop particle = states start particle := by
  induction stop with
  | zero =>
      have equal : start = 0 := by omega
      subst start
      rfl
  | succ stop ih =>
      by_cases equal : start = stop + 1
      · rw [equal]
      · have before : start ≤ stop := by omega
        have eventBound : stop < word.length := by omega
        have unchanged := locality ⟨stop, eventBound⟩ particle
          (none ⟨stop, eventBound⟩ before (Nat.lt_succ_self stop))
        exact unchanged.trans (ih before (by omega)
          (fun event lower upper => none event lower (Nat.lt_trans upper (Nat.lt_succ_self stop))))

/-- The original incoming gap is exactly the SAME event's incoming state. -/
theorem gapPhase_bottom (event : Fin word.length) (slot : Bool) :
    gapPhase word states (physicalCollisionWordPortEdge word (event, slot, .bottom)) =
      states event.val (physicalCollisionWordParticipant word event slot) := by
  have bound := physicalCollisionWordRank_lt_touchCount word event slot
  have decoded := orderEmbOfFin_finiteTouchRank
    (physicalCollisionWordTouches word (physicalCollisionWordParticipant word event slot))
    event (participant_mem_touches word event slot)
  unfold gapPhase
  simp only [physicalCollisionWordPortEdge, Nat.add_zero, dite_eq_left bound]
  unfold physicalCollisionWordRank
  erw [decoded]

/-- The original outgoing gap reads the SAME event's outgoing state.
Intervening updates of other particles are handled by coordinate persistence. -/
theorem gapPhase_top
    (locality : ∀ (event : Fin word.length) particle,
      event ∉ physicalCollisionWordTouches word particle →
        states (event.val + 1) particle = states event.val particle)
    (event : Fin word.length) (slot : Bool) :
    gapPhase word states (physicalCollisionWordPortEdge word (event, slot, .top)) =
      states (event.val + 1) (physicalCollisionWordParticipant word event slot) := by
  let particle := physicalCollisionWordParticipant word event slot
  let touches := physicalCollisionWordTouches word particle
  let rank := physicalCollisionWordRank word event slot
  have member : event ∈ touches := participant_mem_touches word event slot
  by_cases hasNext : rank + 1 < touches.card
  · let nextIndex : Fin touches.card := ⟨rank + 1, hasNext⟩
    let next := touches.orderEmbOfFin rfl nextIndex
    have nextMember : next ∈ touches := touches.orderEmbOfFin_mem rfl nextIndex
    have nextRank : (touches.filter (fun earlier => earlier < next)).card = rank + 1 :=
      finiteTouchRank_orderEmbOfFin touches nextIndex
    have consecutive : (touches.filter (fun earlier => earlier < event)).card + 1 =
        (touches.filter (fun earlier => earlier < next)).card := nextRank.symm
    have orderAndGap := (finiteTouchRank_succ_iff touches event next member nextMember).mp consecutive
    have persistence := states_eq_of_noTouch word states locality particle (event.val + 1) next.val
      (Nat.succ_le_of_lt orderAndGap.1) next.isLt.le (by
        intro middle after before inTouches
        exact orderAndGap.2 middle inTouches ⟨Nat.lt_of_succ_le after, before⟩)
    unfold gapPhase
    have nextBound : physicalCollisionWordRank word event slot + 1 <
        physicalCollisionWordTouchCount word (physicalCollisionWordParticipant word event slot) := hasNext
    simp only [physicalCollisionWordPortEdge, dite_eq_left nextBound]
    exact persistence
  · have persistence := states_eq_of_noTouch word states locality particle
      (event.val + 1) word.length (Nat.succ_le_of_lt event.isLt) le_rfl (by
        intro middle after _ inTouches
        have later := (finiteTouchRank_lt_iff touches event middle member inTouches).mpr
          (Nat.lt_of_succ_le after)
        have upper := finiteTouchRank_lt_card touches middle inTouches
        change rank < _ at later
        omega)
    unfold gapPhase
    have nextAbsent : ¬ physicalCollisionWordRank word event slot + 1 <
        physicalCollisionWordTouchCount word (physicalCollisionWordParticipant word event slot) := hasNext
    simp only [physicalCollisionWordPortEdge, dite_eq_right nextAbsent]
    exact persistence

/-- The actual edge phases use the unchanged literal gap-edge naming. -/
def edgePhases (kinds : Fin word.length → AtomKind) :
    Definition73AllEdgePhaseConfiguration d (raw word kinds) :=
  fun edge => gapPhase word states ((physicalCollisionWordEdgeEquivIdentity word).symm edge)

/-- Kind-neutral four-port presentation on the SAME mixed-word atom. -/
def presentation (kinds : Fin word.length → AtomKind) (event : Fin word.length) :
    (raw word kinds).Definition73AtomBranchPresentation (physicalCollisionWordAtomEquivIdentity word event) := by
  let old := physicalCollisionWordAtomBranchPresentation word event
  exact ⟨old.bottomFirst, old.bottomSecond, old.topFirst, old.topSecond,
    old.bottomFirst_mem, old.bottomSecond_mem, old.topFirst_mem, old.topSecond_mem,
    old.bottomFirst_ne_second, old.topFirst_ne_second, old.first_serial, old.second_serial,
    old.bottom_exhaustive, old.top_exhaustive⟩

/-- Both incoming original port readers preserve the given physical slots. -/
theorem presentation_incoming (kinds : Fin word.length → AtomKind) (event : Fin word.length) :
    (presentation word kinds event).incomingPhasePair (edgePhases word states kinds) =
      (states event.val (word.get event).1.1, states event.val (word.get event).1.2) := by
  change (gapPhase word states ((physicalCollisionWordEdgeEquivIdentity word).symm
      ((raw word kinds).portEdge (physicalCollisionWordPortEquivIdentity word (event, false, .bottom)))),
    gapPhase word states ((physicalCollisionWordEdgeEquivIdentity word).symm
      ((raw word kinds).portEdge (physicalCollisionWordPortEquivIdentity word (event, true, .bottom))))) = _
  simp only [raw, physicalCollisionWordRawIncidence_portEdge_naming, Equiv.symm_apply_apply,
    gapPhase_bottom, physicalCollisionWordParticipant]

/-- Both outgoing original port readers preserve the given physical slots. -/
theorem presentation_outgoing (kinds : Fin word.length → AtomKind)
    (locality : ∀ (event : Fin word.length) particle,
      event ∉ physicalCollisionWordTouches word particle →
        states (event.val + 1) particle = states event.val particle)
    (event : Fin word.length) :
    (presentation word kinds event).outgoingPhasePair (edgePhases word states kinds) =
      (states (event.val + 1) (word.get event).1.1, states (event.val + 1) (word.get event).1.2) := by
  change (gapPhase word states ((physicalCollisionWordEdgeEquivIdentity word).symm
      ((raw word kinds).portEdge (physicalCollisionWordPortEquivIdentity word (event, false, .top)))),
    gapPhase word states ((physicalCollisionWordEdgeEquivIdentity word).symm
      ((raw word kinds).portEdge (physicalCollisionWordPortEquivIdentity word (event, true, .top))))) = _
  simp only [raw, physicalCollisionWordRawIncidence_portEdge_naming, Equiv.symm_apply_apply,
    gapPhase_top word states locality, physicalCollisionWordParticipant]

/-- The original list position is a genuine child-before-parent schedule,
independently of the supplied C/O marks. -/
def chronologicalSchedule (kinds : Fin word.length → AtomKind) :
    (raw word kinds).Definition73AtomLinearization where
  atomAt := physicalCollisionWordAtomEquivIdentity word
  index_lt_of_precedes := fun {child parent} chain =>
    physicalCollisionWordRawIncidence_eventIndex_lt_of_transGen_parent word parent child chain

private theorem gapPhase_eq_of_cut_bounds
    (locality : ∀ (event : Fin word.length) particle,
      event ∉ physicalCollisionWordTouches word particle →
        states (event.val + 1) particle = states event.val particle)
    (count : ℕ) (bounded : count ≤ word.length)
    (particle : Fin N) (gap : Fin (physicalCollisionWordTouchCount word particle + 1))
    (lower : ∀ index : Fin (physicalCollisionWordTouchCount word particle),
      index.val + 1 = gap.val → (physicalCollisionWordTouchEvent word particle index).val < count)
    (upper : ∀ index : Fin (physicalCollisionWordTouchCount word particle),
      index.val = gap.val → count ≤ (physicalCollisionWordTouchEvent word particle index).val) :
    gapPhase word states ⟨particle, gap⟩ = states count particle := by
  let touches := physicalCollisionWordTouches word particle
  have beforeGap (event : Fin word.length) (member : event ∈ touches)
      (rankBefore : (touches.filter (fun earlier => earlier < event)).card < gap.val) :
      event.val < count := by
    let rank : Fin touches.card := ⟨(touches.filter (fun earlier => earlier < event)).card,
      finiteTouchRank_lt_card touches event member⟩
    let previous : Fin touches.card := ⟨gap.val - 1, by
      have gapBound := gap.isLt
      change gap.val < touches.card + 1 at gapBound
      omega⟩
    have ordered : rank ≤ previous := by change rank.val ≤ previous.val; dsimp [rank, previous]; omega
    have eventBefore := (touches.orderEmbOfFin rfl).monotone ordered
    rw [orderEmbOfFin_finiteTouchRank touches event member] at eventBefore
    exact lt_of_le_of_lt eventBefore (lower previous (by dsimp [previous]; omega))
  unfold gapPhase
  dsimp only
  split_ifs with hasNext
  · let next : Fin touches.card := ⟨gap.val, hasNext⟩
    apply states_eq_of_noTouch word states locality particle count
      (touches.orderEmbOfFin rfl next).val (upper next rfl) (Fin.isLt _).le
    intro event after before member
    have eventMember : event ∈ touches := member
    have rankBefore := (finiteTouchRank_lt_iff touches event
      (touches.orderEmbOfFin rfl next) eventMember (touches.orderEmbOfFin_mem rfl next)).mpr before
    rw [finiteTouchRank_orderEmbOfFin] at rankBefore
    exact (Nat.not_lt_of_ge after) (beforeGap event eventMember rankBefore)
  · apply states_eq_of_noTouch word states locality particle count word.length bounded le_rfl
    intro event after _ member
    have rankBound := finiteTouchRank_lt_card touches event member
    have gapBound := gap.isLt
    change gap.val < touches.card + 1 at gapBound
    have rankBefore : (touches.filter (fun earlier => earlier < event)).card < gap.val := by
      change ¬ gap.val < touches.card at hasNext
      omega
    exact (Nat.not_lt_of_ge after) (beforeGap event member rankBefore)

/-- Existing scheduled-frontier incidence bounds identify the literal gap
phase with the actual prefix state, including zero and terminal prefixes.
No new frontier recursion or endpoint convention is introduced. -/
theorem edgePhases_scheduledFrontier
    (kinds : Fin word.length → AtomKind)
    (locality : ∀ (event : Fin word.length) particle,
      event ∉ physicalCollisionWordTouches word particle →
        states (event.val + 1) particle = states event.val particle)
    (path : (raw word kinds).LinePathWellFormed)
    (presentations : (raw word kinds).Definition73AtomBranchPresentationFamily)
    (count : ℕ) (bounded : count ≤ word.length) (particle : Fin N) :
    edgePhases word states kinds
      ((chronologicalSchedule word kinds).definition73ScheduledFrontierEdges path presentations
        count bounded (physicalCollisionWordLineEquivIdentity word particle)) = states count particle := by
  let frontier := (chronologicalSchedule word kinds).definition73ScheduledFrontierEdges path
    presentations count bounded (physicalCollisionWordLineEquivIdentity word particle)
  have owner := (chronologicalSchedule word kinds).lineOfEdge_definition73ScheduledFrontierEdges
    path presentations count bounded (physicalCollisionWordLineEquivIdentity word particle)
  have bounds := (chronologicalSchedule word kinds).definition73ScheduledFrontierEdges_incidence_index_bounds
    path presentations count bounded (physicalCollisionWordLineEquivIdentity word particle)
  change (raw word kinds).lineOfEdge frontier = _ at owner
  change (∀ atom, (raw word kinds).EdgeAtAtomOnSide atom .top frontier → _) ∧
    (∀ atom, (raw word kinds).EdgeAtAtomOnSide atom .bottom frontier → _) at bounds
  obtain ⟨⟨actualParticle, gap⟩, decoded⟩ := (physicalCollisionWordEdgeEquivIdentity word).surjective frontier
  have same : actualParticle = particle := by
    rw [← decoded] at owner
    exact (physicalCollisionWordLineEquivIdentity word).injective
      ((physicalCollisionWordRawIncidence_lineOfEdge_naming word ⟨actualParticle, gap⟩).symm.trans owner)
  subst actualParticle
  change gapPhase word states ((physicalCollisionWordEdgeEquivIdentity word).symm frontier) = _
  rw [← decoded, Equiv.symm_apply_apply]
  apply gapPhase_eq_of_cut_bounds word states locality count bounded particle gap
  · intro index rank
    have incident := (physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff word
      (physicalCollisionWordTouchEvent word particle index) particle gap .top).mpr ⟨index, rfl, rank⟩
    have mixed : (raw word kinds).EdgeAtAtomOnSide
        (physicalCollisionWordTouchAtom word particle index) .top frontier := by
      rw [← decoded]
      exact incident
    have bound := bounds.1 _ mixed
    change ((physicalCollisionWordAtomEquivIdentity word).symm
      (physicalCollisionWordAtomEquivIdentity word (physicalCollisionWordTouchEvent word particle index))).val < count at bound
    simpa only [Equiv.symm_apply_apply] using bound
  · intro index rank
    have incident := (physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff word
      (physicalCollisionWordTouchEvent word particle index) particle gap .bottom).mpr ⟨index, rfl, by omega⟩
    have mixed : (raw word kinds).EdgeAtAtomOnSide
        (physicalCollisionWordTouchAtom word particle index) .bottom frontier := by
      rw [← decoded]
      exact incident
    have bound := bounds.2 _ mixed
    change count ≤ ((physicalCollisionWordAtomEquivIdentity word).symm
      (physicalCollisionWordAtomEquivIdentity word (physicalCollisionWordTouchEvent word particle index))).val at bound
    simpa only [Equiv.symm_apply_apply] using bound

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
