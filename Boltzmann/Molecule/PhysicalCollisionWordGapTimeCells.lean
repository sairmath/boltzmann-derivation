module

public import Boltzmann.Molecule.PhysicalCollisionWordLinePath
public import Boltzmann.Molecule.Definition73EdgeTimeCells

/-!
# Exact time cells of the original physical-word gaps

Locked source: arXiv:2408.07818v3, Definition 3.1(1b)--(2),
Definitions 3.7--3.8 and Remark 7.4(1), printed pages 25--28 and 64--65.
The original gap edge at rank k has its top incidence at touch k-1,
when present, and its bottom incidence at touch k, when present. The
actual port carrier and literal finite-touch rank decoder prove these
incidences; no endpoint alignment is supplied.

The resulting original edge time cell is strictly after the preceding
own touch and at or before the following own touch. Event times are
ARBITRARY real numbers: no chronology, nonnegative clock, contact,
trajectory or regular-state hypothesis is used. Consequently the cells
may be empty. Untouched particles have their genuine full time cell.

This is a carrier and inequality reader, not a free-flight assertion,
maximal-piece theorem, history continuation identity or reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical
open scoped NNReal

noncomputable section

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})

/-- The actual side incidence is exactly its sorted touching event and
literal gap rank. Repeated physical pairs retain distinct event identities. -/
theorem physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff
    (event : Fin word.length) (particle : Fin N)
    (gap : Fin (physicalCollisionWordTouchCount word particle + 1)) (side : Side) :
    (physicalCollisionWordRawIncidence word).EdgeAtAtomOnSide
        (physicalCollisionWordAtomEquivIdentity word event) side
        (physicalCollisionWordGapEdge word particle gap) ↔
      ∃ index : Fin (physicalCollisionWordTouchCount word particle),
        physicalCollisionWordTouchEvent word particle index = event ∧
          index.val + (match side with | .bottom => 0 | .top => 1) = gap.val := by
  constructor
  · intro incidence
    rcases ((physicalCollisionWordRawIncidence word).edgeAtAtomOnSide_iff _ _ _).mp
      incidence with ⟨port, atomEq, sideEq, edgeEq⟩
    obtain ⟨⟨source, slot, portSide⟩, rfl⟩ :=
      (physicalCollisionWordPortEquivIdentity word).surjective port
    rw [physicalCollisionWordRawIncidence_portAtom_naming] at atomEq
    have sourceEq : source = event :=
      (physicalCollisionWordAtomEquivIdentity word).injective atomEq
    subst source
    rw [physicalCollisionWordRawIncidence_portSide_naming] at sideEq
    dsimp only at sideEq
    subst portSide
    rw [physicalCollisionWordRawIncidence_portEdge_naming] at edgeEq
    have gapEq : physicalCollisionWordPortEdge word (event, slot, side) =
        (⟨particle, gap⟩ : PhysicalCollisionWordEdge word) :=
      (physicalCollisionWordEdgeEquivIdentity word).injective edgeEq
    rcases (physicalCollisionWordPortEdge_eq_iff word event slot side
      ⟨particle, gap⟩).mp gapEq with ⟨owner, rank⟩
    dsimp only at owner rank
    have member : event ∈ physicalCollisionWordTouches word particle := by
      rw [← owner]
      cases slot <;> simp [physicalCollisionWordTouches]
    let index : Fin (physicalCollisionWordTouchCount word particle) :=
      ⟨((physicalCollisionWordTouches word particle).filter
          fun earlier => earlier < event).card,
        finiteTouchRank_lt_card (physicalCollisionWordTouches word particle) event member⟩
    refine ⟨index, ?_, ?_⟩
    · exact orderEmbOfFin_finiteTouchRank
        (physicalCollisionWordTouches word particle) event member
    · unfold physicalCollisionWordRank at rank
      rw [owner] at rank
      exact rank
  · rintro ⟨index, rfl, rank⟩
    let event := physicalCollisionWordTouchEvent word particle index
    have member := physicalCollisionWordTouchEvent_mem word particle index
    obtain ⟨slot, owner⟩ : ∃ slot : Bool,
        physicalCollisionWordParticipant word event slot = particle := by
      rcases (Finset.mem_filter.mp member).2 with first | second
      · exact ⟨false, first⟩
      · exact ⟨true, second⟩
    have originalRank : physicalCollisionWordRank word event slot = index.val := by
      unfold physicalCollisionWordRank
      rw [owner]
      exact finiteTouchRank_orderEmbOfFin (physicalCollisionWordTouches word particle) index
    apply ((physicalCollisionWordRawIncidence word).edgeAtAtomOnSide_iff _ _ _).mpr
    refine ⟨physicalCollisionWordPortEquivIdentity word (event, slot, side), ?_, ?_, ?_⟩
    · exact physicalCollisionWordRawIncidence_portAtom_naming word (event, slot, side)
    · exact physicalCollisionWordRawIncidence_portSide_naming word (event, slot, side)
    · rw [physicalCollisionWordRawIncidence_portEdge_naming]
      apply congrArg (physicalCollisionWordEdgeEquivIdentity word)
      apply (physicalCollisionWordPortEdge_eq_iff word event slot side ⟨particle, gap⟩).mpr
      refine ⟨owner, ?_⟩
      rw [originalRank]
      exact rank

variable (eventTime : Fin word.length → ℝ)

/-- Exact incoming-convention cell, stated without manufactured boundary
events: the two rank-indexed implications are vacuous at absent ends. -/
theorem mem_definition73PhysicalCollisionWordGapTimeCell_iff
    (particle : Fin N) (gap : Fin (physicalCollisionWordTouchCount word particle + 1))
    (time : ℝ≥0) :
    time ∈ definition73EdgeTimeCell
        (fun atom => eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom))
        (physicalCollisionWordGapEdge word particle gap) ↔
      (∀ index : Fin (physicalCollisionWordTouchCount word particle),
        index.val + 1 = gap.val →
          eventTime (physicalCollisionWordTouchEvent word particle index) < (time : ℝ)) ∧
      (∀ index : Fin (physicalCollisionWordTouchCount word particle),
        index.val = gap.val →
          (time : ℝ) ≤ eventTime (physicalCollisionWordTouchEvent word particle index)) := by
  constructor
  · intro cell
    constructor
    · intro index rank
      have incidence := (physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff
        word (physicalCollisionWordTouchEvent word particle index) particle gap .top).mpr
          ⟨index, rfl, rank⟩
      simpa only [Equiv.symm_apply_apply] using cell.1 _ incidence
    · intro index rank
      have incidence := (physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff
        word (physicalCollisionWordTouchEvent word particle index) particle gap .bottom).mpr
          ⟨index, rfl, rank⟩
      simpa only [Equiv.symm_apply_apply] using cell.2 _ incidence
  · rintro ⟨lower, upper⟩
    constructor
    · intro atom incidence
      obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity word).surjective atom
      obtain ⟨index, sameEvent, rank⟩ :=
        (physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff
          word event particle gap .top).mp incidence
      change eventTime event < (time : ℝ)
      rw [← sameEvent]
      exact lower index rank
    · intro atom incidence
      obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity word).surjective atom
      obtain ⟨index, sameEvent, rank⟩ :=
        (physicalCollisionWordRawIncidence_edgeAtAtomOnSide_gap_iff
          word event particle gap .bottom).mp incidence
      change (time : ℝ) ≤ eventTime event
      rw [← sameEvent]
      exact upper index rank

/-- On a touched particle the first gap ends at its actual first touch,
including that incoming endpoint. No positivity of the real event time is assumed. -/
theorem mem_definition73PhysicalCollisionWordGapTimeCell_zero_iff
    (particle : Fin N) (positive : 0 < physicalCollisionWordTouchCount word particle)
    (time : ℝ≥0) :
    time ∈ definition73EdgeTimeCell
        (fun atom => eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom))
        (physicalCollisionWordGapEdge word particle ⟨0, Nat.zero_lt_succ _⟩) ↔
      (time : ℝ) ≤ eventTime
        (physicalCollisionWordTouchEvent word particle ⟨0, positive⟩) := by
  rw [mem_definition73PhysicalCollisionWordGapTimeCell_iff]
  constructor
  · intro cell
    exact cell.2 ⟨0, positive⟩ rfl
  · intro upper
    constructor
    · intro index impossible
      dsimp only at impossible
      omega
    · intro index rank
      have same : index = (⟨0, positive⟩ : Fin (physicalCollisionWordTouchCount word particle)) :=
        Fin.ext rank
      simpa only [same] using upper

/-- On a touched particle the final gap begins STRICTLY after its actual
last touch; there is no artificial query or horizon upper endpoint. -/
theorem mem_definition73PhysicalCollisionWordGapTimeCell_last_iff
    (particle : Fin N) (positive : 0 < physicalCollisionWordTouchCount word particle)
    (time : ℝ≥0) :
    time ∈ definition73EdgeTimeCell
        (fun atom => eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom))
        (physicalCollisionWordGapEdge word particle
          ⟨physicalCollisionWordTouchCount word particle, Nat.lt_succ_self _⟩) ↔
      eventTime (physicalCollisionWordTouchEvent word particle
        ⟨physicalCollisionWordTouchCount word particle - 1, by omega⟩) < (time : ℝ) := by
  rw [mem_definition73PhysicalCollisionWordGapTimeCell_iff]
  constructor
  · intro cell
    exact cell.1 ⟨physicalCollisionWordTouchCount word particle - 1, by omega⟩ (by
      dsimp only
      omega)
  · intro lower
    constructor
    · intro index rank
      have same : index = (⟨physicalCollisionWordTouchCount word particle - 1, by omega⟩ :
          Fin (physicalCollisionWordTouchCount word particle)) := Fin.ext (by
        dsimp only at rank ⊢
        omega)
      simpa only [same] using lower
    · intro index rank
      have bound := index.isLt
      dsimp only at rank
      omega

/-- Every actual gap on an untouched physical particle has the entire
nonnegative time carrier; no zero or final event is invented. -/
theorem definition73PhysicalCollisionWordGapTimeCell_eq_univ_of_noTouches
    (particle : Fin N) (noTouches : physicalCollisionWordTouchCount word particle = 0)
    (gap : Fin (physicalCollisionWordTouchCount word particle + 1)) :
    definition73EdgeTimeCell
        (fun atom => eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom))
        (physicalCollisionWordGapEdge word particle gap) = Set.univ := by
  ext time
  rw [mem_definition73PhysicalCollisionWordGapTimeCell_iff]
  constructor
  · intro _
    exact Set.mem_univ time
  · intro _
    constructor <;> intro index _rank <;> have bound := index.isLt <;> omega

end

end Boltzmann.Molecule
