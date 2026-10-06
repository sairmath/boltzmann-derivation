module

public import Boltzmann.HardSphere.StrictHistoryCollisionEventGraph
public import Boltzmann.Combinatorics.FiniteMultigraphInsertEdge

/-!
# The exact terminal edge between closed and strictly-past event graphs

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
including Footnote 6, and Definition 4.3, printed pages 27--30 and 35.
The original event carrier is CLOSED. Its strictly-past subtype omits a
terminal collision, even though the physical path value there is incoming.

If there is no terminal collision, the closed carrier is literally
equivalent to its strict subtype. If an actual terminal collision is given,
the closed carrier is equivalent to `Option` of that SAME strict subtype:
the terminal occurrence goes to `none`, and each original strict occurrence
goes to `some` of itself. The corresponding graph comparison inserts the
actual terminal pair and fixes every original physical particle vertex.

These are pointwise event-carrier facts, including terminal time zero.
No admissibility, oracle, reduction, positive-time, dimension, diameter,
AE exclusion or selected-map measurability hypothesis is used. In particular
no fixed-query null set is evaluated at an input-dependent collision time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {terminal : ℝ≥0}

/-- Without a terminal collision, retain every original closed occurrence
as the SAME occurrence in the actual strict subtype. -/
def closedCollisionOccurrenceEquivStrict_of_not_terminalCollision
    (noTerminal : ¬ CollisionAt epsilon gamma terminal) :
    CollisionOccurrenceOn epsilon gamma terminal ≃
      {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal} where
  toFun event := ⟨event, by
    rcases lt_or_eq_of_le event.time_mem_window.2 with before | atTerminal
    · exact before
    · exact (noTerminal (atTerminal ▸ event.collisionAt)).elim⟩
  invFun event := event.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- The forward map changes neither the occurrence nor its literal time. -/
theorem closedCollisionOccurrenceEquivStrict_of_not_terminalCollision_apply_val
    (noTerminal : ¬ CollisionAt epsilon gamma terminal)
    (event : CollisionOccurrenceOn epsilon gamma terminal) :
    (closedCollisionOccurrenceEquivStrict_of_not_terminalCollision noTerminal event).1 =
      event := rfl

/-- The inverse simply forgets the strictness proof, not the original event. -/
theorem closedCollisionOccurrenceEquivStrict_of_not_terminalCollision_symm_apply
    (noTerminal : ¬ CollisionAt epsilon gamma terminal)
    (event : {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal}) :
    (closedCollisionOccurrenceEquivStrict_of_not_terminalCollision noTerminal).symm event =
      event.1 := rfl

/-- A genuine terminal collision supplies the single new `none` edge.
All strictly earlier original occurrences are retained under `some`. -/
def closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision
    (collision : CollisionAt epsilon gamma terminal) :
    CollisionOccurrenceOn epsilon gamma terminal ≃
      Option {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal} where
  toFun event :=
    if before : event.time < terminal then some ⟨event, before⟩ else none
  invFun
    | none => ⟨terminal, ⟨zero_le, le_rfl⟩, collision⟩
    | some event => event.1
  left_inv event := by
    by_cases before : event.time < terminal
    · simp only [dite_eq_left before]
    · simp only [dite_eq_right before]
      apply Subtype.ext
      exact (le_antisymm event.time_mem_window.2 (le_of_not_gt before)).symm
  right_inv event := by
    cases event with
    | none => simp only [CollisionOccurrenceOn.time, lt_self_iff_false, dite_false]
    | some event => simp only [dite_eq_left event.2]

/-- Every actual strict occurrence is mapped to `some` of itself. -/
theorem closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision_apply_of_lt
    (collision : CollisionAt epsilon gamma terminal)
    (event : CollisionOccurrenceOn epsilon gamma terminal) (before : event.time < terminal) :
    closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision collision event =
      some ⟨event, before⟩ := by
  simp only [closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision,
    Equiv.coe_fn_mk, dite_eq_left before]

/-- The literal terminal occurrence, regardless of its proof presentation,
is mapped to the one inserted `none` edge. -/
theorem closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision_apply_of_eq
    (collision : CollisionAt epsilon gamma terminal)
    (event : CollisionOccurrenceOn epsilon gamma terminal) (atTerminal : event.time = terminal) :
    closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision collision event = none := by
  have notBefore : ¬ event.time < terminal := by rw [atTerminal]; exact lt_irrefl _
  simp only [closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision,
    Equiv.coe_fn_mk, dite_eq_right notBefore]

/-- The inverse of the inserted edge is the actual terminal occurrence. -/
theorem closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision_symm_none
    (collision : CollisionAt epsilon gamma terminal) :
    (closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision collision).symm none =
      (⟨terminal, ⟨zero_le, le_rfl⟩, collision⟩ :
        CollisionOccurrenceOn epsilon gamma terminal) := rfl

/-- The inverse of each retained edge forgets only its strictness proof. -/
theorem closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision_symm_some
    (collision : CollisionAt epsilon gamma terminal)
    (event : {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal}) :
    (closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision collision).symm
        (some event) = event.1 := rfl

/-- The no-terminal graph comparison fixes physical vertices and retains
the exact original occurrence on every edge. Finite instances are explicit. -/
def closedCollisionEventGraphIsoStrict_of_not_terminalCollision
    (noTerminal : ¬ CollisionAt epsilon gamma terminal)
    (closedFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (strictFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    @FiniteUndirectedMultigraphIso
      (Fin N) (CollisionOccurrenceOn epsilon gamma terminal)
      (Fin N) {event : CollisionOccurrenceOn epsilon gamma terminal // event.time < terminal}
      (inferInstance) closedFintype (inferInstance) strictFintype
      (@closedCollisionEventGraph d N epsilon gamma terminal closedFintype)
      (@strictCollisionEventGraph d N epsilon gamma terminal strictFintype) where
  vertexEquiv := Equiv.refl (Fin N)
  edgeEquiv := closedCollisionOccurrenceEquivStrict_of_not_terminalCollision noTerminal
  endpoints_map event := (congrFun Sym2.map_id event.particlePair).symm

/-- No physical vertex is relabeled in the no-terminal comparison. -/
theorem closedCollisionEventGraphIsoStrict_of_not_terminalCollision_vertexEquiv
    (noTerminal : ¬ CollisionAt epsilon gamma terminal)
    (closedFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (strictFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    (closedCollisionEventGraphIsoStrict_of_not_terminalCollision
      noTerminal closedFintype strictFintype).vertexEquiv = Equiv.refl (Fin N) := rfl

/-- The graph uses precisely the original occurrence-subtype equivalence. -/
theorem closedCollisionEventGraphIsoStrict_of_not_terminalCollision_edgeEquiv
    (noTerminal : ¬ CollisionAt epsilon gamma terminal)
    (closedFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (strictFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    (closedCollisionEventGraphIsoStrict_of_not_terminalCollision
      noTerminal closedFintype strictFintype).edgeEquiv =
        closedCollisionOccurrenceEquivStrict_of_not_terminalCollision noTerminal := rfl

/-- The closed event graph is the SAME strict graph with the ACTUAL terminal
collision edge inserted. Its endpoint identity follows from the genuine
ordered collision witness, not from an assumed graph alignment. -/
def closedCollisionEventGraphIsoInsertStrict_of_terminalCollision
    {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma terminal first second normal)
    (closedFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (strictFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    letI := closedFintype
    letI := strictFintype
    FiniteUndirectedMultigraphIso
      (@closedCollisionEventGraph d N epsilon gamma terminal closedFintype)
      ((@strictCollisionEventGraph d N epsilon gamma terminal strictFintype).insertEdge
        first second) := by
  letI := closedFintype
  letI := strictFintype
  let terminalCollision : CollisionAt epsilon gamma terminal :=
    ⟨first, second, normal, collision⟩
  refine {
    vertexEquiv := Equiv.refl (Fin N)
    edgeEquiv := closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision terminalCollision
    endpoints_map := ?_ }
  intro event
  have fixed : Sym2.map (Equiv.refl (Fin N)) event.particlePair = event.particlePair :=
    congrFun Sym2.map_id event.particlePair
  by_cases before : event.time < terminal
  · rw [closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision_apply_of_lt
      terminalCollision event before]
    exact fixed.symm
  · have atTerminal : event.time = terminal :=
      le_antisymm event.time_mem_window.2 (le_of_not_gt before)
    have actual : CollisionAtPair epsilon gamma event.time first second normal := by
      rw [atTerminal]
      exact collision
    rw [closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision_apply_of_eq
      terminalCollision event atTerminal]
    exact (event.particlePair_eq_of_collisionAtPair actual).symm.trans fixed.symm

/-- The actual terminal insertion comparison fixes every physical vertex. -/
theorem closedCollisionEventGraphIsoInsertStrict_of_terminalCollision_vertexEquiv
    {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma terminal first second normal)
    (closedFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (strictFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    (closedCollisionEventGraphIsoInsertStrict_of_terminalCollision
      collision closedFintype strictFintype).vertexEquiv = Equiv.refl (Fin N) := rfl

/-- The actual graph edge map is the literal terminal/strict decomposition. -/
theorem closedCollisionEventGraphIsoInsertStrict_of_terminalCollision_edgeEquiv
    {first second : Fin N} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma terminal first second normal)
    (closedFintype : Fintype (CollisionOccurrenceOn epsilon gamma terminal))
    (strictFintype : Fintype {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    (closedCollisionEventGraphIsoInsertStrict_of_terminalCollision
      collision closedFintype strictFintype).edgeEquiv =
        closedCollisionOccurrenceEquivOptionStrict_of_terminalCollision
          ⟨first, second, normal, collision⟩ := rfl

end

end Boltzmann.Molecule
