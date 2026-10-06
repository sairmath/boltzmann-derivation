module

public import Boltzmann.HardSphere.StrictHistoryCollisionEventGraph
public import Boltzmann.HardSphere.RegularTrajectoryStrictPastCollisionEnumeration
public import Mathlib.Data.List.OfFn

/-!
# The chronological identities of actual strictly-past collision events

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, 3.15--3.17
and 4.3, printed pages 27--30 and 35. The incoming query value excludes
the query-time collision from the strictly-past sequence; an actual
zero-time collision is retained whenever the query is positive.

The existing sorted ACTUAL collision times give an equivalence with the
literal strict subtype of closed occurrences. At each index, a genuine
ordered collision witness supplies the physical pair. The corresponding
list and graph retain the index even if another event has the same pair.
The graph isomorphism fixes every physical particle and uses that same
event equivalence, not an equal-cardinality replacement.

This is an event representation, not a collision-word realization, a
governing-rule test, a measurable choice of event codes or an AE assertion.
No exclusion of the terminal collision or extra pair alignment is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

/-- The literal list-position multigraph of ordered physical pairs.
Repeated pairs remain different edges because edges are list indices. -/
def orderedPhysicalCollisionWordGraph {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2}) :
    FiniteUndirectedMultigraph (Fin N) (Fin word.length) where
  endpoints index := Sym2.mk (word.get index).1.1 (word.get index).1.2

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule Boltzmann.Combinatorics

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma query)

/-- The sorted actual times enumerate precisely the original strict
occurrences, including their original closed-window membership proofs. -/
def strictPastCollisionOccurrenceEquiv :
    Fin regular.strictPastCollisionCount ≃
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} := by
  refine Equiv.ofBijective (fun index =>
    (⟨⟨regular.strictPastCollisionTime index,
      ⟨zero_le, (regular.strictPastCollisionTime_spec index).2.le⟩,
      (regular.strictPastCollisionTime_spec index).1⟩,
      (regular.strictPastCollisionTime_spec index).2⟩ :
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query})) ?_
  constructor
  · intro first second equal
    apply regular.strictPastCollisionTime.injective
    exact congrArg (fun event :
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} =>
        event.1.time) equal
  · intro event
    obtain ⟨index, timeEq⟩ := regular.exists_strictPastCollisionTime_iff.mpr
      ⟨event.1.collisionAt, event.2⟩
    refine ⟨index, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact timeEq

/-- The forward event carries exactly the existing sorted collision time. -/
theorem strictPastCollisionOccurrenceEquiv_time
    (index : Fin regular.strictPastCollisionCount) :
    (regular.strictPastCollisionOccurrenceEquiv index).1.time =
      regular.strictPastCollisionTime index := rfl

/-- The inverse index recovers the literal time of the supplied occurrence. -/
theorem strictPastCollisionOccurrenceEquiv_symm_time
    (event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}) :
    regular.strictPastCollisionTime
        (regular.strictPastCollisionOccurrenceEquiv.symm event) = event.1.time := by
  exact congrArg (fun occurrence :
    {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} =>
      occurrence.1.time) (regular.strictPastCollisionOccurrenceEquiv.apply_symm_apply event)

/-- The finite instance is derived from the actual sorted-event equivalence. -/
@[reducible] def strictPastCollisionOccurrenceFintype :
    Fintype {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} :=
  Fintype.ofEquiv (Fin regular.strictPastCollisionCount)
    regular.strictPastCollisionOccurrenceEquiv

/-- A specified orientation of the genuine collision at one sorted time.
The graph below forgets only orientation, never the event index. -/
def strictPastCollisionOrderedPair (index : Fin regular.strictPastCollisionCount) :
    {pair : Fin N × Fin N // pair.1 ≠ pair.2} :=
  ⟨(Classical.choose (regular.strictPastCollisionTime_spec index).1,
    Classical.choose (Classical.choose_spec (regular.strictPastCollisionTime_spec index).1)),
    (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (regular.strictPastCollisionTime_spec index).1))).discontinuities.distinct⟩

/-- The selected ordered pair is an actual collision pair, with its own
genuine normal and the SAME original sorted event time. -/
theorem strictPastCollisionOrderedPair_collision
    (index : Fin regular.strictPastCollisionCount) :
    ∃ normal : Velocity d,
      CollisionAtPair epsilon gamma (regular.strictPastCollisionTime index)
        (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2 normal := by
  exact ⟨Classical.choose (Classical.choose_spec
    (Classical.choose_spec (regular.strictPastCollisionTime_spec index).1)),
    Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (regular.strictPastCollisionTime_spec index).1))⟩

/-- Actual collision-pair rigidity identifies the original event endpoint
pair with the chosen ordered pair, without an alignment premise. -/
theorem strictPastCollisionOrderedPair_particlePair
    (index : Fin regular.strictPastCollisionCount) :
    (regular.strictPastCollisionOccurrenceEquiv index).1.particlePair =
      Sym2.mk (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2 := by
  obtain ⟨normal, collision⟩ := regular.strictPastCollisionOrderedPair_collision index
  exact (regular.strictPastCollisionOccurrenceEquiv index).1.particlePair_eq_of_collisionAtPair
    collision

/-- The literal chronological physical-pair list, without duplicate removal. -/
def strictPastCollisionOrderedPairs :
    List {pair : Fin N × Fin N // pair.1 ≠ pair.2} :=
  List.ofFn regular.strictPastCollisionOrderedPair

/-- There is one list entry per actual strict-past collision, exactly. -/
theorem strictPastCollisionOrderedPairs_length :
    regular.strictPastCollisionOrderedPairs.length = regular.strictPastCollisionCount := by
  exact List.length_ofFn

/-- Every list position reads the SAME actual sorted-event pair. -/
theorem strictPastCollisionOrderedPairs_get
    (index : Fin regular.strictPastCollisionOrderedPairs.length) :
    regular.strictPastCollisionOrderedPairs.get index =
      regular.strictPastCollisionOrderedPair
        (Fin.cast regular.strictPastCollisionOrderedPairs_length index) := by
  exact List.get_ofFn regular.strictPastCollisionOrderedPair index

/-- The physical list graph is exactly the actual strictly-past event
graph. The edge map retains the literal sorted position, including repeated
particle pairs, and the vertex map is the identity. -/
def strictPastCollisionEventGraphIso :
    @FiniteUndirectedMultigraphIso
      (Fin N) {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}
      (Fin N) (Fin regular.strictPastCollisionOrderedPairs.length)
      (inferInstance) regular.strictPastCollisionOccurrenceFintype
      (inferInstance) (inferInstance)
      (@strictCollisionEventGraph d N epsilon gamma query
        regular.strictPastCollisionOccurrenceFintype)
      (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs) := by
  letI := regular.strictPastCollisionOccurrenceFintype
  refine {
    vertexEquiv := Equiv.refl (Fin N)
    edgeEquiv := regular.strictPastCollisionOccurrenceEquiv.symm.trans
      (finCongr regular.strictPastCollisionOrderedPairs_length.symm)
    endpoints_map := ?_ }
  intro event
  change Sym2.mk
      (regular.strictPastCollisionOrderedPairs.get
        (Fin.cast regular.strictPastCollisionOrderedPairs_length.symm
          (regular.strictPastCollisionOccurrenceEquiv.symm event))).1.1
      (regular.strictPastCollisionOrderedPairs.get
        (Fin.cast regular.strictPastCollisionOrderedPairs_length.symm
          (regular.strictPastCollisionOccurrenceEquiv.symm event))).1.2 =
    Sym2.map (Equiv.refl (Fin N)) event.1.particlePair
  rw [regular.strictPastCollisionOrderedPairs_get]
  simp only [Fin.cast_cast, Fin.cast_refl]
  have pairEq := regular.strictPastCollisionOrderedPair_particlePair
    (regular.strictPastCollisionOccurrenceEquiv.symm event)
  rw [regular.strictPastCollisionOccurrenceEquiv.apply_symm_apply] at pairEq
  exact pairEq.symm.trans (congrFun Sym2.map_id event.1.particlePair).symm

/-- Every original physical particle is fixed by the actual graph map. -/
theorem strictPastCollisionEventGraphIso_vertexEquiv :
    letI := regular.strictPastCollisionOccurrenceFintype
    regular.strictPastCollisionEventGraphIso.vertexEquiv = Equiv.refl (Fin N) := by
  letI := regular.strictPastCollisionOccurrenceFintype
  rfl

/-- The graph's edge identity is the original event's sorted index,
transported only along the proved literal list-length equality. -/
theorem strictPastCollisionEventGraphIso_edgeEquiv :
    letI := regular.strictPastCollisionOccurrenceFintype
    regular.strictPastCollisionEventGraphIso.edgeEquiv =
      regular.strictPastCollisionOccurrenceEquiv.symm.trans
        (finCongr regular.strictPastCollisionOrderedPairs_length.symm) := by
  letI := regular.strictPastCollisionOccurrenceFintype
  rfl

end Boltzmann.HardSphere.RegularTrajectoryOn

end
