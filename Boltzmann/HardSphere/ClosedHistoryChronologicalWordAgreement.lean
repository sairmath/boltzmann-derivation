module

public import Boltzmann.HardSphere.RegularStrictCollisionEventEnumeration

/-!
# Exact chronological event indices of equal closed histories

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, including Footnote 6, printed pages 27--30.
Equal actual closed histories determine all strictly earlier collisions,
including a zero-time event when the endpoint is positive. They therefore
have the SAME finite strict time set, the SAME count, and the SAME sorted
time at the corresponding literal chronological index.

The only index transport is Fin.cast along the proved equality of counts.
The intrinsic unordered pair at that index is also the same, by actual
collision locality and exactly-two-particle rigidity. No ordered-witness
orientation is identified, and no equal-cardinality arbitrary matching,
extra event alignment, governing certificate or oracle is supplied.

Both histories retain their actual regularity proofs. An original
query-time collision is allowed but is not part of this strict word.
This does not identify terminal outgoing germs or closed event graphs,
construct a reduction, select measurable codes, or prove a source converse.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.TrajectoryPrefixEquivalent

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
  {query : ℝ≥0}
variable (history : TrajectoryPrefixEquivalent query gamma delta)
variable (source : RegularTrajectoryOn epsilon gamma query)
  (target : RegularTrajectoryOn epsilon delta query)

include history

/-- Equal closed histories have the SAME actual strict collision-time
finset, even when their outgoing behavior at the endpoint differs. -/
theorem strictPastCollisionTimeFinset_eq :
    source.strictPastCollisionTimeFinset = target.strictPastCollisionTimeFinset := by
  ext time
  rw [source.mem_strictPastCollisionTimeFinset,
    target.mem_strictPastCollisionTimeFinset]
  constructor
  · rintro ⟨⟨first, second, normal, collision⟩, before⟩
    exact ⟨⟨first, second, normal,
      (history.collisionAtPair_iff_of_lt before epsilon first second normal).mp collision⟩,
      before⟩
  · rintro ⟨⟨first, second, normal, collision⟩, before⟩
    exact ⟨⟨first, second, normal,
      (history.collisionAtPair_iff_of_lt before epsilon first second normal).mpr collision⟩,
      before⟩

/-- Equality of the strict counts is derived from the SAME actual time
finsets; it is not an independent alignment hypothesis. -/
theorem strictPastCollisionCount_eq :
    source.strictPastCollisionCount = target.strictPastCollisionCount :=
  congrArg Finset.card (history.strictPastCollisionTimeFinset_eq source target)

/-- Sorted actual times agree at the SAME chronological position. The
index is transported only through the proved count equality. -/
theorem strictPastCollisionTime_eq
    (index : Fin source.strictPastCollisionCount) :
    source.strictPastCollisionTime index =
      target.strictPastCollisionTime
        (Fin.cast (history.strictPastCollisionCount_eq source target) index) := by
  have unique :
      (fun position : Fin source.strictPastCollisionCount =>
        target.strictPastCollisionTime
          (Fin.cast (history.strictPastCollisionCount_eq source target) position)) =
        source.strictPastCollisionTime := by
    apply Finset.orderEmbOfFin_unique rfl
    · intro position
      rw [history.strictPastCollisionTimeFinset_eq source target]
      exact target.strictPastCollisionTimeFinset.orderEmbOfFin_mem rfl _
    · exact target.strictMono_strictPastCollisionTime.comp
        (Fin.cast_strictMono (history.strictPastCollisionCount_eq source target))
  exact (congrFun unique index).symm

/-- Actual canonical ordered witnesses give the SAME unordered physical
pair at the SAME chronological index. Their orientation may differ. -/
theorem strictPastCollisionOrderedPair_sym2_eq
    (index : Fin source.strictPastCollisionCount) :
    Sym2.mk (source.strictPastCollisionOrderedPair index).1.1
        (source.strictPastCollisionOrderedPair index).1.2 =
      Sym2.mk
        (target.strictPastCollisionOrderedPair
          (Fin.cast (history.strictPastCollisionCount_eq source target) index)).1.1
        (target.strictPastCollisionOrderedPair
          (Fin.cast (history.strictPastCollisionCount_eq source target) index)).1.2 := by
  obtain ⟨sourceNormal, sourceCollision⟩ :=
    source.strictPastCollisionOrderedPair_collision index
  obtain ⟨targetNormal, targetCollision⟩ :=
    target.strictPastCollisionOrderedPair_collision
      (Fin.cast (history.strictPastCollisionCount_eq source target) index)
  have moved :=
    (history.collisionAtPair_iff_of_lt (source.strictPastCollisionTime_spec index).2
      epsilon _ _ sourceNormal).mp sourceCollision
  rw [history.strictPastCollisionTime_eq source target index] at moved
  exact Sym2.eq_iff.mpr (moved.eq_or_swap targetCollision)

end

end Boltzmann.HardSphere.TrajectoryPrefixEquivalent
