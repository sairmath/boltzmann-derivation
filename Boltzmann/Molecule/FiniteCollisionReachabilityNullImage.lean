module

public import Boltzmann.Molecule.ActualTwoLineCollisionForwardNullImage
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate

/-!
# Finite genuine C-collision reachability preserves outer-null sets

One step is the literal strict incoming C-contact update of two DISTINCT
original lines, with its actual real time, radius and state-dependent
normal. The entire original line configuration is retained. Its relational
image is outer-null for every outer-null input set: only the finite original
line-pair carrier is unioned, while each pair theorem already covers ALL
actual contact times simultaneously.

Finite reachability is stated using `Relation.ReflTransGen` of that exact
step relation. A proved equivalence with natural-number iterates of the
relational-image map supplies the countable union used in the nullity proof.
The zero iterate is the original set, so identity/zero-step reachability is
included rather than discarded. No alternate unbridged word representation,
time selector, or factorization of an exceptional set is introduced.

The conclusion covers arbitrary FINITE sequences, not infinite collision
accumulation. No selected prescribed flow is assumed or proved to have such
a collision-word representation; that is a separate dynamical obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- A genuine strict C-contact of two original distinct lines, with all
other original phases left literally unchanged. The time is not selected. -/
def Definition73ActualCollisionStep {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (phases updated : Definition73LinePhaseConfiguration d M) : Prop :=
  ∃ first second : M.Line, first ≠ second ∧ ∃ t : ℝ,
    t ∈ definition73IncomingTimes
      ((phases first).1 - (phases second).1)
      ((phases first).2 - (phases second).2) ∧
    ‖(phases first).1 - (phases second).1 +
      t • ((phases first).2 - (phases second).2)‖ = epsilon ∧
    updated = Function.update
      (Function.update phases first
        (definition73SerialOutput .C epsilon (t, (phases first, phases second))).1)
      second (definition73SerialOutput .C epsilon (t, (phases first, phases second))).2

/-- The complete one-step relational image, not a chosen collision map. -/
def definition73ActualCollisionImage {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (exceptional : Set (Definition73LinePhaseConfiguration d M)) :
    Set (Definition73LinePhaseConfiguration d M) :=
  {updated | ∃ phases ∈ exceptional, Definition73ActualCollisionStep epsilon phases updated}

/-- The one-step image is outer-null by a finite union over the original
distinct ordered line pairs. Each pair theorem includes every actual time. -/
theorem volume_definition73ActualCollisionImage_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (exceptional : Set (Definition73LinePhaseConfiguration d M))
    (hexceptional : volume exceptional = 0) :
    volume (definition73ActualCollisionImage epsilon exceptional) = 0 := by
  let Pair := {pair : M.Line × M.Line // pair.1 ≠ pair.2}
  let pairImage : Pair → Set (Definition73LinePhaseConfiguration d M) := fun pair =>
    {updated | ∃ phases ∈ exceptional, ∃ t : ℝ,
      t ∈ definition73IncomingTimes
        ((phases pair.1.1).1 - (phases pair.1.2).1)
        ((phases pair.1.1).2 - (phases pair.1.2).2) ∧
      ‖(phases pair.1.1).1 - (phases pair.1.2).1 +
        t • ((phases pair.1.1).2 - (phases pair.1.2).2)‖ = epsilon ∧
      updated = Function.update
        (Function.update phases pair.1.1
          (definition73SerialOutput .C epsilon
            (t, (phases pair.1.1, phases pair.1.2))).1)
        pair.1.2 (definition73SerialOutput .C epsilon
          (t, (phases pair.1.1, phases pair.1.2))).2}
  have pairNull : ∀ pair : Pair, volume (pairImage pair) = 0 := by
    intro pair
    exact volume_definition73ActualTwoLineCollision_forwardImage_eq_zero
      hd he pair.1.1 pair.1.2 pair.2 exceptional hexceptional
  apply measure_mono_null (t := ⋃ pair : Pair, pairImage pair) ?_
    (measure_iUnion_null pairNull)
  rintro updated ⟨phases, hphases, first, second, hne, t, hincoming, hcontact, hupdate⟩
  exact mem_iUnion.mpr
    ⟨⟨(first, second), hne⟩, phases, hphases, t, hincoming, hcontact, hupdate⟩

/-- Exact bridge between finite genuine collision reachability and ordinary
iterates of its relational-image map. Zero steps are precisely membership
in the original input set. No measure hypothesis is used in this bridge. -/
theorem definition73ActualCollision_reflTransGen_iff_iterate
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (exceptional : Set (Definition73LinePhaseConfiguration d M))
    (updated : Definition73LinePhaseConfiguration d M) :
    (∃ phases ∈ exceptional,
      Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) phases updated) ↔
      ∃ n : ℕ, updated ∈ (definition73ActualCollisionImage epsilon)^[n] exceptional := by
  constructor
  · rintro ⟨phases, hphases, path⟩
    induction path with
    | refl => exact ⟨0, hphases⟩
    | tail _ step ih =>
        rcases ih with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨_, hn, step⟩
  · rintro ⟨n, reached⟩
    induction n generalizing updated with
    | zero => exact ⟨updated, reached, Relation.ReflTransGen.refl⟩
    | succ n ih =>
        rw [Function.iterate_succ_apply'] at reached
        rcases reached with ⟨previous, hprevious, step⟩
        rcases ih previous hprevious with ⟨phases, hphases, path⟩
        exact ⟨phases, hphases, path.tail step⟩

/-- Every fixed finite number of genuine C-updates has outer-null image of
an arbitrary outer-null set, including the zero-step original set. -/
theorem volume_definition73ActualCollisionImage_iterate_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (exceptional : Set (Definition73LinePhaseConfiguration d M))
    (hexceptional : volume exceptional = 0) (n : ℕ) :
    volume ((definition73ActualCollisionImage epsilon)^[n] exceptional) = 0 := by
  induction n with
  | zero => exact hexceptional
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact volume_definition73ActualCollisionImage_eq_zero hd he _ ih

/-- The full reflexive-transitive collision reachability image of an
arbitrary outer-null ALL-line set is outer-null. The union is over finite
lengths only, and each length already includes all actual times and pairs. -/
theorem volume_definition73ActualCollision_reflTransGen_image_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (exceptional : Set (Definition73LinePhaseConfiguration d M))
    (hexceptional : volume exceptional = 0) :
    volume {updated : Definition73LinePhaseConfiguration d M |
      ∃ phases ∈ exceptional,
        Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) phases updated} = 0 := by
  have image_eq :
      {updated : Definition73LinePhaseConfiguration d M |
        ∃ phases ∈ exceptional,
          Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) phases updated} =
        ⋃ n : ℕ, (definition73ActualCollisionImage epsilon)^[n] exceptional := by
    ext updated
    rw [mem_iUnion]
    exact definition73ActualCollision_reflTransGen_iff_iterate epsilon exceptional updated
  rw [image_eq]
  exact measure_iUnion_null
    (volume_definition73ActualCollisionImage_iterate_eq_zero hd he exceptional hexceptional)

end

end Boltzmann.Molecule
