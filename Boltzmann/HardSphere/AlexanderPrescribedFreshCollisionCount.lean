module

public import Boltzmann.HardSphere.AlexanderClosedIncomingEventEquiv
public import Boltzmann.HardSphere.AlexanderPrescribedReductionCollisionCount

/-!
# Appending one fresh atom to a genuinely represented collision prefix

A supplied prescribed reduction represents the closed prefix through `R`.
An actual collision-free open interval `(R,T)` identifies this prefix with
the collisions strictly before `T`. Their existing retained-atom embedding
therefore preserves all earlier event identities and times.

Sending a possible collision exactly at `T` to one fresh ambient atom gives
an injective map from the full closed-`T` event carrier into the literal
inserted atom subset. Freshness proves injectivity before any cardinality
is taken. A collision at `R`, including time zero, is retained; no absence
of collisions at either endpoint is assumed.

This is an event-carrier and count kernel. It does not construct a new
topological reduction, select a governing atom, or assert any transition
law for an oracle-selected history view. All old reduction and induced
submolecule hypotheses remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.HardSphere

/-- An actual open event-free gap identifies the earlier closed collision
window with the later strictly incoming one, retaining both endpoint
conventions exactly. -/
theorem CollisionFreeInterval.alexander_closedIncoming_exactLaw
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {R T : ℝ≥0}
    (gap : CollisionFreeInterval ε γ R T) :
    ∀ t : ℝ≥0, CollisionAt ε γ t → (t < T ↔ t ≤ R) := by
  intro t collision
  constructor
  · intro before
    by_contra outside
    exact Set.disjoint_left.mp gap.2 ⟨lt_of_not_ge outside, before⟩ collision
  · exact fun within => within.trans_lt gap.1

end Boltzmann.HardSphere

namespace Boltzmann.Molecule.PrescribedTopologicalReduction

open Boltzmann.HardSphere Set

variable {d N : ℕ} {ambient target : MoleculeData}
  {ε : ℝ} {γ : RawTrajectory d N} {τ R T : ℝ≥0}
  {completed : AtomSubmolecule ambient}

/-- All actual collisions strictly before `T` map into the old retained
atom subset via the genuine closed-`R` event equivalence. -/
def freshIncomingRetainedAtomEmbedding
    (reduction : PrescribedTopologicalReduction target ε γ τ R)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (gap : CollisionFreeInterval ε γ R T) :
    AlexanderIncomingCollisionTime ε γ T ↪ RetainedSubmoleculeAtom ambient completed :=
  (alexanderClosedIncomingEventEquiv gap.alexander_closedIncoming_exactLaw).symm.toEmbedding.trans
    (reduction.closedCollisionRetainedAtomEmbedding realization)

/-- The earlier-event map preserves the actual old reduction event time. -/
theorem freshIncomingRetainedAtomEmbedding_time
    (reduction : PrescribedTopologicalReduction target ε γ τ R)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (gap : CollisionFreeInterval ε γ R T)
    (event : AlexanderIncomingCollisionTime ε γ T) :
    reduction.events.eventTime
      (realization.atomEquiv
        (reduction.freshIncomingRetainedAtomEmbedding realization gap event)) = event.1 := by
  change reduction.events.eventTime
    (realization.atomEquiv (reduction.closedCollisionRetainedAtomEmbedding realization
      ((alexanderClosedIncomingEventEquiv gap.alexander_closedIncoming_exactLaw).symm event))) =
    event.1
  rw [reduction.closedCollisionRetainedAtomEmbedding_time]
  exact alexanderClosedIncomingEventEquiv_symm_time gap.alexander_closedIncoming_exactLaw event

/-- The closed-`T` event carrier embeds into the literal retained subset
with one fresh atom inserted. The terminal event, when present, gets that
atom; all strict earlier events retain their previous representatives. -/
def freshClosedCollisionRetainedAtomEmbedding
    (reduction : PrescribedTopologicalReduction target ε γ τ R)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (gap : CollisionFreeInterval ε γ R T)
    (atom : ambient.incidence.Atom) (fresh : atom ∉ completed) :
    CollisionOccurrenceOn ε γ T ↪ RetainedSubmoleculeAtom ambient (insert atom completed) := by
  let incoming := reduction.freshIncomingRetainedAtomEmbedding realization gap
  let assign (event : CollisionOccurrenceOn ε γ T) :
      RetainedSubmoleculeAtom ambient (insert atom completed) :=
    if terminal : event.time = T then ⟨atom, Finset.mem_insert_self _ _⟩
    else
      let previous := incoming
        ⟨event.time, event.collisionAt, lt_of_le_of_ne event.time_mem_window.2 terminal⟩
      ⟨previous.1, Finset.mem_insert_of_mem previous.2⟩
  refine ⟨assign, ?_⟩
  intro first second same
  have values : (assign first).1 = (assign second).1 := congrArg Subtype.val same
  by_cases firstTerminal : first.time = T
  · by_cases secondTerminal : second.time = T
    · exact Subtype.ext (firstTerminal.trans secondTerminal.symm)
    · simp only [assign, dite_eq_left firstTerminal, dite_eq_right secondTerminal] at values
      apply False.elim
      apply fresh
      rw [values]
      exact (incoming
        ⟨second.time, second.collisionAt,
          lt_of_le_of_ne second.time_mem_window.2 secondTerminal⟩).2
  · by_cases secondTerminal : second.time = T
    · simp only [assign, dite_eq_right firstTerminal, dite_eq_left secondTerminal] at values
      apply False.elim
      apply fresh
      rw [← values]
      exact (incoming
        ⟨first.time, first.collisionAt,
          lt_of_le_of_ne first.time_mem_window.2 firstTerminal⟩).2
    · simp only [assign, dite_eq_right firstTerminal, dite_eq_right secondTerminal] at values
      apply Subtype.ext
      exact congrArg (fun event : AlexanderIncomingCollisionTime ε γ T => event.1)
        (incoming.injective (Subtype.ext values))

/-- A genuine event at the new closed endpoint is assigned exactly the
fresh atom, not an arbitrary representative of the enlarged finite set. -/
theorem freshClosedCollisionRetainedAtomEmbedding_terminal
    (reduction : PrescribedTopologicalReduction target ε γ τ R)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (gap : CollisionFreeInterval ε γ R T)
    (atom : ambient.incidence.Atom) (fresh : atom ∉ completed)
    (event : CollisionOccurrenceOn ε γ T) (terminal : event.time = T) :
    (reduction.freshClosedCollisionRetainedAtomEmbedding realization gap atom fresh event).1 =
      atom := by
  simp only [freshClosedCollisionRetainedAtomEmbedding, Function.Embedding.coeFn_mk,
    dite_eq_left terminal]

/-- Each old closed-prefix event keeps its literal retained ambient atom
after enlarging the observation window and inserting the fresh atom. -/
theorem freshClosedCollisionRetainedAtomEmbedding_earlier
    (reduction : PrescribedTopologicalReduction target ε γ τ R)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (gap : CollisionFreeInterval ε γ R T)
    (atom : ambient.incidence.Atom) (fresh : atom ∉ completed)
    (event : CollisionOccurrenceOn ε γ R) :
    (reduction.freshClosedCollisionRetainedAtomEmbedding realization gap atom fresh
      ⟨event.time, ⟨zero_le, event.time_mem_window.2.trans gap.1.le⟩, event.collisionAt⟩).1 =
      (reduction.closedCollisionRetainedAtomEmbedding realization event).1 := by
  have earlier : event.1 ≠ T := (event.time_mem_window.2.trans_lt gap.1).ne
  simp only [freshClosedCollisionRetainedAtomEmbedding, Function.Embedding.coeFn_mk,
    CollisionOccurrenceOn.time, dite_eq_right earlier]
  rfl

private def freshClosedCollisionTimeSetEquiv (ε : ℝ)
    (γ : RawTrajectory d N) (T : ℝ≥0) :
    CollisionOccurrenceOn ε γ T ≃ ↥(collisionTimes ε γ ∩ Iic T) where
  toFun event := ⟨event.1, event.2.2, event.2.1.2⟩
  invFun time := ⟨time.1, ⟨zero_le, time.2.2⟩, time.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness and the source atom bound follow from the actual injective
event map and freshness, with no separately assumed history-count bound. -/
theorem freshClosedCollisionCount_bounds
    (reduction : PrescribedTopologicalReduction target ε γ τ R)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (gap : CollisionFreeInterval ε γ R T)
    (atom : ambient.incidence.Atom) (fresh : atom ∉ completed) :
    (collisionTimes ε γ ∩ Iic T).Finite ∧
      (collisionTimes ε γ ∩ Iic T).ncard ≤ completed.card + 1 ∧
      completed.card + 1 ≤ ambient.incidence.atomNumber := by
  let embedding := reduction.freshClosedCollisionRetainedAtomEmbedding realization gap atom fresh
  letI : Fintype (CollisionOccurrenceOn ε γ T) :=
    Fintype.ofInjective embedding embedding.injective
  letI : Fintype ↥(collisionTimes ε γ ∩ Iic T) :=
    Fintype.ofEquiv _ (freshClosedCollisionTimeSetEquiv ε γ T)
  refine ⟨Set.toFinite _, ?_, ?_⟩
  · calc
      (collisionTimes ε γ ∩ Iic T).ncard = Nat.card (CollisionOccurrenceOn ε γ T) :=
        (Nat.card_congr (freshClosedCollisionTimeSetEquiv ε γ T)).symm
      _ ≤ Nat.card (RetainedSubmoleculeAtom ambient (insert atom completed)) :=
        Nat.card_le_card_of_injective embedding embedding.injective
      _ = (insert atom completed).card := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_coe (insert atom completed)
      _ = completed.card + 1 := Finset.card_insert_of_notMem fresh
  · have subset := Finset.card_le_card (Finset.subset_univ (insert atom completed))
    simpa only [Finset.card_insert_of_notMem fresh,
      RawIncidence.atomNumber, RawIncidence.atomFinset] using subset

end Boltzmann.Molecule.PrescribedTopologicalReduction
