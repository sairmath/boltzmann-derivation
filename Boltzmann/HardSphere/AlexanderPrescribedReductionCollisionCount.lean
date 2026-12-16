module

public import Boltzmann.Molecule.Governing
public import Boltzmann.HardSphere.AlexanderIncomingCollisionGraph
public import Mathlib.Data.Set.Card

/-!
# Collision counts for a genuinely realized prescribed reduction

The preliminary lemma in `latex/Alexander.tex` bounds the number of prescribed
collisions by the number of atoms of the fixed molecule. This module proves
the carrier-count step when an existing prescribed topological reduction is
genuinely realized by a literal retained atom subset of that molecule.

An actual collision in the closed window `[0,T]` first maps through the
reduction's event equivalence and then through the atom realization. This
gives an embedding into retained ambient atoms; for a C-only target it is an
equivalence. Finiteness and counts follow from these maps, not conversely.
The event carrier identifies the two orientations of one physical collision
as in `CollisionOccurrenceOn`, and the maps preserve its actual time.

The strict incoming window `[0,T)` is treated separately and needs no
terminal-collision-freedom assumption. All dimension, positive-diameter,
layer, and trajectory hypotheses of `PrescribedTopologicalReduction` remain
in the certificate. This is not a construction of such a reduction for an
arbitrary prescribed governing history and does not use a reduction oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.PrescribedTopologicalReduction

open Boltzmann.HardSphere Set
open scoped NNReal

variable {d N : ℕ} {ambient target : MoleculeData}
  {ε : ℝ} {γ : RawTrajectory d N} {τ T : ℝ≥0}
  {completed : AtomSubmolecule ambient}

/-- Every actual closed-window collision has its own literal retained
ambient atom, through the two genuine source correspondences. -/
def closedCollisionRetainedAtomEmbedding
    (reduction : PrescribedTopologicalReduction target ε γ τ T)
    (realization : AtomSubmoleculeRealization ambient target completed) :
    CollisionOccurrenceOn ε γ T ↪ RetainedSubmoleculeAtom ambient completed where
  toFun event := realization.atomEquiv.symm
    (reduction.events.collisionEquiv.symm event).1
  inj' first second same := by
    apply reduction.events.collisionEquiv.symm.injective
    apply Subtype.ext
    exact realization.atomEquiv.symm.injective same

/-- The retained atom is the representative of this particular collision
time, not merely one of equally many atoms. -/
theorem closedCollisionRetainedAtomEmbedding_time
    (reduction : PrescribedTopologicalReduction target ε γ τ T)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (event : CollisionOccurrenceOn ε γ T) :
    reduction.events.eventTime
      (realization.atomEquiv
        (reduction.closedCollisionRetainedAtomEmbedding realization event)) = event.time := by
  change reduction.events.eventTime
    (realization.atomEquiv (realization.atomEquiv.symm
      (reduction.events.collisionEquiv.symm event).1)) = event.time
  rw [Equiv.apply_symm_apply, reduction.events.collision_time, Equiv.apply_symm_apply]

/-- Finiteness is derived from the actual atom/event equivalence. -/
@[reducible]
def closedCollisionFintype
    (reduction : PrescribedTopologicalReduction target ε γ τ T) :
    Fintype (CollisionOccurrenceOn ε γ T) :=
  Fintype.ofEquiv target.incidence.CollisionAtom reduction.events.collisionEquiv

private def closedCollisionTimeSetEquiv (ε : ℝ)
    (γ : RawTrajectory d N) (T : ℝ≥0) :
    CollisionOccurrenceOn ε γ T ≃ ↥(collisionTimes ε γ ∩ Iic T) where
  toFun event := ⟨event.1, event.2.2, event.2.1.2⟩
  invFun time := ⟨time.1, ⟨zero_le, time.2.2⟩, time.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Closed-window collision times are finite without assuming any regular
trajectory or collision-count bound. -/
theorem closedCollisionTimes_finite
    (reduction : PrescribedTopologicalReduction target ε γ τ T) :
    (collisionTimes ε γ ∩ Iic T).Finite := by
  letI := reduction.closedCollisionFintype
  letI : Fintype ↥(collisionTimes ε γ ∩ Iic T) :=
    Fintype.ofEquiv _ (closedCollisionTimeSetEquiv ε γ T)
  exact Set.toFinite _

/-- The exact closed collision carrier is finite and its count is bounded
first by the literal retained subset and then by all ambient atoms. -/
theorem closedCollisionCount_bounds
    (reduction : PrescribedTopologicalReduction target ε γ τ T)
    (realization : AtomSubmoleculeRealization ambient target completed) :
    (collisionTimes ε γ ∩ Iic T).Finite ∧
      (collisionTimes ε γ ∩ Iic T).ncard ≤ completed.card ∧
      completed.card ≤ ambient.incidence.atomNumber := by
  refine ⟨reduction.closedCollisionTimes_finite, ?_, ?_⟩
  · calc
      (collisionTimes ε γ ∩ Iic T).ncard = Nat.card (CollisionOccurrenceOn ε γ T) :=
        (Nat.card_congr (closedCollisionTimeSetEquiv ε γ T)).symm
      _ ≤ Nat.card (RetainedSubmoleculeAtom ambient completed) :=
        Nat.card_le_card_of_injective _
          (reduction.closedCollisionRetainedAtomEmbedding realization).injective
      _ = completed.card := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_coe completed
  · simpa only [RawIncidence.atomNumber, RawIncidence.atomFinset] using
      Finset.card_le_card (Finset.subset_univ completed)

/-- For a C-only realized target, every retained atom represents an actual
collision, giving a genuine equivalence before any count is taken. -/
def closedCollisionRetainedAtomEquiv
    (reduction : PrescribedTopologicalReduction target ε γ τ T)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (isC : target.IsCMolecule) :
    CollisionOccurrenceOn ε γ T ≃ RetainedSubmoleculeAtom ambient completed :=
  reduction.events.collisionEquiv.symm |>.trans
    ({ toFun := Subtype.val
       invFun := fun atom => ⟨atom, isC atom⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      target.incidence.CollisionAtom ≃ target.incidence.Atom) |>.trans
    realization.atomEquiv.symm

/-- In the C-only case the closed count equals the literal retained count. -/
theorem closedCollisionCount_eq_completed
    (reduction : PrescribedTopologicalReduction target ε γ τ T)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (isC : target.IsCMolecule) :
    (collisionTimes ε γ ∩ Iic T).ncard = completed.card := by
  calc
    (collisionTimes ε γ ∩ Iic T).ncard = Nat.card (CollisionOccurrenceOn ε γ T) :=
      (Nat.card_congr (closedCollisionTimeSetEquiv ε γ T)).symm
    _ = Nat.card (RetainedSubmoleculeAtom ambient completed) :=
      Nat.card_congr (reduction.closedCollisionRetainedAtomEquiv realization isC)
    _ = completed.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe completed

/-- Restricting to strict incoming events preserves actual event identities;
it does not discard a possible terminal event from the closed theorem. -/
def incomingCollisionRetainedAtomEmbedding
    (reduction : PrescribedTopologicalReduction target ε γ τ T)
    (realization : AtomSubmoleculeRealization ambient target completed) :
    AlexanderIncomingCollisionTime ε γ T ↪ RetainedSubmoleculeAtom ambient completed :=
  ({ toFun := fun event => ⟨event.1, ⟨zero_le, event.2.2.le⟩, event.2.1⟩
     inj' := fun _ _ same => Subtype.ext
       (congrArg (fun event : CollisionOccurrenceOn ε γ T => event.1) same) } :
    AlexanderIncomingCollisionTime ε γ T ↪ CollisionOccurrenceOn ε γ T).trans
    (reduction.closedCollisionRetainedAtomEmbedding realization)

/-- Incoming collisions strictly before `T` are finite and bounded by the
same retained atom subset, even if there is a collision exactly at `T`. -/
theorem incomingCollisionCount_bounds
    (reduction : PrescribedTopologicalReduction target ε γ τ T)
    (realization : AtomSubmoleculeRealization ambient target completed) :
    (collisionTimes ε γ ∩ Iio T).Finite ∧
      (collisionTimes ε γ ∩ Iio T).ncard ≤ completed.card := by
  have inclusion : collisionTimes ε γ ∩ Iio T ⊆ collisionTimes ε γ ∩ Iic T :=
    fun time within => ⟨within.1, (show time < T from within.2).le⟩
  have bounds := reduction.closedCollisionCount_bounds realization
  exact ⟨bounds.1.subset inclusion,
    (Set.ncard_le_ncard inclusion bounds.1).trans bounds.2.1⟩

end Boltzmann.Molecule.PrescribedTopologicalReduction
