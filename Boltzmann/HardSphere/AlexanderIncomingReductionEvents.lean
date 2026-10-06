module

public import Boltzmann.HardSphere.AlexanderIncomingCollisionGraph
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Actual incoming events in a topological reduction

Definition 3.8 represents every collision in a closed horizon. An incoming
history instead retains precisely the collisions strictly before its
observation time. Restricting the genuine atom/event equivalence gives the
exact strict carrier, including time zero when the observation is positive.
No finiteness premise or equality inferred from cardinalities is used.

All collision atoms are retained at the reduction horizon only when an
explicit terminal-collision-freedom hypothesis rules out the closed endpoint.
These are edge-carrier statements, not a line/particle graph isomorphism or
an identification of source recollision numbers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.TopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

/-- The actual atom/event equivalence restricted to a strict incoming window
within the closed reduction horizon. -/
def alexanderIncomingCollisionTimeEquiv {d N : ℕ} {data : MoleculeData}
    {ε : ℝ} {γ : RawTrajectory d N} {τ T : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ)
    (within : T ≤ reductionHorizon data τ) :
    {atom : data.incidence.CollisionAtom // reduction.events.eventTime atom.1 < T} ≃
      AlexanderIncomingCollisionTime ε γ T where
  toFun atom := ⟨(reduction.events.collisionEquiv atom.1).time,
    (reduction.events.collisionEquiv atom.1).collisionAt, by
      rw [← reduction.collision_eventTime]
      exact atom.2⟩
  invFun event := ⟨reduction.events.collisionEquiv.symm
    ⟨event.1, ⟨zero_le, event.2.2.le.trans within⟩, event.2.1⟩, by
      rw [reduction.collision_eventTime, Equiv.apply_symm_apply]
      exact event.2.2⟩
  left_inv atom := by
    apply Subtype.ext
    exact reduction.events.collisionEquiv.symm_apply_apply atom.1
  right_inv event := by
    apply Subtype.ext
    change (reduction.events.collisionEquiv (reduction.events.collisionEquiv.symm
      ⟨event.1, ⟨zero_le, event.2.2.le.trans within⟩, event.2.1⟩)).time = event.1
    rw [Equiv.apply_symm_apply]
    rfl

/-- The forward map preserves the atom's literal physical event time. -/
theorem alexanderIncomingCollisionTimeEquiv_time {d N : ℕ} {data : MoleculeData}
    {ε : ℝ} {γ : RawTrajectory d N} {τ T : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ)
    (within : T ≤ reductionHorizon data τ)
    (atom : {atom : data.incidence.CollisionAtom // reduction.events.eventTime atom.1 < T}) :
    (reduction.alexanderIncomingCollisionTimeEquiv within atom).1 =
      reduction.events.eventTime atom.1.1 :=
  (reduction.collision_eventTime atom.1).symm

/-- The inverse retains the same physical event time, not just an event count. -/
theorem alexanderIncomingCollisionTimeEquiv_symm_time {d N : ℕ} {data : MoleculeData}
    {ε : ℝ} {γ : RawTrajectory d N} {τ T : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ)
    (within : T ≤ reductionHorizon data τ)
    (event : AlexanderIncomingCollisionTime ε γ T) :
    reduction.events.eventTime
      (reduction.alexanderIncomingCollisionTimeEquiv within |>.symm event).1.1 = event.1 := by
  rw [← reduction.alexanderIncomingCollisionTimeEquiv_time within,
    Equiv.apply_symm_apply]

/-- At a collision-free terminal time, every collision atom belongs to the
strict incoming carrier. The terminal-freedom condition remains explicit. -/
def alexanderAllCollisionAtomsIncomingEquiv {d N : ℕ} {data : MoleculeData}
    {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ)) :
    data.incidence.CollisionAtom ≃
      AlexanderIncomingCollisionTime ε γ (reductionHorizon data τ) := by
  have before : ∀ atom : data.incidence.CollisionAtom,
      reduction.events.eventTime atom.1 < reductionHorizon data τ := by
    intro atom
    rw [reduction.collision_eventTime]
    apply lt_of_le_of_ne (reduction.events.collisionEquiv atom).time_mem_window.2
    intro equal
    apply terminalFree
    rw [← equal]
    exact (reduction.events.collisionEquiv atom).collisionAt
  let retain : data.incidence.CollisionAtom ≃
      {atom : data.incidence.CollisionAtom //
        reduction.events.eventTime atom.1 < reductionHorizon data τ} :=
    { toFun := fun atom => ⟨atom, before atom⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact retain.trans (reduction.alexanderIncomingCollisionTimeEquiv le_rfl)

/-- The unfiltered terminal equivalence still preserves actual event times. -/
theorem alexanderAllCollisionAtomsIncomingEquiv_time {d N : ℕ} {data : MoleculeData}
    {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ)
    (terminalFree : ¬ CollisionAt ε γ (reductionHorizon data τ))
    (atom : data.incidence.CollisionAtom) :
    (reduction.alexanderAllCollisionAtomsIncomingEquiv terminalFree atom).1 =
      reduction.events.eventTime atom.1 :=
  (reduction.collision_eventTime atom).symm

end Boltzmann.Molecule.TopologicalReduction
