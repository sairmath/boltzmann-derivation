module

public import Boltzmann.Molecule.HistoryFreeContinuation
public import Boltzmann.Molecule.TopologicalReduction

/-!
# Exact collision occurrences of a freely completed history

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
printed pages 27--30. This auxiliary carrier bridge uses the literal free
continuation of the original incoming-valued closed history. Its complete
collision-occurrence carrier on that closed horizon is equivalent to the
original trajectory's occurrences strictly before the horizon, with the
actual event time unchanged in both directions.

The strict condition is imposed only on the original-trajectory carrier:
the continuation has no terminal collision by the proved collision iff.
At terminal zero both carriers are empty. No positive diameter, dimension,
terminal time, finite-event hypothesis, maximal-piece equivalence, reduction
oracle, prescribed gate, or layer convention is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The complete closed-horizon collision carrier of the literal free
continuation consists exactly of the original strict-past occurrences. -/
def historyFreeContinuationCollisionOccurrenceEquiv
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (terminal : ℝ≥0) :
    CollisionOccurrenceOn epsilon
        (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal ≃
      {event : CollisionOccurrenceOn epsilon gamma terminal //
        event.time < terminal} where
  toFun event := by
    have hcollision :=
      (collisionAt_historyFreeContinuation_iff admissible terminal event.time).mp
        event.collisionAt
    exact ⟨⟨event.time, event.time_mem_window, hcollision.2⟩, hcollision.1⟩
  invFun event :=
    ⟨event.1.time, event.1.time_mem_window,
      (collisionAt_historyFreeContinuation_iff admissible terminal event.1.time).mpr
        ⟨event.2, event.1.collisionAt⟩⟩
  left_inv event := by
    apply Subtype.ext
    rfl
  right_inv event := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The forward carrier bridge retains the exact event time. -/
theorem historyFreeContinuationCollisionOccurrenceEquiv_time
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (terminal : ℝ≥0)
    (event : CollisionOccurrenceOn epsilon
      (historyFreeContinuation (restrictTrajectory gamma terminal)) terminal) :
    (historyFreeContinuationCollisionOccurrenceEquiv admissible terminal event).1.time =
      event.time :=
  rfl

/-- The inverse carrier bridge also retains the exact event time. -/
theorem historyFreeContinuationCollisionOccurrenceEquiv_symm_time
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma) (terminal : ℝ≥0)
    (event : {event : CollisionOccurrenceOn epsilon gamma terminal //
      event.time < terminal}) :
    ((historyFreeContinuationCollisionOccurrenceEquiv admissible terminal).symm event).time =
      event.1.time :=
  rfl

end

end Boltzmann.HardSphere
