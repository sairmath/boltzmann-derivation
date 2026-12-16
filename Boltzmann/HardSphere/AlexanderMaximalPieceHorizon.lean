module

public import Boltzmann.Molecule.TopologicalReduction

/-!
# Literal same-piece transport between relevant observation horizons

A global physical piece can be reindexed to another horizon when its
unchanged closure meets that horizon. Global maximality is preserved: any
extension still meets the OLD horizon, so the original maximality applies.
Only the relevance proof changes. Particle identities and actual time sets
remain literal; neither trajectory extension nor count matching is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Set

/-- The actual owner and time set determine a physical piece; all other
fields certify laws of those same data. -/
theorem TrajectoryLinearPiece.alexander_ext {d N : ℕ} {γ : RawTrajectory d N} {T : ℝ≥0}
    (first second : TrajectoryLinearPiece γ T)
    (owner : first.particle = second.particle) (times : first.times = second.times) : first = second := by
  cases first
  cases second
  cases owner
  cases times
  rfl

/-- Change only the horizon-relevance proof, keeping the actual physical
particle, global time carrier and free-flight law unchanged. -/
def TrajectoryLinearPiece.alexander_rehorizon {d N : ℕ} {γ : RawTrajectory d N} {T : ℝ≥0}
    (piece : TrajectoryLinearPiece γ T) (S : ℝ≥0)
    (relevant : (closure piece.times ∩ Icc 0 S).Nonempty) : TrajectoryLinearPiece γ S where
  particle := piece.particle
  times := piece.times
  nonempty := piece.nonempty
  ordConnected := piece.ordConnected
  closureMeetsHorizon := relevant
  freeFlight := piece.freeFlight

/-- Maximality is global and therefore survives every legitimate change
of relevance horizon; any extension still meets the original horizon. -/
theorem TrajectoryLinearPiece.alexander_rehorizon_isMaximal
    {d N : ℕ} {γ : RawTrajectory d N} {T S : ℝ≥0}
    (piece : TrajectoryLinearPiece γ T) (maximal : piece.IsMaximal)
    (relevant : (closure piece.times ∩ Icc 0 S).Nonempty) :
    (piece.alexander_rehorizon S relevant).IsMaximal := by
  apply ((piece.alexander_rehorizon S relevant).isMaximal_iff).mpr
  intro larger contains
  have oldRelevant : (closure larger.times ∩ Icc 0 T).Nonempty := by
    obtain ⟨t, atPiece, within⟩ := piece.closureMeetsHorizon
    exact ⟨t, closure_mono contains.2 atPiece, within⟩
  exact (piece.isMaximal_iff.mp maximal) (larger.alexander_rehorizon T oldRelevant) contains

/-- Transport an actual global maximal piece, retaining its literal data. -/
def alexander_rehorizonMaximalPiece {d N : ℕ} {γ : RawTrajectory d N} {T : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece γ T) (S : ℝ≥0)
    (relevant : (closure piece.1.times ∩ Icc 0 S).Nonempty) : MaximalTrajectoryLinearPiece γ S :=
  ⟨piece.1.alexander_rehorizon S relevant, piece.1.alexander_rehorizon_isMaximal piece.2 relevant⟩

/-- Actual particle identity is unchanged by horizon transport. -/
theorem alexander_rehorizonMaximalPiece_particle
    {d N : ℕ} {γ : RawTrajectory d N} {T : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece γ T) (S : ℝ≥0)
    (relevant : (closure piece.1.times ∩ Icc 0 S).Nonempty) :
    (alexander_rehorizonMaximalPiece piece S relevant).1.particle = piece.1.particle := rfl

/-- The global time carrier, not just its cardinality or closure, is unchanged. -/
theorem alexander_rehorizonMaximalPiece_times
    {d N : ℕ} {γ : RawTrajectory d N} {T : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece γ T) (S : ℝ≥0)
    (relevant : (closure piece.1.times ∩ Icc 0 S).Nonempty) :
    (alexander_rehorizonMaximalPiece piece S relevant).1.times = piece.1.times := rfl

/-- Distinct original maximal pieces remain distinct after genuine
horizon transport, since both their actual data fields are preserved. -/
theorem alexander_rehorizonMaximalPiece_injective
    {d N : ℕ} {γ : RawTrajectory d N} {T S : ℝ≥0}
    {first second : MaximalTrajectoryLinearPiece γ T}
    {firstRelevant : (closure first.1.times ∩ Icc 0 S).Nonempty}
    {secondRelevant : (closure second.1.times ∩ Icc 0 S).Nonempty}
    (equal : alexander_rehorizonMaximalPiece first S firstRelevant =
      alexander_rehorizonMaximalPiece second S secondRelevant) : first = second := by
  apply Subtype.ext
  exact first.1.alexander_ext second.1
    (congrArg (fun piece : MaximalTrajectoryLinearPiece γ S => piece.1.particle) equal)
    (congrArg (fun piece : MaximalTrajectoryLinearPiece γ S => piece.1.times) equal)

end Boltzmann.Molecule
