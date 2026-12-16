module

public import Boltzmann.HardSphere.AlexanderTraversalEdgeSlots
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Intrinsic physical realization of a named edge

A realization preserves the literal particle and ALL its actual atomic
ports with their temporal sides. An empty edge retains the actual initial
phase. This last anchor is essential: owner identity alone would not
distinguish an initial flight from later flights of the same particle.

Endpoint arity and genuine same-side maximal-piece uniqueness prove that
such a realization is unique. Existence is a separate construction, not
a field of any replacement physical certificate. No physical collision
bound, cardinality identification or source-atom enumeration is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

/-- The exact particle, actual port sides and empty-edge initial anchor
that a maximal physical flight must realize for a named molecular edge. -/
def AlexanderEdgeFlight {d N : ℕ} {γ : RawTrajectory d N} {T : ℝ≥0}
    (M : RawIncidence) (labels : M.Line → Fin N) (time : M.Atom → ℝ≥0)
    (edge : M.Edge) (piece : MaximalTrajectoryLinearPiece γ T) : Prop :=
  piece.1.particle = labels (M.lineOfEdge edge) ∧
    (∀ atom side, M.EdgeAtAtomOnSide atom side edge →
      piece.1.ApproachesTimeFromSide side (time atom)) ∧
    (M.edgeForm edge = .emptyEnd → 0 ∈ piece.1.times)

/-- Actual edge arity makes its intrinsic maximal-flight realization
unique, without any assumed event or segment equivalence. -/
theorem AlexanderEdgeFlight.unique {d N : ℕ} {γ : RawTrajectory d N} {T : ℝ≥0}
    {M : RawIncidence} {labels : M.Line → Fin N} {time : M.Atom → ℝ≥0}
    (orientation : M.BondOrientationWellFormed) (arity : M.NonemptyEndsHaveOnePort)
    {edge : M.Edge} {first second : MaximalTrajectoryLinearPiece γ T}
    (hfirst : AlexanderEdgeFlight M labels time edge first)
    (hsecond : AlexanderEdgeFlight M labels time edge second) : first = second := by
  have owner : first.1.particle = second.1.particle := hfirst.1.trans hsecond.1.symm
  by_cases empty : M.edgeForm edge = .emptyEnd
  · exact maximalTrajectoryLinearPiece_eq_of_mem first second owner
      (hfirst.2.2 empty) (hsecond.2.2 empty)
  · obtain ⟨atom, side, incidence⟩ :=
      RawIncidence.alexander_exists_incidence_of_ne_emptyEnd orientation arity empty
    cases side with
    | bottom =>
        exact maximalTrajectoryLinearPiece_eq_of_approaches_bottom first second owner
          (hfirst.2.1 atom .bottom incidence) (hsecond.2.1 atom .bottom incidence)
    | top =>
        exact maximalTrajectoryLinearPiece_eq_of_approaches_top first second owner
          (hfirst.2.1 atom .top incidence) (hsecond.2.1 atom .top incidence)

end Boltzmann.Molecule
