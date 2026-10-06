module

public import Boltzmann.Molecule.Definition73AssembledLineTrajectory
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# Exact clock covariance of the actual assembled trajectory

Locked source: arXiv:2408.07818v3, Definition 3.22, Remark 3.24,
Definition 7.3 and Remark 7.4(1), printed pages 32--33 and 64--67.
The inverse of the existing all-edge clock equivalence transports each
virtual phase by +origin and each original real atom time by -origin.
The actual path in these coordinates, evaluated at query, is the original
path evaluated at query + origin. This holds for the complete phase point,
including its incoming value at every recorded event.

Traversal covariance uses the literal recursive branch tests, not any
contact, parent-order or nonnegative-atom-time hypothesis. The same actual
line-path certificate selects the same traversal before and after the
change. No independence of unrelated traversal choices is asserted. Every
empty line is handled using its original empty-edge free flight.

The first two results retain arbitrary real queries and origins. Only the
actual nonnegative-axis trajectory theorem uses a nonnegative origin, so
its shifted query is an actual nonnegative time; no translation equivalence
of that half-line is claimed. No layer or whole-domain invariance, bottom
weight invariance, literal-minus/proof-plus input identification, measure,
physical-indicator or topological-reduction statement is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

namespace LineTraversal

/-- Inverse clock transport of all original phase and time coordinates
commutes exactly with the actual real-time traversal path. -/
theorem definition73PhasePath_clockOrigin_symm
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (query : ℝ) :
    walk.definition73PhasePath
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state).1
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state).2 query =
      walk.definition73PhasePath state.1 state.2 (query + origin) := by
  change walk.definition73PhasePath
      (fun edge ↦ Kinetic.freeTransport origin (state.1 edge))
      (fun atom ↦ state.2 atom - origin) query = _
  induction walk with
  | @finish incoming top atom serial =>
      change (if query ≤ state.2 atom - origin then
          Kinetic.freeTransport query (Kinetic.freeTransport origin (state.1 incoming))
        else Kinetic.freeTransport query (Kinetic.freeTransport origin (state.1 top))) =
        (if query + origin ≤ state.2 atom then
          Kinetic.freeTransport (query + origin) (state.1 incoming)
        else Kinetic.freeTransport (query + origin) (state.1 top))
      simp only [le_sub_iff_add_le, ← Kinetic.freeTransport_add]
  | @step incoming bond top child parent serial parentVia rest ih =>
      change (if query ≤ state.2 child - origin then
          Kinetic.freeTransport query (Kinetic.freeTransport origin (state.1 incoming))
        else rest.definition73PhasePath
          (fun edge ↦ Kinetic.freeTransport origin (state.1 edge))
          (fun atom ↦ state.2 atom - origin) query) =
        (if query + origin ≤ state.2 child then
          Kinetic.freeTransport (query + origin) (state.1 incoming)
        else rest.definition73PhasePath state.1 state.2 (query + origin))
      simp only [le_sub_iff_add_le, ← Kinetic.freeTransport_add, ih]

end LineTraversal

namespace LinePathWellFormed

/-- The actual chosen traversal and the original empty-line case obey the
same real-time covariance, without any phase-alignment premise. -/
theorem definition73LinePhasePath_clockOrigin_symm
    (hpath : M.LinePathWellFormed) (line : M.Line) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (query : ℝ) :
    hpath.definition73LinePhasePath line
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state).1
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm state).2 query =
      hpath.definition73LinePhasePath line state.1 state.2 (query + origin) := by
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · simp only [definition73LinePhasePath, dite_eq_left hempty]
    change Kinetic.freeTransport query
        (Kinetic.freeTransport origin (state.1 (hpath.lineEnds.bottomEndOf line).1)) = _
    exact (Kinetic.freeTransport_add query origin _).symm
  · simp only [definition73LinePhasePath, dite_eq_right hempty]
    exact (hpath.definition73CertifiedLineTraversal line hempty).2.1.definition73PhasePath_clockOrigin_symm
      origin state query

/-- A nonnegative origin makes the shifted query an actual nonnegative
time. The original normalized particle labels and entire configuration
are retained, including when there are no atoms or no particles. -/
theorem definition73AssembledTrajectory_clockOrigin_symm
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (origin : ℝ≥0) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (query : ℝ≥0) :
    hpath.definition73AssembledTrajectory labels
        ((definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ)).symm state).1
        ((definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ)).symm state).2 query =
      hpath.definition73AssembledTrajectory labels state.1 state.2 (query + origin) := by
  funext particle
  change hpath.definition73LinePhasePath (labels.symm particle)
      ((definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ)).symm state).1
      ((definition73AllEdgeClockOriginMeasurableEquiv (origin : ℝ)).symm state).2
      (query : ℝ) =
    hpath.definition73LinePhasePath (labels.symm particle) state.1 state.2
      ((query + origin : ℝ≥0) : ℝ)
  rw [NNReal.coe_add]
  exact hpath.definition73LinePhasePath_clockOrigin_symm
    (labels.symm particle) (origin : ℝ) state (query : ℝ)

end LinePathWellFormed

end

end Boltzmann.Molecule.RawIncidence
