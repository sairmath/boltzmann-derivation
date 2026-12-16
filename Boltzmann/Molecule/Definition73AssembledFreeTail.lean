module

public import Boltzmann.Molecule.Definition73LineTraversalSuffixReaders
public import Boltzmann.Molecule.Definition73AssembledLineTrajectory
public import Boltzmann.Molecule.HistoryFreeContinuation

/-!
# The actual assembly after all its recorded events

Reuse the existing exact traversal suffix reader. Once every original
atom time is strictly past, each physical particle follows its original
top-edge phase. Empty lines retain their unique original edge. Hence an
assembly whose events are all before a terminal time is exactly the
incoming free continuation of its own closed terminal history.

The result does not assume target history equality, regular contacts,
event injectivity or a topological reduction. It concerns the existing
assembled path on its actual normalized particle labels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ} (path : M.LinePathWellFormed)
  (labels : NormalizedLineLabeling M)
  (phases : Definition73AllEdgePhaseConfiguration d M)
  (times : Definition73RealAtomTimes M)

/-- After all actual recorded events, every particle reads its original
top-edge phase, including particles with no events. -/
theorem definition73AssembledTrajectory_top_of_gt_all
    (query : ℝ≥0) (after : ∀ atom, times atom < (query : ℝ)) (line : M.Line) :
    path.definition73AssembledTrajectory labels phases times query (labels line) =
      Kinetic.freeTransport (query : ℝ) (phases (path.lineEnds.topEndOf line).1) := by
  rw [path.definition73AssembledTrajectory_line]
  by_cases empty : M.edgeForm (path.lineEnds.bottomEndOf line).1 = .emptyEnd
  · rw [path.definition73LinePhasePath_of_empty line empty,
      path.lineEnds.bottomEndOf_eq_topEndOf_of_emptyEnd line empty]
  · simp only [definition73LinePhasePath, dite_eq_right empty]
    exact (path.definition73CertifiedLineTraversal line empty).2.1.definition73PhasePath_of_gt_all_atoms
      phases times (query : ℝ) (fun atom _ => after atom)

/-- If every event is strictly before the endpoint, the entire actual
assembly equals the incoming free continuation of its closed history. -/
theorem definition73AssembledTrajectory_eq_historyFreeContinuation_of_all_before
    (terminal : ℝ≥0) (before : ∀ atom, times atom < (terminal : ℝ)) :
    path.definition73AssembledTrajectory labels phases times =
      historyFreeContinuation (restrictTrajectory
        (path.definition73AssembledTrajectory labels phases times) terminal) := by
  funext query particle
  by_cases inHistory : query ≤ terminal
  · simp only [historyFreeContinuation, dite_eq_left inHistory, restrictTrajectory]
  · obtain ⟨line, rfl⟩ := labels.surjective particle
    have later : (terminal : ℝ) ≤ (query : ℝ) := by
      exact_mod_cast (le_of_not_ge inHistory : terminal ≤ query)
    simp only [historyFreeContinuation, dite_eq_right inHistory, restrictTrajectory]
    rw [path.definition73AssembledTrajectory_top_of_gt_all labels phases times query
        (fun atom => (before atom).trans_le later) line,
      path.definition73AssembledTrajectory_top_of_gt_all labels phases times terminal before line,
      ← Kinetic.freeTransport_add, sub_add_cancel]

end
end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
