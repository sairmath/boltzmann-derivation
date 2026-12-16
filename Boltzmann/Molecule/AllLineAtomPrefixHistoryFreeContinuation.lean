module

public import Boltzmann.Molecule.AllLineAtomPrefixAssembledMotion
public import Boltzmann.Molecule.AllLineAtomPrefixLinePhaseReader
public import Boltzmann.Molecule.Definition73StrictPastLinePrefix
public import Boltzmann.Molecule.AllLineAtomPrefixEmptyLinePhase
public import Boltzmann.Molecule.HistoryFreeContinuation

/-!
# The actual all-line prefix is the original history's free continuation

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8,
3.15--3.17 and 7.3, including Footnote 6 and Remark 7.4(1),
printed pages 27--30 and 64--65. The actual constructed all-line raw
prefix, with its derived full line-path certificate and literal restricted
state, assembles exactly the original closed history followed by free
transport of its incoming terminal configuration.

For an intersecting original line, exact strict-past selection constructs
its real initial walk. Actual target atom coverage and end uniqueness
identify that walk with the target's chosen line path. A nonintersecting
line is retained as its actual synthetic empty edge, with the original
bottom phase, and satisfies the same entire-real-time path identity.
The original normalized labels then give equality of the whole actual
nonnegative-time trajectories, including every original particle.

The explicit strict-past selection and descendant closure are SOURCE
facts, not an assumed target/history alignment. No regular contact,
atom-time injectivity, nonnegative atom clocks or total time order is
required. Terminal events remain incoming and are omitted from the
prefix; zero and the empty selected set are included. This closes the
actual trajectory identity, not a full MoleculeData layer/link completion,
Footnote 6's shortened layer bands, an associated reduction, a governing
history oracle, or a prescribed-dynamics/physical-indicator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The assembled actual prefix equals the literal original closed history
and its terminal incoming free continuation, on every original particle
and every nonnegative query. All target path alignment is proved. -/
theorem allLineAtomPrefixAssembledTrajectory_eq_historyFreeContinuation
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (terminal : ℝ≥0)
    (selection : ∀ atom, atom ∈ selected ↔ state.2 atom < (terminal : ℝ)) :
    data.allLineAtomPrefixAssembledTrajectory hWF selected hclosed labels state =
      historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2)
        terminal) := by
  let source := hWF.linePathWellFormed
  let target := data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed
  let restricted := data.allLineAtomPrefixRealAssociatedState hWF selected state
  have lineFormula (line : data.incidence.Line) :
      target.definition73LinePhasePath line restricted.1 restricted.2 =
        fun query : ℝ ↦ if query ≤ (terminal : ℝ) then
          source.definition73LinePhasePath line state.1 state.2 query
        else Kinetic.freeTransport (query - (terminal : ℝ))
          (source.definition73LinePhasePath line state.1 state.2 terminal) := by
    by_cases intersects : data.incidence.LineIntersectsAtomSet selected line
    · obtain ⟨_, _, initial, _, _, _, atoms, _, reader⟩ :=
        source.exists_definition73StrictPastLinePrefix selected hclosed line intersects
          state.1 state.2 terminal selection
      exact (data.allLineAtomPrefixLinePhasePath_eq_of_atom_fiber hWF selected hclosed
        line initial (source.lineEnds.lineOfEdge_bottomEndOf line) atoms state).trans reader
    · exact data.allLineAtomPrefixLinePhasePath_freeContinuation_of_nonintersecting
        hWF selected hclosed state line intersects terminal selection
  funext query particle
  obtain ⟨line, rfl⟩ := labels.surjective particle
  change target.definition73AssembledTrajectory labels restricted.1 restricted.2
      query (labels line) = _
  refine (target.definition73AssembledTrajectory_line
    labels restricted.1 restricted.2 query line).trans ?_
  rw [lineFormula]
  by_cases before : query ≤ terminal
  · have realBefore : (query : ℝ) ≤ (terminal : ℝ) := before
    simp only [ite_eq_left realBefore, historyFreeContinuation, dite_eq_left before, restrictTrajectory]
    exact (source.definition73AssembledTrajectory_line labels state.1 state.2 query line).symm
  · have realBefore : ¬ (query : ℝ) ≤ (terminal : ℝ) := before
    simp only [ite_eq_right realBefore, historyFreeContinuation, dite_eq_right before, restrictTrajectory]
    rw [source.definition73AssembledTrajectory_line]

end

end Boltzmann.Molecule.MoleculeData
