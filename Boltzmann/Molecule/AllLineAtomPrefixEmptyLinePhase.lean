module

public import Boltzmann.Molecule.AllLineAtomPrefixLinePath
public import Boltzmann.Molecule.AllLineAtomPrefixRegularState
public import Boltzmann.Molecule.Definition73AssembledLineTrajectory

/-!
# Exact free continuation on an original line with no selected atom

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.6,
3.7--3.8 and 3.15--3.17, including Footnote 6, printed pages 26--30.
The actual all-line prefix retains a nonintersecting original line as its
single synthetic empty edge. The complete target ownership fiber identifies
its actual bottom end with that edge. Its phase is the ORIGINAL bottom
phase supplied by the exact associated-state restriction, not a default.

Under the literal selection rule atom selected iff its real time is
strictly before the terminal time, the original chosen first atom on this
line is not selected. Thus the terminal time precedes that atom weakly,
and the original path is still its incoming bottom transport through the
terminal time. The target empty-line path is consequently exactly the
closed original history followed by free transport, on the ENTIRE real
clock. An event at the terminal time stays incoming and omitted.

No time order, regular-contact, atom-kind, time injectivity, nonnegative
clock, horizon, supplied phase alignment or chosen-walk agreement is used.
This does not assign target layers or links, shorten a source band, identify
a history oracle, or assert an associated reduction or prescribed dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- On every nonintersecting original line, the actual target line path
is free transport of that line's exact original bottom phase at every
real query. The target bottom edge is derived from its complete fiber. -/
theorem allLineAtomPrefixLinePhasePath_of_nonintersecting
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (line : data.incidence.Line)
    (noAtoms : ¬ data.incidence.LineIntersectsAtomSet selected line) (query : ℝ) :
    (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).definition73LinePhasePath
        line (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
        (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 query =
      Kinetic.freeTransport query
        (state.1 (hWF.linePathWellFormed.lineEnds.bottomEndOf line).1) := by
  let target := data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed
  let restricted := data.allLineAtomPrefixRealAssociatedState hWF selected state
  have bottom : (target.lineEnds.bottomEndOf line).1 =
      data.allLineAtomPrefixEdgeEquivIdentity selected (.inr ⟨line, noAtoms⟩) :=
    (data.allLineAtomPrefixRawIncidence_nonintersectingLine_fiber selected line noAtoms _).mp
      (target.lineEnds.lineOfEdge_bottomEndOf line)
  have empty : (data.allLineAtomPrefixRawIncidence selected).edgeForm
      (target.lineEnds.bottomEndOf line).1 = .emptyEnd := by
    rw [bottom]
    exact data.allLineAtomPrefixRawIncidence_edgeForm_naming selected (.inr ⟨line, noAtoms⟩)
  change target.definition73LinePhasePath line restricted.1 restricted.2 query = _
  calc
    target.definition73LinePhasePath line restricted.1 restricted.2 query =
        Kinetic.freeTransport query (restricted.1 (target.lineEnds.bottomEndOf line).1) :=
      target.definition73LinePhasePath_of_empty line empty restricted.1 restricted.2 query
    _ = Kinetic.freeTransport query
        (state.1 (hWF.linePathWellFormed.lineEnds.bottomEndOf line).1) := by
      apply congrArg (Kinetic.freeTransport query)
      rw [bottom]
      exact data.allLineAtomPrefixRealAssociatedState_synthetic hWF selected state ⟨line, noAtoms⟩

/-- With the exact original strict-past atom selection, the actual empty
prefix line is the closed original line history followed by its terminal
free continuation, as an equality of entire REAL path functions. -/
theorem allLineAtomPrefixLinePhasePath_freeContinuation_of_nonintersecting
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (line : data.incidence.Line)
    (noAtoms : ¬ data.incidence.LineIntersectsAtomSet selected line)
    (terminal : ℝ) (selection : ∀ atom, atom ∈ selected ↔ state.2 atom < terminal) :
    (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).definition73LinePhasePath
        line (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
        (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 =
      fun query ↦ if query ≤ terminal then
        hWF.linePathWellFormed.definition73LinePhasePath line state.1 state.2 query
      else Kinetic.freeTransport (query - terminal)
        (hWF.linePathWellFormed.definition73LinePhasePath line state.1 state.2 terminal) := by
  let source := hWF.linePathWellFormed
  have sourceBefore (query : ℝ) (before : query ≤ terminal) :
      source.definition73LinePhasePath line state.1 state.2 query =
        Kinetic.freeTransport query (state.1 (source.lineEnds.bottomEndOf line).1) := by
    by_cases empty : data.incidence.edgeForm (source.lineEnds.bottomEndOf line).1 = .emptyEnd
    · exact source.definition73LinePhasePath_of_empty line empty state.1 state.2 query
    · let chosen := source.definition73CertifiedLineTraversal line empty
      have onLine : data.incidence.AtomOnLine chosen.1 line :=
        chosen.2.1.atomOnLine_of_mem_atoms
          (source.lineEnds.lineOfEdge_bottomEndOf line) chosen.2.1.current_mem_atoms
      have omitted : chosen.1 ∉ selected := fun member ↦ noAtoms ⟨chosen.1, member, onLine⟩
      have terminalBefore : terminal ≤ state.2 chosen.1 :=
        le_of_not_gt (fun strict ↦ omitted ((selection chosen.1).mpr strict))
      rw [RawIncidence.LinePathWellFormed.definition73LinePhasePath, dite_eq_right empty]
      exact chosen.2.1.definition73PhasePath_of_le state.1 state.2 (before.trans terminalBefore)
  funext query
  rw [data.allLineAtomPrefixLinePhasePath_of_nonintersecting
    hWF selected hclosed state line noAtoms query]
  by_cases before : query ≤ terminal
  · rw [ite_eq_left before, sourceBefore query before]
  · rw [ite_eq_right before, sourceBefore terminal le_rfl, ← Kinetic.freeTransport_add]
    congr 1
    ring

end

end Boltzmann.Molecule.MoleculeData
