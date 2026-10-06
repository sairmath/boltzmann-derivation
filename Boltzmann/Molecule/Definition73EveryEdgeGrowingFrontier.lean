module

public import Boltzmann.Molecule.Definition73TerminalGrowingLiveTopPhase

/-!
# Every original edge is an exact stopped growing frontier

A complete original line traversal shows that every original edge is either
its actual terminal top end or an actual bottom port of an atom. The genuine
schedule therefore visits that edge as the frontier of its OWN original
line, either before that atom or after all atoms. Empty lines retain their
unique bottom/top edge.

The count is selected from the original combinatorial data, before any
associated phase/time state. At that count the existing growing-live reader
recovers the literal original edge phase for EVERY such state. There is no
physical-time selection, contact, regularity, phase-copy hypothesis, edge
relabeling or measure assertion.

Source: Definitions 3.1, 3.5 and 7.3, and Remark 7.4(1).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

noncomputable section

variable {M : RawIncidence}

private theorem edge_eq_top_or_bottomPort_of_mem_traversal
    {incoming top edge : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (member : edge ∈ walk.edges) :
    edge = top ∨ ∃ (atom : M.Atom) (port : M.Port),
      port ∈ M.bottomPortsAt atom ∧ M.portEdge port = edge := by
  induction walk with
  | finish serial =>
      simp only [LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | equal
      · right
        obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
          (M.edgeAtAtomOnSide_iff _ .bottom _).mp serial.1
        exact ⟨_, port, (M.mem_bottomPortsAt _ port).mpr ⟨atomEq, sideEq⟩, edgeEq⟩
      · exact Or.inl equal
  | step serial parentVia rest ih =>
      simp only [LineTraversal.edges, List.mem_cons] at member
      rcases member with rfl | member
      · right
        obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
          (M.edgeAtAtomOnSide_iff _ .bottom _).mp serial.1
        exact ⟨_, port, (M.mem_bottomPortsAt _ port).mpr ⟨atomEq, sideEq⟩, edgeEq⟩
      · exact ih member

/-- An arbitrary original edge is its line's genuine top end, including the
empty-line case, or has an actual bottom-port incidence. -/
theorem LinePathWellFormed.edge_eq_topEnd_or_bottomPort
    (hpath : M.LinePathWellFormed) (edge : M.Edge) :
    edge = (hpath.lineEnds.topEndOf (M.lineOfEdge edge)).1 ∨
      ∃ (atom : M.Atom) (port : M.Port),
        port ∈ M.bottomPortsAt atom ∧ M.portEdge port = edge := by
  have member : edge ∈ M.edgesOfLine (M.lineOfEdge edge) := by
    rw [M.mem_edgesOfLine]
  rcases hpath.formsOrientedLinePath (M.lineOfEdge edge) with
    ⟨empty, singleton⟩ | ⟨_, _, start, walk, _, _, coverage⟩
  · rw [singleton] at member
    exact Or.inl ((Finset.mem_singleton.mp member).trans
      (hpath.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd
        (M.lineOfEdge edge) empty).symm)
  · apply edge_eq_top_or_bottomPort_of_mem_traversal walk
    exact List.mem_toFinset.mp (coverage.symm ▸ member)

namespace Definition73AtomLinearization

/-- Every original edge is the actual frontier at some bounded count,
on its original line. The count depends only on combinatorial data. -/
theorem definition73ScheduledFrontierEdges_exists_originalEdge
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (edge : M.Edge) :
    ∃ (count : ℕ) (hcount : count ≤ M.atomCount),
      schedule.definition73ScheduledFrontierEdges hpath presentations count hcount
        (M.lineOfEdge edge) = edge := by
  rcases hpath.edge_eq_topEnd_or_bottomPort edge with terminal | ⟨atom, port, member, edgeEq⟩
  · exact ⟨M.atomCount, le_rfl,
      (schedule.definition73ScheduledFrontierEdges_terminal
        hpath presentations (M.lineOfEdge edge)).trans terminal.symm⟩
  · let index := schedule.indexOf atom
    have scheduledMember : port ∈ M.bottomPortsAt (schedule.atomAt index) := by
      simpa only [index, schedule.atomAt_indexOf] using member
    refine ⟨index.val, Nat.le_of_lt index.isLt, ?_⟩
    have frontier := schedule.definition73ScheduledFrontierEdges_bottomPort
      hpath presentations index port scheduledMember
    simpa only [edgeEq] using frontier

/-- A single combinatorially selected prefix reads the exact phase of an
arbitrary original edge for EVERY associated state. State-dependent times or
regularity are not needed, and the count is outside the state quantifier. -/
theorem definition73GrowingLivePhaseReader_exists_originalEdge
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (edge : M.Edge)
    (d : ℕ) :
    ∃ (count : ℕ) (hcount : count ≤ M.atomCount),
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        schedule.definition73GrowingLivePhaseReader hpath presentations count hcount
          (schedule.definition73GrowingHistoryPrefixProjection hcount
            (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state))
          (M.lineOfEdge edge) = state.1 edge := by
  obtain ⟨count, hcount, frontier⟩ :=
    schedule.definition73ScheduledFrontierEdges_exists_originalEdge hpath presentations edge
  refine ⟨count, hcount, ?_⟩
  intro state
  rw [schedule.definition73GrowingLivePhaseReader_prefixProjection,
    MeasurableEquiv.symm_apply_apply]
  exact congrArg state.1 frontier

end Definition73AtomLinearization

end

end Boltzmann.Molecule.RawIncidence
