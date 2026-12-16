module

public import Boltzmann.Molecule.Definition73LineTraversalSuffixReaders

/-!
# Exact original phase paths stopped after a strict-past atom prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(2), Definitions
3.7--3.8 and 3.15--3.17, including Footnote 6, and Remark 7.4(1),
printed pages 26--30 and 64--67. A literal nonempty atom prefix yields
an actual original traversal ending at its last outgoing edge. Its
entire incoming-valued path agrees with the original path before every
omitted event. The construction returns exact atom and edge-list readers
together with this functional equality; no path alignment is assumed.

If every retained event is strictly before a terminal time and every
omitted event is at or after it, the constructed path is exactly the
closed original history followed by free transport of its actual terminal
phase. An event at the terminal time is omitted, not moved to zero or
included by a weak past convention. All clocks and queries are real.

No contact, C-kind, nodup, nonnegative-time or global schedule premise is
needed. This is an original-line structural path construction, not an
all-line molecule, a layer completion, an oracle equality or a proof of
prescribed dynamics. Empty retained prefixes remain a separate case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

noncomputable section

variable {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}

/-- The actual retained prefix and its complete phase-path reader are
constructed together. Omitted-event bounds are weak, retaining incoming
values at an omitted event time. -/
theorem exists_prefix_with_definition73PhasePath_reader_of_atoms_eq_append
    (walk : M.LineTraversal incoming start top)
    (block after : List M.Atom)
    (split : walk.atoms = block ++ after) (nonempty : block ≠ []) :
    ∃ (upper : M.Edge) (initial : M.LineTraversal incoming start upper),
      initial.atoms = block ∧ initial.edges = walk.edges.take (block.length + 1) ∧
        ∀ {d : ℕ} (phases : Definition73AllEdgePhaseConfiguration d M)
          (times : Definition73RealAtomTimes M) (query : ℝ),
          (∀ atom ∈ after, query ≤ times atom) →
            walk.definition73PhasePath phases times query =
              initial.definition73PhasePath phases times query := by
  induction block generalizing incoming top start with
  | nil => exact False.elim (nonempty rfl)
  | cons first block ih =>
      cases walk with
      | @finish incoming top atom serial =>
          have firstEq : start = first := (List.cons.inj split).1
          have tailEq : [] = block ++ after := (List.cons.inj split).2
          have blockEmpty : block = [] := (List.append_eq_nil_iff.mp tailEq.symm).1
          subst first
          subst block
          exact ⟨top, .finish serial, rfl, rfl, fun _ _ _ _ ↦ rfl⟩
      | @step incoming bond top child parent serial parentVia rest =>
          have firstEq : start = first := (List.cons.inj split).1
          have tailSplit : rest.atoms = block ++ after := (List.cons.inj split).2
          subst first
          by_cases blockEmpty : block = []
          · subst block
            refine ⟨bond, .finish serial, rfl, ?_, ?_⟩
            · cases rest <;> rfl
            · intro d phases times query before
              by_cases headBefore : query ≤ times start
              · simp only [definition73PhasePath, ite_eq_left headBefore]
              · have parentMem : parent ∈ after := by
                  rw [← List.nil_append after, ← tailSplit]
                  exact rest.current_mem_atoms
                simp only [definition73PhasePath, ite_eq_right headBefore]
                exact rest.definition73PhasePath_of_le phases times
                  (before parent parentMem)
          · obtain ⟨upper, initial, atomReader, edgeReader, pathReader⟩ :=
              ih rest tailSplit blockEmpty
            refine ⟨upper, .step serial parentVia initial, ?_, ?_, ?_⟩
            · exact congrArg (List.cons start) atomReader
            · simpa only [edges, List.length_cons, List.take_succ_cons] using
                congrArg (List.cons incoming) edgeReader
            · intro d phases times query before
              by_cases headBefore : query ≤ times start
              · simp only [definition73PhasePath, ite_eq_left headBefore]
              · simp only [definition73PhasePath, ite_eq_right headBefore]
                exact pathReader phases times query before

/-- With literal strict-past and weak-future event inequalities, an actual
prefix path equals the closed original history and then its exact free
continuation. Original phases and real clocks are unchanged. -/
theorem exists_prefix_with_definition73PhasePath_freeContinuation_of_atoms_eq_append
    (walk : M.LineTraversal incoming start top)
    (block after : List M.Atom)
    (split : walk.atoms = block ++ after) (nonempty : block ≠ []) :
    ∃ (upper : M.Edge) (initial : M.LineTraversal incoming start upper),
      initial.atoms = block ∧ initial.edges = walk.edges.take (block.length + 1) ∧
        ∀ {d : ℕ} (phases : Definition73AllEdgePhaseConfiguration d M)
          (times : Definition73RealAtomTimes M) (terminal query : ℝ),
          (∀ atom ∈ block, times atom < terminal) →
          (∀ atom ∈ after, terminal ≤ times atom) →
            initial.definition73PhasePath phases times query =
              if query ≤ terminal then walk.definition73PhasePath phases times query
              else Kinetic.freeTransport (query - terminal)
                (walk.definition73PhasePath phases times terminal) := by
  obtain ⟨upper, initial, atomReader, edgeReader, pathReader⟩ :=
    walk.exists_prefix_with_definition73PhasePath_reader_of_atoms_eq_append
      block after split nonempty
  refine ⟨upper, initial, atomReader, edgeReader, ?_⟩
  intro d phases times terminal query retained omitted
  by_cases before : query ≤ terminal
  · rw [ite_eq_left before]
    symm
    apply pathReader
    intro atom member
    exact before.trans (omitted atom member)
  · rw [ite_eq_right before, pathReader phases times terminal omitted]
    have atTerminal := initial.definition73PhasePath_of_gt_all_atoms phases times terminal
      (by simpa only [atomReader] using retained)
    have atQuery := initial.definition73PhasePath_of_gt_all_atoms phases times query
      (by
        intro atom member
        exact (retained atom (by simpa only [atomReader] using member)).trans
          (lt_of_not_ge before))
    rw [atTerminal, atQuery, ← Kinetic.freeTransport_add]
    congr 1
    ring

end

end Boltzmann.Molecule.RawIncidence.LineTraversal
