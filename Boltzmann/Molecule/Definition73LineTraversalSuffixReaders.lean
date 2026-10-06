module

public import Boltzmann.Molecule.Definition73LineTraversalPhasePath
public import Boltzmann.Molecule.LineTraversalRestriction

/-!
# Exact phase-path readers after a recorded atom prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(2), Definitions 3.7--3.8,
and Remark 7.4(1), printed pages 26--28 and 64--67.
Removing a literal atom prefix yields a genuine suffix on the same original
edge identities. At every real query strictly after all removed events,
the original recursively assembled phase path equals the suffix path.
The suffix and exact edge slice are constructed together with this reader;
no functional correspondence or phase alignment is assumed.

Past every listed event the path is literally free transport of the
original top-edge phase. Arbitrary real times and queries are retained.
Neither result requires time ordering, regular contact, atom kind, nodup,
or nonnegative times. They do not claim maximality, a window-preserving
piece equivalence, a topological reduction, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

noncomputable section

variable {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}

/-- Actual suffix extraction preserves the entire path after all removed
events, uniformly in the original phases, real clocks, and real query. -/
theorem exists_suffix_with_definition73PhasePath_reader_of_atoms_eq_append
    (walk : M.LineTraversal incoming start top)
    (before remaining : List M.Atom)
    (split : walk.atoms = before ++ remaining) (nonempty : remaining ≠ []) :
    ∃ (lower : M.Edge) (first : M.Atom)
        (suffix : M.LineTraversal lower first top),
      suffix.atoms = remaining ∧ suffix.edges = walk.edges.drop before.length ∧
        ∀ {d : ℕ} (phases : Definition73AllEdgePhaseConfiguration d M)
          (times : Definition73RealAtomTimes M) (query : ℝ),
          (∀ atom ∈ before, times atom < query) →
            walk.definition73PhasePath phases times query =
              suffix.definition73PhasePath phases times query := by
  induction before generalizing incoming start with
  | nil =>
      refine ⟨incoming, start, walk, ?_, ?_, ?_⟩
      · simpa only [List.nil_append] using split
      · simp only [List.length_nil, List.drop_zero]
      · intro d phases times query _
        rfl
  | cons first before ih =>
      cases walk with
      | finish serial =>
          have lengths := congrArg List.length split
          have positive := List.length_pos_iff.mpr nonempty
          simp only [atoms, List.length_append, List.length_cons, List.length_nil] at lengths
          omega
      | @step incoming bond top child parent serial parentVia rest =>
          have firstEq : start = first := (List.cons.inj split).1
          have tailSplit : rest.atoms = before ++ remaining := (List.cons.inj split).2
          obtain ⟨lower, initial, suffix, hatoms, hedges, reader⟩ := ih rest tailSplit
          refine ⟨lower, initial, suffix, hatoms, ?_, ?_⟩
          · simpa only [edges, List.length_cons, List.drop_succ_cons] using hedges
          · intro d phases times query after
            have hstart : times start < query := by
              apply after start
              simp only [List.mem_cons, firstEq, true_or]
            simp only [definition73PhasePath, ite_eq_right (not_le_of_gt hstart)]
            apply reader phases times query
            intro atom member
            exact after atom (List.mem_cons_of_mem first member)

/-- After all original recorded events, the exact top-edge virtual phase
generates the complete remaining real-time path by free transport. -/
theorem definition73PhasePath_of_gt_all_atoms
    (walk : M.LineTraversal incoming start top)
    {d : ℕ} (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (query : ℝ)
    (after : ∀ atom ∈ walk.atoms, times atom < query) :
    walk.definition73PhasePath phases times query =
      Kinetic.freeTransport query (phases top) := by
  induction walk with
  | @finish incoming top atom serial =>
      have hstart := after atom (by simp only [atoms, List.mem_singleton])
      simp only [definition73PhasePath, ite_eq_right (not_le_of_gt hstart)]
  | @step incoming bond top child parent serial parentVia rest ih =>
      have hstart := after child (by simp only [atoms, List.mem_cons, true_or])
      simp only [definition73PhasePath, ite_eq_right (not_le_of_gt hstart)]
      apply ih
      intro atom member
      exact after atom (List.mem_cons_of_mem child member)

end

end Boltzmann.Molecule.RawIncidence.LineTraversal
