module

public import Boltzmann.Molecule.Cutting.Section15WeakGoodness

/-!
# Exact geometric meaning of the weak-degeneracy marks

On any point in a selected cell, its derived Y1 consists exactly of atoms
involved in an original distinct-edge velocity test or an internal adjacent
time test. The witnesses of each selected test remain fixed throughout the
cell. In the all-C setting of Section 15 the original bond adjacency equals
ov-adjacency; this last source identification is proved separately below.
Empty inconsistent profiles are allowed as zero input branches, not assumed
to be physically realizable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

theorem section15WeakCell_marked_iff (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {d : ℕ} {epsilon : ℝ}
    {profile : M.Section15WeakTest orientation A → Bool}
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (hz : z ∈ M.section15WeakCell orientation d epsilon profile)
    {a : M.Atom} (ha : a ∈ A) :
    a ∈ M.section15WeakMarks orientation profile ↔
      (∃ p q : M.Port, M.portAtom p = a ∧ M.portAtom q = a ∧
        M.portEdge p ≠ M.portEdge q ∧
        dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 ≤ initialLinkFarFactor d epsilon) ∨
      (∃ b ∈ A, M.BondAdjacent a b ∧ |z.2 a - z.2 b| ≤ initialLinkFarFactor d epsilon) := by
  constructor
  · intro marked
    obtain ⟨test, selected, involved⟩ := (M.mem_section15WeakMarks orientation profile a).mp marked
    have holds := (M.section15WeakCell_test_iff orientation hz test).mpr selected
    cases test with
    | inl pair =>
      have atom : a = pair.1.val := Finset.mem_singleton.mp involved
      exact Or.inl ⟨pair.2.1.val, pair.2.2.val,
        ((M.mem_portsAtAtom _ _).mp pair.2.1.property).trans atom.symm,
        ((M.mem_portsAtAtom _ _).mp pair.2.2.property).trans atom.symm, holds⟩
    | inr bond =>
      have endpoints := (M.mem_bondsWithin orientation A bond.val).mp bond.property
      change a ∈ {orientation.parentAtom bond.val, orientation.childAtom bond.val} at involved
      change |z.2 (orientation.parentAtom bond.val) - z.2 (orientation.childAtom bond.val)| ≤ _ at holds
      rcases Finset.mem_insert.mp involved with parent | child
      · subst a
        refine Or.inr ⟨orientation.childAtom bond.val, endpoints.2, ?_, holds⟩
        exact (M.section15_bondAdjacent_iff_exists_endpoints orientation _ _).mpr
          ⟨bond.val, Or.inl ⟨rfl, rfl⟩⟩
      · have child' := Finset.mem_singleton.mp child
        subst a
        refine Or.inr ⟨orientation.parentAtom bond.val, endpoints.1, ?_, ?_⟩
        · exact (M.section15_bondAdjacent_iff_exists_endpoints orientation _ _).mpr
            ⟨bond.val, Or.inr ⟨rfl, rfl⟩⟩
        · simpa only [abs_sub_comm] using holds
  · rintro (⟨p, q, hp, hq, different, close⟩ | ⟨b, hb, adjacent, close⟩)
    · by_contra unmarked
      exact (not_lt_of_ge close) (M.section15WeakCell_unmarked_velocity
        orientation ha unmarked hp hq different hz)
    · by_contra unmarked
      exact (not_lt_of_ge close) (M.section15WeakCell_unmarked_time
        orientation ha hb unmarked adjacent hz)

/-- The bond-indexed tests are exactly the source ov-adjacent tests in
the all-C setting, with no simple-graph or particle-label replacement. -/
theorem section15WeakCell_marked_iff_ov (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {A : Finset M.Atom} {d : ℕ} {epsilon : ℝ}
    {profile : M.Section15WeakTest orientation A → Bool}
    {z : Definition73AllEdgeRealAssociatedVariables d M}
    (hz : z ∈ M.section15WeakCell orientation d epsilon profile)
    {a : M.Atom} (ha : a ∈ A) :
    a ∈ M.section15WeakMarks orientation profile ↔
      (∃ p q : M.Port, M.portAtom p = a ∧ M.portAtom q = a ∧
        M.portEdge p ≠ M.portEdge q ∧
        dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 ≤ initialLinkFarFactor d epsilon) ∨
      (∃ b ∈ A, M.OvAdjacent a b ∧ |z.2 a - z.2 b| ≤ initialLinkFarFactor d epsilon) := by
  simpa only [OvAdjacent, BondAdjacent, M.toy_ovParent_iff_parent path allC] using
    M.section15WeakCell_marked_iff orientation hz ha

/-- A selected atom has one fixed test witness valid throughout the
entire cell, rather than a witness chosen anew at each phase point. -/
theorem section15WeakMarks_uniform_test (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15WeakTest orientation A → Bool) {a : M.Atom}
    (marked : a ∈ M.section15WeakMarks orientation profile) :
    ∃ test : M.Section15WeakTest orientation A,
      a ∈ M.section15WeakTestAtoms orientation test ∧
        ∀ z ∈ M.section15WeakCell orientation d epsilon profile,
          M.section15WeakTestHolds orientation d epsilon test z := by
  obtain ⟨test, selected, involved⟩ := (M.mem_section15WeakMarks orientation profile a).mp marked
  exact ⟨test, involved, fun _ hz =>
    (M.section15WeakCell_test_iff orientation hz test).mpr selected⟩

end
end Boltzmann.Molecule.RawIncidence
