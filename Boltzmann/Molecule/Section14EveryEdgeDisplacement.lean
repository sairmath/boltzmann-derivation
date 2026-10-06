module

public import Boltzmann.Molecule.Section14LineDisplacement

/-!
# Every original edge inherits its own line's bottom-cell localization

Section 14.3 needs spatial support for the actual cut-subcase tests. The
existing serial event displacement, summed along the same certified
original line, bounds every intermediate edge as well as both endpoints.
The center is the bottom cell of that edge's literal original line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem walk_edge_displacement
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    {T R : ℝ} (timeNonnegative : 0 ≤ T) (radiusNonnegative : 0 ≤ R)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (times : ∀ atom, |state.2 atom| ≤ T) (velocities : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    {incoming top : M.Edge} {start : M.Atom} (walk : M.LineTraversal incoming start top)
    (edge : M.Edge) (member : edge ∈ walk.edges) :
    ‖(state.1 edge).1 - (state.1 incoming).1‖ ≤ (walk.atoms.length : ℝ) * (2 * T * R) := by
  induction walk with
  | finish serial =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · simp only [sub_self, norm_zero]
        positivity
      · simpa only [RawIncidence.LineTraversal.atoms, List.length_singleton, Nat.cast_one, one_mul] using
          section14_serial_position_displacement path presentations epsilon state timeNonnegative regular times velocities serial
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons] at member
      rcases member with rfl | member
      · simp only [sub_self, norm_zero]
        positivity
      · calc
          _ ≤ ‖(state.1 edge).1 - (state.1 bond).1‖ + ‖(state.1 bond).1 - (state.1 incoming).1‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (rest.atoms.length : ℝ) * (2 * T * R) + 2 * T * R :=
            add_le_add (ih member)
              (section14_serial_position_displacement path presentations epsilon state timeNonnegative regular times velocities serial)
          _ = _ := by
            simp only [RawIncidence.LineTraversal.atoms, List.length_cons, Nat.cast_add, Nat.cast_one]
            ring

/-- The original all-edge position bound required by the localized
terminal tests follows from actual contact and the certified line path. -/
theorem section14_every_edge_bottom_displacement
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    {T R : ℝ} (timeNonnegative : 0 ≤ T) (radiusNonnegative : 0 ≤ R)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (times : ∀ atom, |state.2 atom| ≤ T) (velocities : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    (edge : M.Edge) :
    ‖(state.1 edge).1 - (state.1 (path.lineEnds.bottomEndOf (M.lineOfEdge edge)).1).1‖ ≤
      (M.atomCount : ℝ) * (2 * T * R) := by
  have owned : edge ∈ M.edgesOfLine (M.lineOfEdge edge) := (M.mem_edgesOfLine _ _).mpr rfl
  rcases path.formsPath (M.lineOfEdge edge) with empty | nonempty
  · rw [empty.2] at owned
    have same := Finset.mem_singleton.mp owned
    rw [congrArg (fun e => (state.1 e).1) same, sub_self, norm_zero]
    positivity
  · obtain ⟨start, walk, _, nodup, edges⟩ := nonempty.2.2
    have member : edge ∈ walk.edges := List.mem_toFinset.mp (edges.symm ▸ owned)
    have count : walk.atoms.length ≤ M.atomCount := by
      rw [← List.toFinset_card_of_nodup nodup]
      simpa only [Identity.card] using Finset.card_le_univ walk.atoms.toFinset
    exact (walk_edge_displacement path presentations epsilon state timeNonnegative radiusNonnegative
      regular times velocities walk edge member).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity))

end
end Boltzmann.Molecule
