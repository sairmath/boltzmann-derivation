module

public import Boltzmann.Molecule.Definition73LineTraversalPhasePath

/-!
# Section 14: actual line displacement under the paper's cutoffs

The actual regular C/O serial output preserves position at each event.
The literal original line traversal then bounds endpoint displacement
by the actual number of visited atoms, original clock bound and velocity
cutoff. Empty lines remain present. No spatial-support or phase-alignment
identity is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem serialAt_of_presentation_pair {atom : M.Atom} {lower upper : M.Port}
    (hserial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge hserial.1, ?_, hserial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp hserial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp hserial.2.1).2, rfl⟩

theorem section14_position_join_of_regular_serial {atom : M.Atom} {lower upper : M.Edge}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (hserial : M.SerialAt atom lower upper) :
    (Kinetic.freeTransport (state.2 atom) (state.1 lower)).1 =
      (Kinetic.freeTransport (state.2 atom) (state.1 upper)).1 := by
  have houtput : presentation.outgoingPhasePair state.1 =
      definition73SerialOutput (M.atomKind atom) epsilon
        (state.2 atom, presentation.incomingPhasePair state.1) := hregular.2.2
  have hgeometry :
      (Kinetic.freeTransport (state.2 atom)
        (definition73SerialOutput (M.atomKind atom) epsilon (state.2 atom, presentation.incomingPhasePair state.1)).1).1 =
          (Kinetic.freeTransport (state.2 atom) (presentation.incomingPhasePair state.1).1).1 ∧
      (Kinetic.freeTransport (state.2 atom)
        (definition73SerialOutput (M.atomKind atom) epsilon (state.2 atom, presentation.incomingPhasePair state.1)).2).1 =
          (Kinetic.freeTransport (state.2 atom) (presentation.incomingPhasePair state.1).2).1 := by
    cases kind : M.atomKind atom with
    | C =>
        have geometry := definition73SerialOutput_collision_geometry epsilon
          (state.2 atom, presentation.incomingPhasePair state.1)
        have first := congrArg (fun phase : PhasePoint d => phase.1) geometry.1
        have second := congrArg (fun phase : PhasePoint d => phase.1) geometry.2
        exact ⟨first, second⟩
    | O => exact ⟨rfl, rfl⟩
  have hfirst : (Kinetic.freeTransport (state.2 atom)
        (state.1 (M.portEdge presentation.bottomFirst))).1 =
      (Kinetic.freeTransport (state.2 atom)
        (state.1 (M.portEdge presentation.topFirst))).1 := by
    have hread := congrArg (fun pair : PhasePoint d × PhasePoint d ↦
      (Kinetic.freeTransport (state.2 atom) pair.1).1) houtput
    exact (hread.trans hgeometry.1).symm
  have hsecond : (Kinetic.freeTransport (state.2 atom)
        (state.1 (M.portEdge presentation.bottomSecond))).1 =
      (Kinetic.freeTransport (state.2 atom)
        (state.1 (M.portEdge presentation.topSecond))).1 := by
    have hread := congrArg (fun pair : PhasePoint d × PhasePoint d ↦
      (Kinetic.freeTransport (state.2 atom) pair.2).1) houtput
    exact (hread.trans hgeometry.2).symm
  rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp hserial.1 with
    ⟨port, hatom, hside, hedge⟩
  have hport := (M.mem_bottomPortsAt atom port).mpr ⟨hatom, hside⟩
  rcases presentation.bottom_exhaustive port hport with hport | hport
  · have hlower : lower = M.portEdge presentation.bottomFirst := by rw [← hedge, hport]
    have heq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [hlower]) hserial
      (serialAt_of_presentation_pair presentation.first_serial)
    rw [heq.1, heq.2]
    exact hfirst
  · have hlower : lower = M.portEdge presentation.bottomSecond := by rw [← hedge, hport]
    have heq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [hlower]) hserial
      (serialAt_of_presentation_pair presentation.second_serial)
    rw [heq.1, heq.2]
    exact hsecond

/-- The existing one-event position bound, also used to localize every
original edge before the Section 14 cut-subcase estimates. -/
theorem section14_serial_position_displacement
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    {T R : ℝ} (timeNonnegative : 0 ≤ T)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (times : ∀ atom, |state.2 atom| ≤ T) (velocities : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    {atom : M.Atom} {lower upper : M.Edge} (serial : M.SerialAt atom lower upper) :
    ‖(state.1 upper).1 - (state.1 lower).1‖ ≤ 2 * T * R := by
  have join := section14_position_join_of_regular_serial path (presentations atom) epsilon state (regular atom) serial
  change (state.1 lower).1 + state.2 atom • (state.1 lower).2 =
    (state.1 upper).1 + state.2 atom • (state.1 upper).2 at join
  have displacement : (state.1 upper).1 - (state.1 lower).1 =
      state.2 atom • ((state.1 lower).2 - (state.1 upper).2) := by
    calc
      _ = ((state.1 upper).1 + state.2 atom • (state.1 upper).2) -
          (state.1 lower).1 - state.2 atom • (state.1 upper).2 := by abel
      _ = ((state.1 lower).1 + state.2 atom • (state.1 lower).2) -
          (state.1 lower).1 - state.2 atom • (state.1 upper).2 :=
        congrArg (fun position : Position d => position - (state.1 lower).1 - state.2 atom • (state.1 upper).2) join.symm
      _ = _ := by rw [smul_sub]; abel
  rw [displacement, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ T * (R + R) := mul_le_mul (times atom)
      ((norm_sub_le _ _).trans (add_le_add (velocities lower) (velocities upper))) (norm_nonneg _) timeNonnegative
    _ = _ := by ring

private theorem walk_displacement
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    {T R : ℝ} (timeNonnegative : 0 ≤ T)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (times : ∀ atom, |state.2 atom| ≤ T) (velocities : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    {incoming top : M.Edge} {start : M.Atom} (walk : M.LineTraversal incoming start top) :
    ‖(state.1 top).1 - (state.1 incoming).1‖ ≤ (walk.atoms.length : ℝ) * (2 * T * R) := by
  induction walk with
  | finish serial =>
      simpa only [RawIncidence.LineTraversal.atoms, List.length_singleton, Nat.cast_one, one_mul] using
        section14_serial_position_displacement path presentations epsilon state timeNonnegative regular times velocities serial
  | @step incoming bond top child parent serial parentVia rest ih =>
      calc
        _ ≤ ‖(state.1 top).1 - (state.1 bond).1‖ + ‖(state.1 bond).1 - (state.1 incoming).1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (rest.atoms.length : ℝ) * (2 * T * R) + 2 * T * R :=
          add_le_add ih (section14_serial_position_displacement path presentations epsilon state timeNonnegative regular times velocities serial)
        _ = _ := by simp only [RawIncidence.LineTraversal.atoms, List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Every original line, including empty ones, has the actual endpoint
position bound from the literal atom/time/velocity cutoffs. -/
theorem section14_line_endpoint_displacement
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    {T R : ℝ} (timeNonnegative : 0 ≤ T) (radiusNonnegative : 0 ≤ R)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (times : ∀ atom, |state.2 atom| ≤ T) (velocities : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    (line : M.Line) :
    ‖(state.1 (path.lineEnds.topEndOf line).1).1 - (state.1 (path.lineEnds.bottomEndOf line).1).1‖ ≤
      (M.atomCount : ℝ) * (2 * T * R) := by
  rcases path.formsPath line with empty | nonempty
  · rw [path.topEndOf_eq_bottomEndOf_of_bottom_emptyEnd line empty.1, sub_self, norm_zero]
    positivity
  · obtain ⟨start, walk, _, nodup, _⟩ := nonempty.2.2
    have count : walk.atoms.length ≤ M.atomCount := by
      rw [← List.toFinset_card_of_nodup nodup]
      simpa only [Identity.card] using Finset.card_le_univ walk.atoms.toFinset
    exact (walk_displacement path presentations epsilon state timeNonnegative regular times velocities walk).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity))

/-- Free transport of the original top adds only the actual root velocity
term; this is the displacement used for the localized output Bol norm. -/
theorem section14_transported_line_displacement
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    {T R : ℝ} (timeNonnegative : 0 ≤ T) (radiusNonnegative : 0 ≤ R)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (times : ∀ atom, |state.2 atom| ≤ T) (velocities : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    (line : M.Line) (query : ℝ) :
    ‖(Kinetic.freeTransport query (state.1 (path.lineEnds.topEndOf line).1)).1 -
      (state.1 (path.lineEnds.bottomEndOf line).1).1‖ ≤ (2 * T * M.atomCount + |query|) * R := by
  let top := (path.lineEnds.topEndOf line).1
  let bottom := (path.lineEnds.bottomEndOf line).1
  change ‖(state.1 top).1 + query • (state.1 top).2 - (state.1 bottom).1‖ ≤ _
  calc
    _ ≤ ‖(state.1 top).1 - (state.1 bottom).1‖ + ‖query • (state.1 top).2‖ := by
      simpa only [add_sub_right_comm] using norm_add_le ((state.1 top).1 - (state.1 bottom).1) (query • (state.1 top).2)
    _ ≤ (M.atomCount : ℝ) * (2 * T * R) + |query| * R := add_le_add
      (section14_line_endpoint_displacement path presentations epsilon state timeNonnegative radiusNonnegative regular times velocities line)
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (velocities top) (abs_nonneg query))
    _ = _ := by ring

end

end Boltzmann.Molecule
