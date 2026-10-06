module

public import Boltzmann.Molecule.Definition73AssembledTrajectoryRegularity

/-!
# Actual assembled position continuity for regular C/O data

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8,
equations (7.3)--(7.4) and Remark 7.4(1), printed pages 26--28 and
64--65. The original regular equations give equal physical positions at
each actual serial transition. For a C-atom this is the proved collision
output geometry; for an O-atom the ordered outgoing phases equal the
incoming phases. Actual port exhaustivity and serial-line uniqueness
identify arbitrary recorded transition edges with those presentation ports.

The existing real-time traversal recursion then glues continuously at
each literal event. Its incoming branch convention is unchanged. The
actual all-line trajectory inherits that continuity through its chosen
complete traversal, while every empty line remains literal free transport
of its original bottom phase. All original particles and edge carriers
are retained, including the zero-particle case.

Only the complete regular state and strict parent-time inequalities are
assumed. There is no global C-only, positive-diameter, dimension lower
bound, nonnegative-event, injective-time, supplied join or phase-alignment
premise. This position statement does not claim collision/overlap geometry,
full admissibility, maximal-piece equivalence, an associated reduction,
a prescribed-flow indicator or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

namespace LineTraversal

private theorem serialAt_of_allRegular_presentation_pair
    {atom : M.Atom} {lower upper : M.Port}
    (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

/-- The actual C/O serial join preserves physical position. This local
identity also propagates original spatial bounds along complete line paths. -/
theorem position_join_of_allRegular_serial
    {atom : M.Atom} {lower upper : M.Edge}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (serial : M.SerialAt atom lower upper) :
    (Kinetic.freeTransport (state.2 atom) (state.1 lower)).1 =
      (Kinetic.freeTransport (state.2 atom) (state.1 upper)).1 := by
  have joins :
      (Kinetic.freeTransport (state.2 atom)
          (state.1 (M.portEdge presentation.bottomFirst))).1 =
        (Kinetic.freeTransport (state.2 atom)
          (state.1 (M.portEdge presentation.topFirst))).1 ∧
      (Kinetic.freeTransport (state.2 atom)
          (state.1 (M.portEdge presentation.bottomSecond))).1 =
        (Kinetic.freeTransport (state.2 atom)
          (state.1 (M.portEdge presentation.topSecond))).1 := by
    cases kind : M.atomKind atom with
    | C =>
        have output : presentation.outgoingPhasePair state.1 =
            definition73SerialOutput .C epsilon
              (state.2 atom, presentation.incomingPhasePair state.1) := by
          simpa only [kind] using hregular.2.2
        have geometry := definition73SerialOutput_collision_geometry epsilon
          (state.2 atom, presentation.incomingPhasePair state.1)
        constructor
        · have reader := congrArg (fun pair : PhasePoint d × PhasePoint d ↦
            (Kinetic.freeTransport (state.2 atom) pair.1).1) output
          exact (reader.trans (congrArg Prod.fst geometry.1)).symm
        · have reader := congrArg (fun pair : PhasePoint d × PhasePoint d ↦
            (Kinetic.freeTransport (state.2 atom) pair.2).1) output
          exact (reader.trans (congrArg Prod.fst geometry.2)).symm
    | O =>
        have output : presentation.outgoingPhasePair state.1 =
            presentation.incomingPhasePair state.1 := by
          simpa only [kind, definition73SerialOutput] using hregular.2.2
        exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d ↦
            (Kinetic.freeTransport (state.2 atom) pair.1).1) output.symm,
          congrArg (fun pair : PhasePoint d × PhasePoint d ↦
            (Kinetic.freeTransport (state.2 atom) pair.2).1) output.symm⟩
  rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1 with
    ⟨port, atom_eq, side_eq, edge_eq⟩
  have member := (M.mem_bottomPortsAt atom port).mpr ⟨atom_eq, side_eq⟩
  rcases presentation.bottom_exhaustive port member with first | second
  · have lower_eq : lower = M.portEdge presentation.bottomFirst := by
      rw [← edge_eq, first]
    have edges_eq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lower_eq]) serial
      (serialAt_of_allRegular_presentation_pair presentation.first_serial)
    rw [edges_eq.1, edges_eq.2]
    exact joins.1
  · have lower_eq : lower = M.portEdge presentation.bottomSecond := by
      rw [← edge_eq, second]
    have edges_eq := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge lower) rfl (by rw [lower_eq]) serial
      (serialAt_of_allRegular_presentation_pair presentation.second_serial)
    rw [edges_eq.1, edges_eq.2]
    exact joins.2

/-- Every original serial join preserves physical position for complete
regular C/O data. The real traversal and its incoming branch are unchanged. -/
theorem continuous_position_definition73PhasePath_of_allRegular
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent) :
    Continuous (fun query : ℝ ↦ (walk.definition73PhasePath state.1 state.2 query).1) := by
  induction walk with
  | @finish incoming top atom serial =>
      have join := position_join_of_allRegular_serial hpath (presentations atom)
        epsilon state (hregular atom) serial
      have before : Continuous (fun query : ℝ ↦
          (Kinetic.freeTransport query (state.1 incoming)).1) := by
        unfold Kinetic.freeTransport
        fun_prop
      have after : Continuous (fun query : ℝ ↦
          (Kinetic.freeTransport query (state.1 top)).1) := by
        unfold Kinetic.freeTransport
        fun_prop
      have glued :=
        before.if_le after continuous_id continuous_const (by
          intro query at_event
          change query = state.2 atom at at_event
          subst query
          exact join)
      apply glued.congr
      intro query
      by_cases before_event : query ≤ state.2 atom
      · simp only [definition73PhasePath, id_eq, ite_eq_left before_event]
      · simp only [definition73PhasePath, id_eq, ite_eq_right before_event]
  | @step incoming bond top child parent serial parentVia rest ih =>
      have join := position_join_of_allRegular_serial hpath (presentations child)
        epsilon state (hregular child) serial
      have before : Continuous (fun query : ℝ ↦
          (Kinetic.freeTransport query (state.1 incoming)).1) := by
        unfold Kinetic.freeTransport
        fun_prop
      have glued :=
        before.if_le ih continuous_id continuous_const (by
          intro query at_event
          change query = state.2 child at at_event
          subst query
          rw [rest.definition73PhasePath_of_le state.1 state.2
            (horder parent child ⟨bond, parentVia⟩).le]
          exact join)
      apply glued.congr
      intro query
      by_cases before_event : query ≤ state.2 child
      · simp only [definition73PhasePath, id_eq, ite_eq_left before_event]
      · simp only [definition73PhasePath, id_eq, ite_eq_right before_event]

end LineTraversal

namespace LinePathWellFormed

/-- Every actual assembled particle has continuous position for complete
regular C/O data. Empty lines use their original free-transport phase. -/
theorem continuous_position_definition73AssembledTrajectory_of_allRegular
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (particle : Fin M.lineCount) :
    Continuous (trajectoryPosition
      (hpath.definition73AssembledTrajectory labels state.1 state.2) particle) := by
  obtain ⟨line, rfl⟩ := labels.surjective particle
  change Continuous (fun query : ℝ≥0 ↦
    (hpath.definition73AssembledTrajectory labels state.1 state.2 query (labels line)).1)
  simp_rw [hpath.definition73AssembledTrajectory_line]
  by_cases empty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · simp only [definition73LinePhasePath, dite_eq_left empty, Kinetic.freeTransport]
    fun_prop
  · have continuous_walk :=
      (hpath.definition73CertifiedLineTraversal line empty).2.1.continuous_position_definition73PhasePath_of_allRegular
        hpath presentations epsilon state hregular horder
    simp only [definition73LinePhasePath, dite_eq_right empty]
    exact continuous_walk.comp NNReal.continuous_coe

end LinePathWellFormed

end

end Boltzmann.Molecule.RawIncidence
