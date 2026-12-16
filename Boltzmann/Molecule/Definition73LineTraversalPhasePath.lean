module

public import Boltzmann.Molecule.Definition73RegularContactSupport
public import Boltzmann.Molecule.LineTraversalAtomOrder

/-!
# Literal free-transport paths along original particle-line traversals

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8,
Remark 7.4(1), and equations (7.3), (7.15), printed pages 26--28 and
64--67. Structural recursion follows the actual serial edges and parent
bonds. The original real atom times and virtual edge phases are retained;
the branch at an event is incoming, including at time zero after restriction
to the nonnegative axis.

The head right germ uses the actual strict parent-time inequality. Position
continuity is derived from a complete regular C-state: arbitrary recorded
serial edges are identified with the literal presentation ports using line
path uniqueness, and the actual C output formula supplies their common
position. No join, phase alignment, trajectory, admissibility, flow or
maximal-piece equivalence is assumed. This is a single traversed line, not
yet an assembled particle configuration or topological reduction. Empty
lines remain a separate singleton-edge case. No time-domain, measure,
physical-indicator or Proposition 7.5 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

open Classical Filter Set
open scoped Topology NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Actual edge-by-edge free transport, with the incoming event value. -/
def definition73PhasePath {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) : ℝ → PhasePoint d :=
  match walk with
  | .finish _ => fun query ↦
      if query ≤ times start then Kinetic.freeTransport query (phases incoming)
      else Kinetic.freeTransport query (phases top)
  | @LineTraversal.step _ incoming _ _ child _ _ _ rest => fun query ↦
      if query ≤ times child then Kinetic.freeTransport query (phases incoming)
      else rest.definition73PhasePath phases times query

/-- The actual first outgoing edge, a bond or the terminal top edge. -/
def headUpperEdge {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) : M.Edge :=
  match walk with
  | .finish _ => top
  | @LineTraversal.step _ _ bond _ _ _ _ _ _ => bond

/-- The selected head edge carries its original serial-incidence witness. -/
theorem headUpperEdge_serial {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) :
    M.SerialAt start incoming walk.headUpperEdge := by
  cases walk with
  | finish serial => exact serial
  | step serial _ _ => exact serial

/-- The complete incoming half-line, not merely a one-sided limit. -/
theorem definition73PhasePath_of_le {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) {query : ℝ}
    (hquery : query ≤ times start) :
    walk.definition73PhasePath phases times query =
      Kinetic.freeTransport query (phases incoming) := by
  cases walk <;> simp only [definition73PhasePath, ite_eq_left hquery]

/-- Before the next actual parent event, the outgoing head edge is read
literally. No contact equation is needed for this exact local path reader. -/
theorem definition73PhasePath_right_germ {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent) :
    walk.definition73PhasePath phases times =ᶠ[𝓝[>] (times start)]
      (fun query ↦ Kinetic.freeTransport query (phases walk.headUpperEdge)) := by
  cases walk with
  | finish serial =>
      filter_upwards [self_mem_nhdsWithin] with query hquery
      change times _ < query at hquery
      simp only [definition73PhasePath, headUpperEdge, ite_eq_right (not_le_of_gt hquery)]
  | @step incoming bond top child parent serial parentVia rest =>
      have hbefore := horder parent start ⟨bond, parentVia⟩
      filter_upwards [self_mem_nhdsWithin,
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Iio_mem_nhds hbefore)] with query hquery hparent
      change times start < query at hquery
      change query < times parent at hparent
      simp only [definition73PhasePath, headUpperEdge, ite_eq_right (not_le_of_gt hquery)]
      exact rest.definition73PhasePath_of_le phases times hparent.le

/-- The genuine outgoing phase limit on the literal real event clock. -/
theorem definition73PhasePath_tendsto_right {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent) :
    Tendsto (walk.definition73PhasePath phases times) (𝓝[>] (times start))
      (𝓝 (Kinetic.freeTransport (times start) (phases walk.headUpperEdge))) := by
  have hcontinuous : Continuous (fun query : ℝ ↦
      Kinetic.freeTransport query (phases walk.headUpperEdge)) := by
    unfold Kinetic.freeTransport
    fun_prop
  exact hcontinuous.continuousAt.continuousWithinAt.tendsto.congr'
    (walk.definition73PhasePath_right_germ phases times horder).symm

private theorem serialAt_of_presentation_pair {atom : M.Atom} {lower upper : M.Port}
    (hserial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge hserial.1, ?_, hserial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp hserial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp hserial.2.1).2, rfl⟩

private theorem position_join_of_regular_serial {atom : M.Atom} {lower upper : M.Edge}
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hC : M.atomKind atom = .C)
    (hregular : state ∈ presentation.definition73RegularContactStateSet epsilon)
    (hserial : M.SerialAt atom lower upper) :
    (Kinetic.freeTransport (state.2 atom) (state.1 lower)).1 =
      (Kinetic.freeTransport (state.2 atom) (state.1 upper)).1 := by
  have houtput : presentation.outgoingPhasePair state.1 =
      definition73SerialOutput .C epsilon
        (state.2 atom, presentation.incomingPhasePair state.1) := by
    simpa only [hC] using hregular.2.2
  have hgeometry := definition73SerialOutput_collision_geometry epsilon
    (state.2 atom, presentation.incomingPhasePair state.1)
  have hfirst : (Kinetic.freeTransport (state.2 atom)
        (state.1 (M.portEdge presentation.bottomFirst))).1 =
      (Kinetic.freeTransport (state.2 atom)
        (state.1 (M.portEdge presentation.topFirst))).1 := by
    have hread := congrArg (fun pair : PhasePoint d × PhasePoint d ↦
      (Kinetic.freeTransport (state.2 atom) pair.1).1) houtput
    exact (hread.trans (congrArg Prod.fst hgeometry.1)).symm
  have hsecond : (Kinetic.freeTransport (state.2 atom)
        (state.1 (M.portEdge presentation.bottomSecond))).1 =
      (Kinetic.freeTransport (state.2 atom)
        (state.1 (M.portEdge presentation.topSecond))).1 := by
    have hread := congrArg (fun pair : PhasePoint d × PhasePoint d ↦
      (Kinetic.freeTransport (state.2 atom) pair.2).1) houtput
    exact (hread.trans (congrArg Prod.fst hgeometry.2)).symm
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

/-- All joins of the recursively constructed path preserve position, derived
from the original complete regular C-state and actual serial-edge identities. -/
theorem continuous_position_definition73PhasePath_of_regular
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hC : M.IsCMolecule)
    (hregular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent) :
    Continuous (fun query : ℝ ↦ (walk.definition73PhasePath state.1 state.2 query).1) := by
  induction walk with
  | @finish incoming top atom serial =>
      have hjoin := position_join_of_regular_serial hpath (presentations atom)
        epsilon state (hC atom) (hregular atom) serial
      have hbefore : Continuous (fun query : ℝ ↦
          (Kinetic.freeTransport query (state.1 incoming)).1) := by
        unfold Kinetic.freeTransport
        fun_prop
      have hafter : Continuous (fun query : ℝ ↦
          (Kinetic.freeTransport query (state.1 top)).1) := by
        unfold Kinetic.freeTransport
        fun_prop
      have hglued :=
        hbefore.if_le hafter continuous_id continuous_const (by
          intro query hquery
          change query = state.2 atom at hquery
          subst query
          exact hjoin)
      apply hglued.congr
      intro query
      by_cases hquery : query ≤ state.2 atom
      · simp only [definition73PhasePath, id_eq, ite_eq_left hquery]
      · simp only [definition73PhasePath, id_eq, ite_eq_right hquery]
  | @step incoming bond top child parent serial parentVia rest ih =>
      have hjoin := position_join_of_regular_serial hpath (presentations child)
        epsilon state (hC child) (hregular child) serial
      have hbefore : Continuous (fun query : ℝ ↦
          (Kinetic.freeTransport query (state.1 incoming)).1) := by
        unfold Kinetic.freeTransport
        fun_prop
      have hglued :=
        hbefore.if_le ih continuous_id continuous_const (by
          intro query hquery
          change query = state.2 child at hquery
          subst query
          rw [rest.definition73PhasePath_of_le state.1 state.2
            (horder parent child ⟨bond, parentVia⟩).le]
          exact hjoin)
      apply hglued.congr
      intro query
      by_cases hquery : query ≤ state.2 child
      · simp only [definition73PhasePath, id_eq, ite_eq_left hquery]
      · simp only [definition73PhasePath, id_eq, ite_eq_right hquery]

/-- Literal restriction to physical nonnegative time reads the same incoming
edge and the same real event time; no truncation or clock shift is applied. -/
theorem definition73PhasePath_nonnegative_of_le
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0)
    (hquery : (query : ℝ) ≤ times start) :
    walk.definition73PhasePath phases times (query : ℝ) =
      Kinetic.freeTransport (query : ℝ) (phases incoming) :=
  walk.definition73PhasePath_of_le phases times hquery

/-- The right germ survives the literal nonnegative-axis restriction,
including an event at zero. Nonnegativity only locates that real event. -/
theorem definition73PhasePath_nonnegative_tendsto_right
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (hzero : 0 ≤ times start)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent) :
    Tendsto (fun query : ℝ≥0 ↦ walk.definition73PhasePath phases times (query : ℝ))
      (𝓝[>] (⟨times start, hzero⟩ : ℝ≥0))
      (𝓝 (Kinetic.freeTransport (times start) (phases walk.headUpperEdge))) := by
  have hcoe : Tendsto (fun query : ℝ≥0 ↦ (query : ℝ))
      (𝓝[>] (⟨times start, hzero⟩ : ℝ≥0)) (𝓝[>] (times start)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with query hquery
    exact hquery
  exact (walk.definition73PhasePath_tendsto_right phases times horder).comp hcoe

end

end Boltzmann.Molecule.RawIncidence.LineTraversal
