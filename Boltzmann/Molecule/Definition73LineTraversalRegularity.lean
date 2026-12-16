module

public import Boltzmann.Molecule.Definition73LineTraversalPhasePath
public import Boltzmann.HardSphere.FreeFlightVirtualPhase

/-!
# Left continuity and actual free-flight pieces of a traversed line

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8 and
Remark 7.4(1), printed pages 26--28 and 64--65. The original recursively
constructed path is restricted by the literal coercion from nonnegative
to real time. Its single coordinate is written as a Fin 1 trajectory only
to state the existing particle predicates; this is not a relabeling or a
construction of the molecule's full particle configuration.

Incoming values at each branch give velocity left continuity. The original
finite traversal atom list supplies a finite set of actual real event times;
its preimage on the nonnegative axis is a finite breakpoint set. Negative
times are not clamped to zero. Every interval avoiding those actual times
has a literal free-transport phase, proved by structural recursion.

These two regularity facts need no contact or ordering premise. They apply
in particular to the complete regular C-states used in the preceding file.
Strict parent ordering remains necessary for that file's right-germ and
position-continuity results and is not silently discarded there. We do not
claim any velocity jump, collision realization, whole-trajectory
admissibility, maximal piece, topological reduction or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

open Classical Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem velocity_left_splice (phase : PhasePoint d) (cutoff : ℝ)
    (after : ℝ → PhasePoint d)
    (hafter : ∀ query : ℝ,
      ContinuousWithinAt (fun realTime ↦ (after realTime).2) (Iic query) query) :
    ∀ query : ℝ, ContinuousWithinAt
      (fun realTime ↦
        (if realTime ≤ cutoff then Kinetic.freeTransport realTime phase else after realTime).2)
      (Iic query) query := by
  intro query
  by_cases hquery : query ≤ cutoff
  · apply (continuousWithinAt_const : ContinuousWithinAt
      (fun _ : ℝ ↦ phase.2) (Iic query) query).congr
    · intro realTime htime
      change realTime ≤ query at htime
      simp only [ite_eq_left (htime.trans hquery), Kinetic.freeTransport]
    · simp only [ite_eq_left hquery, Kinetic.freeTransport]
  · apply (hafter query).congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Ioi_mem_nhds (lt_of_not_ge hquery))] with realTime htime
      change cutoff < realTime at htime
      simp only [ite_eq_right (not_le_of_gt htime)]
    · simp only [ite_eq_right hquery]

private theorem velocity_left_real {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) :
    ∀ query : ℝ, ContinuousWithinAt
      (fun realTime ↦ (walk.definition73PhasePath phases times realTime).2)
      (Iic query) query := by
  induction walk with
  | @finish incoming top atom serial =>
      simpa only [definition73PhasePath] using
        velocity_left_splice (phases incoming) (times atom)
          (fun realTime ↦ Kinetic.freeTransport realTime (phases top))
          (fun _ ↦ continuousWithinAt_const)
  | @step incoming bond top child parent serial parentVia rest ih =>
      simpa only [definition73PhasePath] using
        velocity_left_splice (phases incoming) (times child)
          (rest.definition73PhasePath phases times) ih

private theorem freeTransport_on_interval {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (lower upper : ℝ)
    (havoid : ∀ atom ∈ walk.atoms, times atom ∉ Ioo lower upper) :
    ∃ phase : PhasePoint d,
      EqOn (walk.definition73PhasePath phases times)
        (fun query ↦ Kinetic.freeTransport query phase) (Ioo lower upper) := by
  induction walk generalizing lower upper with
  | @finish incoming top atom serial =>
      have hnot := havoid atom (by simp)
      have hside : upper ≤ times atom ∨ times atom ≤ lower := by
        by_cases hupper : upper ≤ times atom
        · exact Or.inl hupper
        · exact Or.inr (le_of_not_gt fun hlower ↦ hnot ⟨hlower, lt_of_not_ge hupper⟩)
      rcases hside with hbefore | hafter
      · refine ⟨phases incoming, ?_⟩
        intro query hquery
        simp only [definition73PhasePath, ite_eq_left (hquery.2.le.trans hbefore)]
      · refine ⟨phases top, ?_⟩
        intro query hquery
        simp only [definition73PhasePath, ite_eq_right (not_le_of_gt (hafter.trans_lt hquery.1))]
  | @step incoming bond top child parent serial parentVia rest ih =>
      have hnot := havoid child (by simp)
      have hside : upper ≤ times child ∨ times child ≤ lower := by
        by_cases hupper : upper ≤ times child
        · exact Or.inl hupper
        · exact Or.inr (le_of_not_gt fun hlower ↦ hnot ⟨hlower, lt_of_not_ge hupper⟩)
      rcases hside with hbefore | hafter
      · refine ⟨phases incoming, ?_⟩
        intro query hquery
        simp only [definition73PhasePath, ite_eq_left (hquery.2.le.trans hbefore)]
      · have hrest : ∀ atom ∈ rest.atoms, times atom ∉ Ioo lower upper := by
          intro atom hatom
          exact havoid atom (by simp only [atoms, List.mem_cons]; exact Or.inr hatom)
        obtain ⟨phase, hphase⟩ := ih lower upper hrest
        refine ⟨phase, ?_⟩
        intro query hquery
        simp only [definition73PhasePath, ite_eq_right (not_le_of_gt (hafter.trans_lt hquery.1))]
        exact hphase hquery

/-- Literal nonnegative-time restriction has incoming left-continuous
velocity at every query, including zero. The Fin 1 coordinate is exactly
the displayed path, not a supplied trajectory alignment. -/
theorem velocityLeftContinuousAt_definition73PhasePath_nonnegative
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) (query : ℝ≥0) :
    VelocityLeftContinuousAt
      (fun realTime : ℝ≥0 ↦ fun _ : Fin 1 ↦
        walk.definition73PhasePath phases times (realTime : ℝ)) 0 query := by
  change ContinuousWithinAt
    (fun realTime : ℝ≥0 ↦ (walk.definition73PhasePath phases times (realTime : ℝ)).2)
    (Iic query) query
  have hmaps : MapsTo (fun realTime : ℝ≥0 ↦ (realTime : ℝ))
      (Iic query) (Iic (query : ℝ)) := fun _ htime ↦ htime
  exact (velocity_left_real walk phases times (query : ℝ)).comp
    NNReal.continuous_coe.continuousAt.continuousWithinAt hmaps

/-- The finite list of actual traversal event times supplies all necessary
breakpoints. Outside them each interval carries an exact free-flight phase;
no finite-collision or discrete-set hypothesis is assumed. -/
theorem piecewiseAffineParticle_definition73PhasePath_nonnegative
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) :
    PiecewiseAffineParticle
      (fun realTime : ℝ≥0 ↦ fun _ : Fin 1 ↦
        walk.definition73PhasePath phases times (realTime : ℝ)) 0 := by
  let breaks : Set ℝ≥0 :=
    (fun realTime : ℝ≥0 ↦ (realTime : ℝ)) ⁻¹' {realTime | realTime ∈ walk.atoms.map times}
  have hfinite : breaks.Finite :=
    (walk.atoms.map times).finite_toSet.preimage NNReal.coe_injective.injOn
  refine ⟨breaks, hfinite.isDiscrete, ?_⟩
  intro lower upper _ hdisjoint
  have havoid : ∀ atom ∈ walk.atoms, times atom ∉ Ioo (lower : ℝ) (upper : ℝ) := by
    intro atom hatom hbetween
    let query : ℝ≥0 := ⟨times atom, (NNReal.coe_nonneg lower).trans hbetween.1.le⟩
    have hquery : query ∈ Ioo lower upper := hbetween
    have hbreak : query ∈ breaks := by
      change times atom ∈ walk.atoms.map times
      exact List.mem_map.mpr ⟨atom, hatom, rfl⟩
    exact disjoint_left.mp hdisjoint hquery hbreak
  obtain ⟨phase, hphase⟩ := freeTransport_on_interval walk phases times
    (lower : ℝ) (upper : ℝ) havoid
  apply particleFreeFlightOn_iff_exists_freeTransport.mpr
  exact ⟨phase, fun _ hquery ↦ hphase hquery⟩

end

end Boltzmann.Molecule.RawIncidence.LineTraversal
