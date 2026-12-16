module

public import Boltzmann.Molecule.Definition73LineTraversalPhasePath
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage

/-!
# Exact event readers throughout an original particle-line traversal

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8,
Remark 7.4(1), and equations (7.3), (7.15), printed pages 26--28 and
64--67. Every recorded atom, not only the head, reads its actual incoming
edge at its literal real event time and its actual outgoing edge on a
right neighborhood. Strict parent-time inequalities ensure that all
earlier branches have already been passed.

An arbitrary serial pair is identified with the recorded transition using
the original line-path certificate and its explicit line owner. Neither
phase alignment nor a transition-membership conclusion is supplied for
that reader. The nonnegative-time result includes events at zero. These
are path identities and limits, not collision, velocity-jump,
admissibility, physical-indicator, or Proposition 7.5 conclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

open Classical Filter Set
open scoped Topology NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem time_start_le_of_mem_atoms
    {incoming top : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (member : atom ∈ walk.atoms) : times start ≤ times atom := by
  induction walk generalizing atom with
  | @finish incoming top start serial =>
      simp only [atoms, List.mem_singleton] at member
      subst atom
      exact le_rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [atoms, List.mem_cons] at member
      rcases member with rfl | member
      · exact le_rfl
      · exact (horder parent child ⟨bond, parentVia⟩).le.trans (ih member)

/-- Each actual recorded transition supplies its literal incoming event
value and outgoing right germ. The proof follows the original traversal,
deriving that every earlier branch time is strictly smaller. -/
theorem definition73PhasePath_recorded_transition
    {incoming top lower upper : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (member : (lower, atom, upper) ∈ walk.transitions) :
    walk.definition73PhasePath phases times (times atom) =
        Kinetic.freeTransport (times atom) (phases lower) ∧
      walk.definition73PhasePath phases times =ᶠ[𝓝[>] (times atom)]
        (fun query ↦ Kinetic.freeTransport query (phases upper)) := by
  induction walk generalizing lower atom upper with
  | @finish incoming top start serial =>
      simp only [transitions, List.mem_singleton, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl, rfl⟩
      refine ⟨(LineTraversal.finish serial).definition73PhasePath_of_le
        phases times le_rfl, ?_⟩
      simpa only [headUpperEdge] using
        (LineTraversal.finish serial).definition73PhasePath_right_germ phases times horder
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [transitions, List.mem_cons] at member
      rcases member with head | member
      · rcases head with ⟨rfl, rfl, rfl⟩
        refine ⟨(LineTraversal.step serial parentVia rest).definition73PhasePath_of_le
          phases times le_rfl, ?_⟩
        simpa only [headUpperEdge] using
          (LineTraversal.step serial parentVia rest).definition73PhasePath_right_germ
            phases times horder
      · have hbefore : times child < times atom :=
          (horder parent child ⟨bond, parentVia⟩).trans_le
            (time_start_le_of_mem_atoms rest times horder
              (rest.atom_mem_atoms_of_mem_transitions member))
        have hrest := ih member
        refine ⟨?_, ?_⟩
        · simpa only [definition73PhasePath, ite_eq_right (not_le_of_gt hbefore)] using hrest.1
        · have hsame :
              (LineTraversal.step serial parentVia rest).definition73PhasePath phases times
                =ᶠ[𝓝[>] (times atom)] rest.definition73PhasePath phases times := by
            filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
              (Ioi_mem_nhds hbefore)]
              with query hquery
            change times child < query at hquery
            simp only [definition73PhasePath, ite_eq_right (not_le_of_gt hquery)]
          exact hsame.trans hrest.2

/-- An original serial pair at any listed atom reads the path once its
line owner is identified. Actual incidence coverage and same-line serial
uniqueness derive the recorded transition; no phase equality is assumed. -/
theorem definition73PhasePath_serial_event
    {incoming top lower upper : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (member : atom ∈ walk.atoms) (serial : M.SerialAt atom lower upper)
    (owner : M.lineOfEdge lower = M.lineOfEdge incoming) :
    walk.definition73PhasePath phases times (times atom) =
        Kinetic.freeTransport (times atom) (phases lower) ∧
      walk.definition73PhasePath phases times =ᶠ[𝓝[>] (times atom)]
        (fun query ↦ Kinetic.freeTransport query (phases upper)) := by
  rcases walk.exists_transition_of_mem_atoms member with
    ⟨recordedLower, recordedUpper, recorded⟩
  have recordedOwner : M.lineOfEdge recordedLower = M.lineOfEdge incoming :=
    walk.lineOfEdge_eq_of_mem_edges rfl
      (walk.edges_mem_of_mem_transitions recorded).1
  have same := M.serialAt_edges_eq_of_same_atom_line hpath owner recordedOwner
    serial (walk.serialAt_of_mem_transitions recorded)
  rw [same.1, same.2]
  exact walk.definition73PhasePath_recorded_transition phases times horder recorded

/-- The same arbitrary recorded event has the literal incoming value and
outgoing limit on the nonnegative time axis. Nonnegativity only locates
the real event in that carrier, including its endpoint zero. -/
theorem definition73PhasePath_serial_event_nonnegative
    {incoming top lower upper : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (member : atom ∈ walk.atoms) (serial : M.SerialAt atom lower upper)
    (owner : M.lineOfEdge lower = M.lineOfEdge incoming) (hzero : 0 ≤ times atom) :
    walk.definition73PhasePath phases times (times atom) =
        Kinetic.freeTransport (times atom) (phases lower) ∧
      Tendsto (fun query : ℝ≥0 ↦ walk.definition73PhasePath phases times (query : ℝ))
        (𝓝[>] (⟨times atom, hzero⟩ : ℝ≥0))
        (𝓝 (Kinetic.freeTransport (times atom) (phases upper))) := by
  have hread := walk.definition73PhasePath_serial_event hpath phases times horder
    member serial owner
  have hcontinuous : Continuous (fun query : ℝ ↦
      Kinetic.freeTransport query (phases upper)) := by
    unfold Kinetic.freeTransport
    fun_prop
  have hreal : Tendsto (walk.definition73PhasePath phases times) (𝓝[>] (times atom))
      (𝓝 (Kinetic.freeTransport (times atom) (phases upper))) :=
    hcontinuous.continuousAt.continuousWithinAt.tendsto.congr' hread.2.symm
  have hcoe : Tendsto (fun query : ℝ≥0 ↦ (query : ℝ))
      (𝓝[>] (⟨times atom, hzero⟩ : ℝ≥0)) (𝓝[>] (times atom)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with query hquery
    exact hquery
  exact ⟨hread.1, hreal.comp hcoe⟩

end

end Boltzmann.Molecule.RawIncidence.LineTraversal
