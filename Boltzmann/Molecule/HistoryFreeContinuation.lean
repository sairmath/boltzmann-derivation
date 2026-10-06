module

public import Boltzmann.Molecule.StrictPrefixCollisionLocality
public import Boltzmann.Kinetic.FreeTransport

/-!
# Literal free continuation of an incoming-valued history

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15--3.17,
including Footnote 6, printed pages 27 and 29--30. This auxiliary
continuation keeps every value on the original closed history and extends
its terminal incoming configuration by exact free transport. It is defined
from the history itself, not by choosing an admissible future extension.

For a history induced by an admissible trajectory, its actual collision
events are precisely the original events strictly before the endpoint.
Left continuity of the incoming velocity and the explicit constant-velocity
continuation remove the terminal collision; later collisions are impossible.
The statement includes endpoint zero and all nonnegative query times.

Global admissibility of the continuation, maximal-piece reconstruction,
the prescribed reduction oracle, and any change to Footnote 6's layer bands
are deliberately not claimed here. This is not a constructed governing flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter
open scoped NNReal

noncomputable section

/-- Keep the entire closed history, then freely propagate its actual terminal
incoming phase. No extension of the supplied history is selected. -/
def historyFreeContinuation {d N : ℕ} {terminal : ℝ≥0}
    (history : TrajectoryHistory d N terminal) : RawTrajectory d N :=
  fun query particle ↦
    if hquery : query ≤ terminal then
      history ⟨query, bot_le, hquery⟩ particle
    else
      Kinetic.freeTransport ((query : ℝ) - (terminal : ℝ))
        (history ⟨terminal, bot_le, le_rfl⟩ particle)

/-- The continuation reproduces the literal original closed history. -/
theorem restrictTrajectory_historyFreeContinuation {d N : ℕ} {terminal : ℝ≥0}
    (history : TrajectoryHistory d N terminal) :
    restrictTrajectory (historyFreeContinuation history) terminal = history := by
  funext query particle
  simp only [restrictTrajectory, historyFreeContinuation, dite_eq_left query.2.2]

/-- The exact post-terminal formula includes the endpoint itself, where the
elapsed real time is zero and the phase remains the incoming phase. -/
theorem historyFreeContinuation_apply_of_ge {d N : ℕ} {terminal query : ℝ≥0}
    (history : TrajectoryHistory d N terminal) (hquery : terminal ≤ query)
    (particle : Fin N) :
    historyFreeContinuation history query particle =
      Kinetic.freeTransport ((query : ℝ) - (terminal : ℝ))
        (history ⟨terminal, bot_le, le_rfl⟩ particle) := by
  by_cases hle : query ≤ terminal
  · have heq : query = terminal := le_antisymm hle hquery
    subst query
    simp only [historyFreeContinuation, dite_eq_left le_rfl, sub_self,
      Kinetic.freeTransport_zero]
  · simp only [historyFreeContinuation, dite_eq_right hle]

/-- Every velocity is continuous at and after the continuation endpoint,
using the original incoming left continuity and the literal free future. -/
theorem velocityContinuousAt_historyFreeContinuation_of_ge
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (terminal query : ℝ≥0) (hquery : terminal ≤ query) (particle : Fin N) :
    VelocityContinuousAt
      (historyFreeContinuation (restrictTrajectory gamma terminal)) particle query := by
  let continuation := historyFreeContinuation (restrictTrajectory gamma terminal)
  have hpast (time : ℝ≥0) (htime : time ≤ terminal) :
      continuation time = gamma time := by
    funext index
    simp only [continuation, historyFreeContinuation, dite_eq_left htime, restrictTrajectory]
  have hfuture (time : ℝ≥0) (htime : terminal ≤ time) :
      trajectoryVelocity continuation particle time =
        trajectoryVelocity gamma particle terminal := by
    change (historyFreeContinuation (restrictTrajectory gamma terminal) time particle).2 =
      (gamma terminal particle).2
    rw [historyFreeContinuation_apply_of_ge _ htime]
    rfl
  change ContinuousAt (trajectoryVelocity continuation particle) query
  rcases eq_or_lt_of_le hquery with heq | hlt
  · subst query
    apply continuousAt_iff_continuous_left_right.mpr
    constructor
    · apply (admissible.velocityLeftContinuous particle terminal).congr
      · intro time htime
        change Boltzmann.velocity (continuation time particle) =
          Boltzmann.velocity (gamma time particle)
        rw [hpast time htime]
      · change Boltzmann.velocity (continuation terminal particle) =
          Boltzmann.velocity (gamma terminal particle)
        rw [hpast terminal le_rfl]
    · apply (continuousWithinAt_const : ContinuousWithinAt
        (fun _ : ℝ≥0 ↦ trajectoryVelocity gamma particle terminal)
        (Set.Ici terminal) terminal).congr
      · intro time htime
        exact hfuture time htime
      · exact hfuture terminal le_rfl
  · apply (continuousAt_const : ContinuousAt
      (fun _ : ℝ≥0 ↦ trajectoryVelocity gamma particle terminal) query).congr
    filter_upwards [Ioi_mem_nhds hlt] with time htime
    exact (hfuture time (le_of_lt htime)).symm

/-- The continuation of an admissible history has exactly its already
completed collisions. The current incoming value is retained, while the
terminal and all later times have continuous velocities and hence no actual
collision. No admissibility of the constructed continuation is assumed. -/
theorem collisionAt_historyFreeContinuation_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (terminal query : ℝ≥0) :
    CollisionAt epsilon
        (historyFreeContinuation (restrictTrajectory gamma terminal)) query ↔
      query < terminal ∧ CollisionAt epsilon gamma query := by
  have hprefix : TrajectoryPrefixEquivalent terminal
      (historyFreeContinuation (restrictTrajectory gamma terminal)) gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma terminal)
  constructor
  · intro collision
    have hquery : query < terminal := by
      by_contra hnot
      rcases collision with ⟨first, second, normal, hcollision⟩
      exact hcollision.discontinuities.first
        (velocityContinuousAt_historyFreeContinuation_of_ge admissible terminal query
          (le_of_not_gt hnot) first)
    refine ⟨hquery, ?_⟩
    rcases collision with ⟨first, second, normal, hcollision⟩
    exact ⟨first, second, normal,
      (hprefix.collisionAtPair_iff_of_lt hquery epsilon first second normal).mp hcollision⟩
  · rintro ⟨hquery, first, second, normal, hcollision⟩
    exact ⟨first, second, normal,
      (hprefix.collisionAtPair_iff_of_lt hquery epsilon first second normal).mpr hcollision⟩

end

end Boltzmann.HardSphere
