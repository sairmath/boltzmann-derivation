module

public import Boltzmann.HardSphere.AlexanderOriginalOneCollisionLocalInterval
public import Boltzmann.HardSphere.AlexanderOneCollisionSeparation

/-!
# Pair-local geometry and actual events of the one-collision candidate

The selected pair's actual event depends only on positive diameter,
distinct particle labels, and its genuine nondegenerate smaller-root
domain. It does not require the stronger chronology domain excluding
contacts of all other pairs. The statements below can therefore be used
independently for several disjoint edges whose true hit times may coincide.

The full candidate is not asserted to be an original trajectory: other
particles may have contacts not described by this isolated pair formula.
Only the displayed pair's geometry, nonzero impulses, velocity jumps, and
genuine reflected strict-right limit are proved. The collision value is
always incoming, and swapping the labels negates the same actual normal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- The actual selected phase pair has its genuine reflected strict-right
limit. This algebraic limit needs only distinct labels; the root domain is
needed separately to prove unit contact geometry and nonzero jumps. -/
theorem oneCollisionRealCandidate_pair_tendsto_right
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (hij : i ≠ j)
    (Z : Boltzmann.Configuration d N) :
    Tendsto (fun t : ℝ =>
      (oneCollisionRealCandidate ε i j Z t i,
        oneCollisionRealCandidate ε i j Z t j))
      (𝓝[>] (oneCollisionTime ε i j Z))
      (𝓝 (phaseCollisionMap
        (oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) i)
        (oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) j)
        (oneCollisionNormal ε i j Z))) := by
  have pair := ((oneCollisionRealCandidate_tendsto_right ε i j Z).apply_nhds i).prodMk_nhds
    ((oneCollisionRealCandidate_tendsto_right ε i j Z).apply_nhds j)
  simpa only [oneCollisionRealCandidate_at_root, oneCollisionRealCandidatePostState,
    configurationCollisionUpdate_apply_first _ _ _ _ hij,
    configurationCollisionUpdate_apply_second, Prod.eta] using pair

/-- Both selected velocities really change at the nondegenerate smaller
root. No exclusion of contacts belonging to other particles is used. -/
theorem oneCollisionRealCandidate_selected_velocity_ne_of_pairDomain
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (hij : i ≠ j) (hZ : Z ∈ oneCollisionDomain ε T i j) :
    (oneCollisionRealCandidatePostState ε i j Z i).2 ≠ (Z i).2 ∧
      (oneCollisionRealCandidatePostState ε i j Z j).2 ≠ (Z j).2 := by
  have selected := oneCollisionDomain_precollisional hε i j Z hZ
  have normalNonzero : oneCollisionNormal ε i j Z ≠ 0 := by
    intro zero
    have unit := selected.1.1.2
    simp only [zero, norm_zero] at unit
    exact zero_ne_one unit
  have jump : collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) •
      oneCollisionNormal ε i j Z ≠ 0 :=
    smul_ne_zero (ne_of_lt selected.2) normalNonzero
  constructor
  · intro unchanged
    rw [oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_first _ _ _ _ hij] at unchanged
    change (Z i).2 -
      collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) •
        oneCollisionNormal ε i j Z = (Z i).2 at unchanged
    apply jump
    have rearranged := congrArg (fun v : Boltzmann.Velocity d => (Z i).2 - v) unchanged
    simpa only [sub_sub_cancel, sub_self] using rearranged
  · intro unchanged
    rw [oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_second] at unchanged
    change (Z j).2 +
      collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) •
        oneCollisionNormal ε i j Z = (Z j).2 at unchanged
    apply jump
    exact add_left_cancel (unchanged.trans (add_zero (Z j).2).symm)

/-- The selected velocities are genuinely discontinuous at their shared
actual root. The strict-right limits and the incoming root value turn the
nonzero physical impulses into these two source discontinuities. -/
theorem oneCollisionRealCandidate_selected_discontinuous_of_pairDomain
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (hij : i ≠ j) (hZ : Z ∈ oneCollisionDomain ε T i j) :
    (¬ ContinuousAt (fun s => (oneCollisionRealCandidate ε i j Z s i).2)
      (oneCollisionTime ε i j Z)) ∧
      (¬ ContinuousAt (fun s => (oneCollisionRealCandidate ε i j Z s j).2)
        (oneCollisionTime ε i j Z)) := by
  have changed := oneCollisionRealCandidate_selected_velocity_ne_of_pairDomain hε hij hZ
  have right (k : Fin N) : Tendsto
      (fun s => (oneCollisionRealCandidate ε i j Z s k).2)
      (𝓝[>] (oneCollisionTime ε i j Z))
      (𝓝 (oneCollisionRealCandidatePostState ε i j Z k).2) :=
    continuous_snd.continuousAt.tendsto.comp
      ((oneCollisionRealCandidate_tendsto_right ε i j Z).apply_nhds k)
  constructor
  · intro continuous
    have equal := tendsto_nhds_unique (right i)
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)
    apply changed.1
    simpa only [oneCollisionRealCandidate_at_root, configurationFreeTransport,
      freeTransport_velocity] using equal
  · intro continuous
    have equal := tendsto_nhds_unique (right j)
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)
    apply changed.2
    simpa only [oneCollisionRealCandidate_at_root, configurationFreeTransport,
      freeTransport_velocity] using equal

/-- The selected pair has an actual original collision, derived from its
own genuine root domain alone. This does not certify the entire candidate
as original, and permits other disjoint pairs to collide simultaneously. -/
theorem oneCollisionRealCandidate_selectedCollision_of_pairDomain
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (hij : i ≠ j) (hZ : Z ∈ oneCollisionDomain ε T i j) :
    RealTimeOriginalCollisionAtPair ε (oneCollisionRealCandidate ε i j Z)
      (oneCollisionTime ε i j Z) i j (oneCollisionNormal ε i j Z) where
  distinct := hij
  contact := by
    rw [oneCollisionRealCandidate_at_root]
    exact (oneCollisionDomain_precollisional hε i j Z hZ).1.1
  firstDiscontinuous :=
    (oneCollisionRealCandidate_selected_discontinuous_of_pairDomain hε hij hZ).1
  secondDiscontinuous :=
    (oneCollisionRealCandidate_selected_discontinuous_of_pairDomain hε hij hZ).2
  outgoing := oneCollisionRealCandidate_pair_tendsto_right ε i j hij Z

/-- Reversing the labels retains the same actual collision and negates
its oriented normal. This uses the real source outgoing-pair symmetry. -/
theorem oneCollisionRealCandidate_swappedCollision_of_pairDomain
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (hij : i ≠ j) (hZ : Z ∈ oneCollisionDomain ε T i j) :
    RealTimeOriginalCollisionAtPair ε (oneCollisionRealCandidate ε i j Z)
      (oneCollisionTime ε i j Z) j i (-oneCollisionNormal ε i j Z) :=
  (oneCollisionRealCandidate_selectedCollision_of_pairDomain hε hij hZ).swap

/-- Away from the root, this independently specified pair is strictly
separated on the entire real clock. Other-pair nonoverlap is not claimed. -/
theorem oneCollisionRealCandidate_selected_strictSeparation_of_pairDomain
    {d N : ℕ} {ε T t : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (hij : i ≠ j) (hZ : Z ∈ oneCollisionDomain ε T i j)
    (notRoot : t ≠ oneCollisionTime ε i j Z) :
    ε < dist (oneCollisionRealCandidate ε i j Z t i).1
      (oneCollisionRealCandidate ε i j Z t j).1 := by
  rcases lt_or_gt_of_ne notRoot with before | after
  · rw [oneCollisionRealCandidate_eq_incoming ε i j Z before.le]
    exact oneCollisionDomain_selected_separated_before hε i j Z hZ t before
  · rw [oneCollisionRealCandidate_eq_outgoing ε i j Z after]
    exact oneCollisionDomain_selected_separated_after hε i j hij Z hZ
      (t - oneCollisionTime ε i j Z) (sub_pos.mpr after)

/-- The selected pair's literal geometric contact carrier is exactly
its computed root, including the incoming value at equality. This is a
pair-local assertion; there is no all-configuration collision-free premise. -/
theorem oneCollisionRealCandidate_selected_dist_eq_iff_of_pairDomain
    {d N : ℕ} {ε T t : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (hij : i ≠ j) (hZ : Z ∈ oneCollisionDomain ε T i j) :
    dist (oneCollisionRealCandidate ε i j Z t i).1
      (oneCollisionRealCandidate ε i j Z t j).1 = ε ↔
      t = oneCollisionTime ε i j Z := by
  constructor
  · intro contact
    by_contra notRoot
    exact (ne_of_gt
      (oneCollisionRealCandidate_selected_strictSeparation_of_pairDomain hε hij hZ notRoot))
      contact
  · rintro rfl
    rw [oneCollisionRealCandidate_at_root]
    exact contactAtNormal_dist hε.le (oneCollisionDomain_precollisional hε i j Z hZ).1.1

end Boltzmann.HardSphere
